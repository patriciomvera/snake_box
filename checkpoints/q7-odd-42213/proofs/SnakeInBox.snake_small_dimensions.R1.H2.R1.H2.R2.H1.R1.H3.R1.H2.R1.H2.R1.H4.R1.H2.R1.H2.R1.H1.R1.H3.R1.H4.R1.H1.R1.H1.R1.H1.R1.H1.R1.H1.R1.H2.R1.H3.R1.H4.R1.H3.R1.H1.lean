import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553766936676) (lf 57349) (lf 57349)) (lf 35737416572945) (lf 51682885550102) (lf 9187586568371679461560)) (node (lf 44533509398541) (lf 68723839311925) (lf 12913288357932669026382) (lf 17249018049)) (node (lf 990895282853200012) (lf 125908377247941) (lf 61029942616135) (lf 3211583)) (node (lf 468400752277356552) (lf 6375989263) (lf 17114718415) (lf 105562780467216))) (node (node (lf 13221568645) (lf 11879653521) (lf 16711950553) (lf 2072701)) (node (lf 5570224147) (lf 12953559213) (lf 17114587351) (lf 3178765)) (node (lf 1843361) (lf 118211393151111) (lf 1908841) (lf 3162443)) (node (lf 483373) (lf 1712335) (lf 1071986469257216176) (lf 139649252048936))) (node (node (lf 13355786375) (lf 29140413874196) (lf 53332555767885) (lf 9445872513899808129212)) (node (lf 12147925125) (lf 17114341567) (lf 9445746397716005191840) (lf 3227941)) (node (lf 10773348923201055662084) (lf 647245) (lf 16712016101) (lf 3244381)) (node (lf 12685025453) (lf 6107619411) (lf 2056439) (lf 1884262))) (node (node (lf 11342520455) (lf 136352328261800) (lf 139103322218701) (lf 141304359002361)) (node (lf 1476558856) (lf 9445602264933595545776) (lf 57731139018789) (lf 3178801)) (node (lf 1324083581899038726) (lf 14027432133) (lf 15906676909) (lf 3178861)) (node (lf 11879702695) (lf 50583239688212) (lf 16980549845) (lf 136353669906516)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 11879702697) (lf 9076770979996205891734) (lf 8523849851)) (node (lf 2951695242168969035784) (lf 11658900736126696767532) (lf 15101321435) (lf 3195139)) (node (lf 999887088542466190) (lf 56630687948871) (lf 61029808136231) (lf 3326271)) (node (lf 101716705222823) (lf 14966989007) (lf 140203773452463) (lf 126453501706256))) (node (node (lf 13221798021) (lf 3557187603) (lf 6241869907) (lf 68727664902236)) (node (lf 1220629) (lf 139100905971885) (lf 53332690051153) (lf 3195157)) (node (lf 12953329809) (lf 14564335815) (lf 66527500738601) (lf 3293515)) (node (lf 1532077) (lf 1712333) (lf 1007715) (lf 117659824472116))) (node (node (lf 13355901063) (lf 9002857885867424759972) (lf 12839366271999406669900) (lf 69827243663423)) (node (lf 954862087049461892) (lf 1581121) (lf 1859683) (lf 3162407)) (node (lf 125905692598437) (lf 1695949) (lf 15638241449) (lf 3162463)) (node (lf 15906218149) (lf 14698586323) (lf 2056419) (lf 116561118134336))) (node (node (lf 1155085) (lf 8254890043) (lf 14832804045) (lf 17249067257)) (node (lf 155035032051730) (lf 9445602263833815416992) (lf 468429893160960036) (lf 3326257)) (node (lf 127004935774343) (lf 15906480325) (lf 139104127590605) (lf 3342701)) (node (lf 12819226791) (lf 9003002018649834406084) (lf 16443416757) (lf 125358687682646)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 14564384981) (lf 8523833403)) (node (lf 7674638256168252850316) (lf 12953559227) (lf 140202833862863) (lf 3293443)) (node (lf 1318945) (lf 1468229558850871302) (lf 128108608413863) (lf 3227973)) (node (lf 128105521160357) (lf 13893165199) (lf 16040960177) (lf 1376296))) (node (node (lf 2617319431) (lf 12148170899) (lf 4501428942933745877018) (lf 68726725247036)) (node (lf 3556941829) (lf 69823350956091) (lf 53332622934096) (lf 3293463)) (node (lf 55528357437477) (lf 14564237449) (lf 15638257893) (lf 3244369)) (node (lf 3288703013) (lf 1843409) (lf 811059) (lf 136351522422836))) (node (node (lf 1140924423) (lf 9002857885867424645268) (lf 139103322218715) (lf 69827176415294)) (node (lf 1252047976952643590) (lf 35738221944865) (lf 1876069) (lf 3309863)) (node (lf 125906229502117) (lf 1679437) (lf 16712016041) (lf 3318163)) (node (lf 1433647) (lf 14698569875) (lf 1859763) (lf 126456722931776))) (node (node (lf 13758505101) (lf 12819341499) (lf 53332690034775) (lf 141304358772929)) (node (lf 1532059) (lf 1459212463857246212) (lf 9003074085041039229124) (lf 3309875)) (node (lf 26940786663461) (lf 1695823) (lf 69826438291535) (lf 3285391)) (node (lf 16040583343) (lf 9003002017000365523092) (lf 17114783975) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 12953460909) (lf 16711885015) (lf 17114816731)) (node (lf 3422724115) (lf 16980091067) (lf 14967070935) (lf 3178761)) (node (lf 53330676293649) (lf 15503909063) (lf 9076870068535266394278) (lf 3211591)) (node (lf 8560118005452542083208) (lf 53331750412305) (lf 15906513073) (lf 123156577386536))) (node (node (lf 4764917767) (lf 29140480991253) (lf 1810525) (lf 139104127525053)) (node (lf 10182981059645083369476) (lf 12953575611) (lf 53332488618016) (lf 3326235)) (node (lf 29140078338053) (lf 1044949476048404616) (lf 15638257833) (lf 3162451)) (node (lf 7315234853) (lf 1728595) (lf 2056437) (lf 1736788))) (node (node (lf 2751602697) (lf 136902151184553) (lf 16980353243) (lf 9445881521099733975230)) (node (lf 1543675913) (lf 35738289045536) (lf 59930162520133) (lf 3244331)) (node (lf 1026919682631049348) (lf 6241755205) (lf 1639370194458083372) (lf 3178857)) (node (lf 4228243495) (lf 51132995510293) (lf 16712114405) (lf 117661971955796))) (node (node (lf 9731956871) (lf 35738222026805) (lf 69825498701903) (lf 17249050849)) (node (lf 14698373275) (lf 13758931077) (lf 9003074083391570215076) (lf 3244349)) (node (lf 216195324652584968) (lf 6375989319) (lf 1648386740299874350) (lf 3187075)) (node (lf 35737416622097) (lf 52232641372183) (lf 141303956185273) (lf 138553498501216))))) (node (node (node (node (node (lf 155653) (lf 139653278580836) (lf 155653) (lf 155653)) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 9445854497302006923448)) (node (lf 1771031555610981269512) (lf 68723839311917) (lf 12913288357382577635406) (lf 17248821441)) (node (lf 990895282853150860) (lf 125908377182341) (lf 61029808365639) (lf 3244351)) (node (lf 97318121824421) (lf 7449731087) (lf 17114718383) (lf 116557896908816))) (node (node (lf 11074117765) (lf 12953460881) (lf 1117015867454570708) (lf 68727732019293)) (node (lf 3025491222364862709779) (lf 139101174472877) (lf 17114587343) (lf 3260685)) (node (lf 12953329809) (lf 1035945575865442438) (lf 66527500755045) (lf 3195211)) (node (lf 483375) (lf 14027448465) (lf 1153052362329948336) (lf 1474612))) (node (node (lf 11208351879) (lf 32988905898004) (lf 68725987057749) (lf 9335178535360133824700)) (node (lf 14295408773) (lf 17114325179) (lf 9445746397716005126304) (lf 3260709)) (node (lf 10773348927599370608644) (lf 745549) (lf 1908965) (lf 3277149)) (node (lf 15906250925) (lf 5839151123) (lf 2023651) (lf 2031736))) (node (node (lf 9731907717) (lf 1531963) (lf 15101305037) (lf 17249067261)) (node (lf 2147663880) (lf 9445602264933595545760) (lf 59930162274341) (lf 3211569)) (node (lf 1324114368627269638) (lf 14832771277) (lf 16980484301) (lf 3195245)) (node (lf 12819243183) (lf 121510599237843) (lf 16980549813) (lf 138552693194836)))) (node (node (node (node (lf 9798992004) (lf 138555109113976) (lf 9798992004) (lf 9798992004)) (lf 106114751783057) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 6493974569610265067656) (lf 11658900734477227950124) (lf 123710025162959) (lf 3227907)) (node (lf 999903581619568790) (lf 47834057990151) (lf 495453140528414790) (lf 3350935)) (node (lf 101716168335497) (lf 16040730831) (lf 1144045712428351662) (lf 138548129792016))) (node (node (lf 7231862348606289805445) (lf 3959840787) (lf 8255152219) (lf 68727664902204)) (node (lf 3556941843) (lf 16980091061) (lf 53332690051105) (lf 3227925)) (node (lf 15101075617) (lf 14564335813) (lf 1621353597059760168) (lf 3342667)) (node (lf 1532079) (lf 14027432081) (lf 1007699) (lf 123157382692916))) (node (node (lf 13356032135) (lf 9002857885867424759956) (lf 12839492374438441861196) (lf 69827243532351)) (node (lf 1237015) (lf 35738356260913) (lf 6913040483) (lf 3211559)) (node (lf 99517145063557) (lf 1794253) (lf 2040041) (lf 3211615)) (node (lf 15906349229) (lf 14295916691) (lf 2056403) (lf 117660629778496))) (node (node (lf 1207006484530044932) (lf 4228341811) (lf 16980353237) (lf 141304358969537)) (node (lf 155037179535378) (lf 1613893) (lf 486444291670442020) (lf 3162419)) (node (lf 95668787273862) (lf 15906611405) (lf 139104127590573) (lf 3162479)) (node (lf 11745419407) (lf 8117540287063797563540) (lf 17114800375) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 97318390276241) (lf 136903762043093) (lf 17114833147)) (node (lf 7674638256168252850312) (lf 139101174472891) (lf 15101321423) (lf 3318163)) (node (lf 4362346513) (lf 14430101703) (lf 127008828350631) (lf 3260741)) (node (lf 101716705222793) (lf 16040845519) (lf 17248936145) (lf 105564391079976))) (node (node (lf 4764803079) (lf 12550824083) (lf 14967087323) (lf 141304224768189)) (node (lf 5704425477) (lf 69823350956079) (lf 436900847076114464) (lf 3162395)) (node (lf 29139809902597) (lf 14564335753) (lf 128108608659625) (lf 3260753)) (node (lf 4094042157) (lf 15101206673) (lf 679987) (lf 138550545711156))) (node (node (lf 2751537159) (lf 106115288703145) (lf 15101305051) (lf 69826371108926)) (node (lf 14429642899) (lf 292768064666468384) (lf 59930430972003) (lf 3326247)) (node (lf 125906229436549) (lf 5436448837) (lf 1941613) (lf 3342687)) (node (lf 3288719399) (lf 1744981) (lf 1728691) (lf 136352327729216))) (node (node (lf 11610988677) (lf 12819325083) (lf 69825498701915) (lf 17249050873)) (node (lf 1794203) (lf 1459221259950268420) (lf 9003074085041039229092) (lf 3326259)) (node (lf 22542605918217) (lf 5436465223) (lf 69826438291503) (lf 3309935)) (node (lf 1450033) (lf 9003002018649834291348) (lf 17114783959) (lf 125359358771296)))) (node (node (node (lf 2508919334607006007301) (lf 11879686289) (lf 15101272277) (lf 17114816699)) (node (lf 5570207763) (lf 106115557138605) (lf 17114587355) (lf 3211529)) (node (lf 1297089473536073744) (lf 14430036103) (lf 8781695141208057757862) (lf 3227975)) (node (lf 8560118009301034123400) (lf 53331750395921) (lf 17248886961) (lf 125355600674856))) (node (node (lf 4765048839) (lf 33538661720085) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 12147925139) (lf 140200686117051) (lf 123710025113761) (lf 3326241)) (node (lf 55528894341157) (lf 1044953874094915720) (lf 16712016103) (lf 3277139)) (node (lf 4094009357) (lf 5839167571) (lf 2007267) (lf 1753174))) (node (node (lf 9740061023700435124228) (lf 105565532881064) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 2214780937) (lf 35738154827808) (lf 59930162520101) (lf 3260715)) (node (lf 1368103) (lf 7315497029) (lf 1639378441399271468) (lf 3211625)) (node (lf 7449468967) (lf 50583239802948) (lf 16712114389) (lf 123159530176596))) (node (node (lf 11745239183) (lf 68723839311931) (lf 69825364451415) (lf 17249050817)) (node (lf 10403094669) (lf 15369674949) (lf 9003074085041038983332) (lf 3277117)) (node (lf 468400752277372964) (lf 7449731143) (lf 17114718439) (lf 3219847)) (node (lf 35737416605737) (lf 51682885648454) (lf 9445854497302812360920) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 11215908654132681342992) (lf 8191327264458147414166) (lf 9445854496202495295672)) (node (lf 2951623176328392572936) (lf 68723570810925) (lf 123710025195735) (lf 3162371)) (node (lf 12819062927) (lf 1026937276964839556) (lf 61029808365607) (lf 3277119)) (node (lf 101716168335525) (lf 4058707078566841466894) (lf 16040714415) (lf 117657408552976))) (node (node (lf 11074183301) (lf 1466419) (lf 1794139) (lf 68727731888189)) (node (lf 12013756563) (lf 16980123837) (lf 9371954918371161194702) (lf 3326223)) (node (lf 15100813457) (lf 14564253893) (lf 57731273498665) (lf 3244363)) (node (lf 163831125229612) (lf 15101206735) (lf 1153052362061512880) (lf 105565196386356))) (node (node (lf 13355835527) (lf 103916265447573) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 14295670933) (lf 17114325167) (lf 9445746397715736690848) (lf 3309861)) (node (lf 99517413531813) (lf 745551) (lf 15638241449) (lf 3293533)) (node (lf 12684992677) (lf 12470404365078758055954) (lf 2023635) (lf 2064508))) (node (node (lf 11342520453) (lf 4228358203) (lf 16980386013) (lf 141304359002337)) (node (lf 2147647496) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3260721)) (node (lf 96218610196615) (lf 15906513101) (lf 16980484269) (lf 3244397)) (node (lf 11879702671) (lf 121510599237781) (lf 16443547861) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 139654620758136) (lf 1089541) (lf 1089541)) (lf 12953460911) (lf 9076798001593970114710) (lf 8389615675)) (node (lf 7674566190327676371080) (lf 11658900736126696718380) (lf 140202833862871) (lf 3252619)) (node (lf 999903581619536014) (lf 56630687883271) (lf 495453140528414758) (lf 3178821)) (node (lf 101716705222821) (lf 14966972615) (lf 17248936173) (lf 139647641436176))) (node (node (lf 1105927) (lf 1378133375302656018) (lf 6376087635) (lf 68727664771132)) (node (lf 5704425491) (lf 16980091053) (lf 53332689952801) (lf 3277077)) (node (lf 1351717) (lf 14027366537) (lf 15638257893) (lf 3178833)) (node (lf 12483674284) (lf 15101206733) (lf 1007667) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 9002839869819446395028) (lf 12839492372788973043788) (lf 69827176546398)) (node (lf 5838659603) (lf 35738356260897) (lf 194620404039779) (lf 3227943)) (node (lf 125906229469349) (lf 1794255) (lf 16712016041) (lf 3277151)) (node (lf 15906218125) (lf 14698602707) (lf 2056371) (lf 123158187999296))) (node (node (lf 9731940485) (lf 3959840795) (lf 16980353229) (lf 17249067233)) (node (lf 155037179789339) (lf 55531042086981) (lf 486445941139210276) (lf 3227955)) (node (lf 126455515504774) (lf 15906480269) (lf 1135037413527748780) (lf 3211631)) (node (lf 16040452263) (lf 9003002018649834406036) (lf 16712130791) (lf 136353804124246)))) (node (node (node (lf 2483200005) (lf 11879686313) (lf 15101272279) (lf 16980599003)) (node (lf 7674638256168252833928) (lf 12685107381) (lf 17114603743) (lf 3326211)) (node (lf 6509830161) (lf 15503843527) (lf 131407143297191) (lf 3293509)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 15906709681) (lf 116559507521576))) (node (node (lf 1543626759) (lf 102266662445202) (lf 14967070875) (lf 139105067180253)) (node (lf 5704687637) (lf 1432179870104240174) (lf 53332622934048) (lf 3195163)) (node (lf 55528894308389) (lf 1044953874766020804) (lf 16712016103) (lf 3293521)) (node (lf 7315267629) (lf 1712273) (lf 67076786634802) (lf 139650057355316))) (node (node (lf 1140924421) (lf 136902151184565) (lf 139103053766869) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 35738289143856) (lf 57731139264581) (lf 3162411)) (node (lf 810742502202318980) (lf 6241787981) (lf 68726792429645) (lf 3228003)) (node (lf 4228259887) (lf 51132995624981) (lf 9224480056518695862450) (lf 138551351017536))) (node (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 53332690001999) (lf 141304224751841)) (node (lf 14698111123) (lf 14295867589) (lf 8707908163813707907236) (lf 3178813)) (node (lf 26940786663433) (lf 6376005711) (lf 61029808201775) (lf 3342703)) (node (lf 35737416622121) (lf 1761367) (lf 16577781975) (lf 126458870415456)))) (node (node (node (lf 10000343173) (lf 106114751733905) (lf 136904298930389) (lf 16846119099)) (node (lf 1812127763) (lf 12953559221) (lf 140202699579599) (lf 3293449)) (node (lf 1319057) (lf 15503777927) (lf 9076843046387410583718) (lf 3293511)) (node (lf 8560118009301034107016) (lf 1513254010252525584) (lf 1153052362330144976) (lf 126455112319016))) (node (node (lf 10134560903) (lf 32988906012708) (lf 68725987057755) (lf 9445872513900345131196)) (node (lf 14295408787) (lf 12953575599) (lf 9445746397716005191888) (lf 3178789)) (node (lf 55528894275589) (lf 1044953874766020744) (lf 136904835915945) (lf 3178845)) (node (lf 7315365933) (lf 6107603027) (lf 2007251) (lf 1835104))) (node (node (lf 92918464454791) (lf 136352328261812) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 2214764553) (lf 106115691389105) (lf 55531981545509) (lf 3309867)) (node (lf 56628003282983) (lf 5167947789) (lf 16980484325) (lf 3228009)) (node (lf 4228243471) (lf 50583239802900) (lf 16712114357) (lf 125358553464916))) (node (node (lf 13892722831) (lf 68723570860085) (lf 69825364418639) (lf 141304224555201)) (node (lf 846764701211852940) (lf 14295801989) (lf 1892455) (lf 3309885)) (node (lf 468396903785332744) (lf 5302181903) (lf 16040911055) (lf 98965710602256)) (node (lf 26941055115281) (lf 51682885648406) (lf 9445854497302812360888) (lf 126459138850916))))) (node (node (node (node (node (lf 141838207991812) (lf 138553901154406) (lf 141838207991812) (lf 141838207991812)) (lf 106114751783081) (lf 9076798002144061571222) (lf 2056315)) (node (lf 2951695242168969052172) (lf 11658630518499585720364) (lf 140202833862875) (lf 3187075)) (node (lf 855771900466610318) (lf 1630279) (lf 56631493189671) (lf 3309887)) (node (lf 92919941079177) (lf 14027448519) (lf 140203773452495) (lf 123154966773776))) (node (node (lf 13221666949) (lf 3959857203) (lf 6376104027) (lf 68726792364093)) (node (lf 7748434236364146507923) (lf 12685058221) (lf 1843297) (lf 3178773)) (node (lf 15101075617) (lf 13356277897) (lf 66527500754985) (lf 3260747)) (node (lf 1433773) (lf 15101206733) (lf 1153051262549885104) (lf 116560312827956))) (node (node (lf 11208417415) (lf 6936804533563976614036) (lf 68725718556749) (lf 2089087)) (node (lf 117110136283269) (lf 1144019871287689390) (lf 9445746396616225063072) (lf 3326245)) (node (lf 95119098552453) (lf 181425459019852) (lf 16712016101) (lf 3342685)) (node (lf 11611185293) (lf 14430150867) (lf 2023603) (lf 2080894))) (node (node (lf 11342585993) (lf 4094124083) (lf 139103053717709) (lf 141304359002305)) (node (lf 1269787) (lf 9445602264933327044768) (lf 486445941139456036) (lf 3309873)) (node (lf 127005338443943) (lf 14832738501) (lf 15906480301) (lf 3309933)) (node (lf 16040468655) (lf 121510330671253) (lf 16443547829) (lf 123159664394326)))) (node (node (node (node (lf 1409359877) (lf 139654889193596) (lf 1409359877) (lf 1409359877)) (lf 11879702673) (lf 123709622509781) (lf 8523833435)) (node (lf 7674638247921714299016) (lf 106115557187765) (lf 15101321431) (lf 3260675)) (node (lf 999903581216882830) (lf 1468220762757849094) (lf 468430992672604198) (lf 3195205)) (node (lf 101716168319113) (lf 16040714439) (lf 16040960209) (lf 98967321215016))) (node (node (lf 1543577607) (lf 12550840499) (lf 8255168603) (lf 563017030879117372)) (node (lf 46732801122323) (lf 1564735) (lf 53332555735073) (lf 3277079)) (node (lf 29140078370853) (lf 15638143173) (lf 136904835916005) (lf 3211601)) (node (lf 1417261) (lf 14027432081) (lf 811091) (lf 126455917625396))) (node (node (lf 1122313) (lf 9002857884217955877012) (lf 123709890978005) (lf 69827176546366)) (node (lf 5838659591) (lf 35738356162593) (lf 15504023779) (lf 3260711)) (node (lf 99517413499013) (lf 14631420108) (lf 1908905) (lf 3293535)) (node (lf 8707709976289488437388) (lf 14430134419) (lf 1859795) (lf 125357211287616))) (node (node (lf 11611021453) (lf 4501284810151336230938) (lf 1826911) (lf 17249067201)) (node (lf 1269907) (lf 55531042021381) (lf 130307497435301) (lf 3277107)) (node (lf 1384489) (lf 8707854109071898083468) (lf 1957999) (lf 3244399)) (node (lf 12819226767) (lf 9002984002601856041108) (lf 16712130775) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 106114751766673) (lf 136904298930391) (lf 16980598971)) (node (lf 1543675923) (lf 139100906021045) (lf 140202699612375) (lf 3350935)) (node (lf 6510092321) (lf 13893165191) (lf 9076870068535266394310) (lf 3342661)) (node (lf 8560081976655523119240) (lf 1712209) (lf 17248919761) (lf 117659019165736))) (node (node (lf 2617434119) (lf 1482805) (lf 9224371956933029675162) (lf 141304224522429)) (node (lf 46732801122309) (lf 1432213954964701230) (lf 53332622835744) (lf 3244315)) (node (lf 55528088969221) (lf 972891882010476680) (lf 1908967) (lf 3342673)) (node (lf 4094009381) (lf 15101206673) (lf 2023669) (lf 1572928))) (node (node (lf 2751537157) (lf 136901614280873) (lf 14832853205) (lf 9445881521099734106302)) (node (lf 2214780949) (lf 35738289143840) (lf 57731139264549) (lf 3195179)) (node (lf 1026915284316102788) (lf 7315529805) (lf 68726792429613) (lf 3309923)) (node (lf 7449485359) (lf 46734814781461) (lf 16980582645) (lf 139650862661696))) (node (node (lf 1216014783430647814) (lf 1548349) (lf 69825498701911) (lf 141304224751809)) (node (lf 12550627475) (lf 15369609413) (lf 9003056068993060733092) (lf 3195197)) (node (lf 26940786647049) (lf 7449747535) (lf 1648378493358686254) (lf 3252619)) (node (lf 26941189333009) (lf 52232641470535) (lf 2039929) (lf 136354475212896)))) (node (node (node (lf 11074084997) (lf 12953460905) (lf 16711885013) (lf 1144052860663316666)) (node (lf 3422740499) (lf 139101174472885) (lf 14967038159) (lf 3326217)) (node (lf 1581217) (lf 127008023109831) (lf 9076870068535266164902) (lf 3342663)) (node (lf 385069) (lf 15101206735) (lf 1153052362330144944) (lf 138549740404776))) (node (node (lf 11208302727) (lf 32988906012692) (lf 68725718605909) (lf 9445872513900345000124)) (node (lf 117110136283283) (lf 140200686117039) (lf 8302034753247350751392) (lf 3195173)) (node (lf 10773132750418941878276) (lf 1044953874766004360) (lf 15638257833) (lf 3195229)) (node (lf 11879686309) (lf 5704933395) (lf 2007219) (lf 1867876))) (node (node (lf 9731907719) (lf 136351858458792) (lf 15101305045) (lf 9408965512754617893054)) (node (lf 2147663892) (lf 7121298999747529801888) (lf 59930430971973) (lf 3326251)) (node (lf 56627600613383) (lf 7315628109) (lf 15906676941) (lf 3342697)) (node (lf 7449600047) (lf 46734747664404) (lf 16980549861) (lf 126458065109076))) (node (node (lf 13892968591) (lf 35738221977645) (lf 12913153249393756520526) (lf 17249018081)) (node (lf 990895282853200020) (lf 15369543813) (lf 57731273482311) (lf 3326269)) (node (lf 468400752277372936) (lf 7449862223) (lf 16040911023) (lf 1179664)) (node (lf 35737416605713) (lf 47834259308566) (lf 9445854497302812229816) (lf 136354743648356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2046184847507f5 0x37a409c46b0c85 0x16fc1284815816a 0x53c1538247848e) (w 0x52c123414f8182 0x182432842518182 0x20661dd83fc902f 0x206e31485ab07b5)) (q (w 0xaee15d82bf0359 0xe5215fc5ab0ca1 0x79c249810d0092 0x14fc19c404983c6) (w 0x207e33884c6903b 0x190632285b90c81 0x100a322c0b5047d 0x12d2410c5f3093a))) (q (q (w 0x16ec27d4823888a 0x172c32a44f589ea 0x12241a744fb8b8a 0xff2413c493104b) (w 0x2f400548298b66 0xfa41f680271057 0xfcc2de83ea905b 0x1784309863a87d7)) (q (w 0x20be1dd83dc87e7 0x20c607780bb01f9 0x101620285c50815 0x31c419c2fd07dd) (w 0x1b3e3b886ce906b 0x20de33b86750f99 0x20e615c82bd0359 0x18fa41dc4cb0a15)))) (q (q (q (w 0x1f5241ec6130cce 0x1f5a41fc66b0cc2 0x20fe41f880f0cee 0x180e30285b70c05) (w 0x12f2302c77b0e45 0x184c31f48418762 0xa7c2f1883c9087 0x211e2ed85fa908b)) (q (w 0x132424c2c50359 0x199c3e9404d8636 0x20fe41f880b101a 0x1f3a425c5510c05) (w 0x13c2426c7930a92 0x1022427c2fb0aba 0x16ac32648518632 0xfa242ac3fb10a7))) (q (q (w 0x184c31e485785ea 0x128418d840a90b3 0xc6c202440b8be6 0x2176332884290b7) (w 0x1ad242fc5230fe5 0x152c30146b58ef6 0x218e2e3824a90c3 0xfaa432c2110359)) (q (w 0x87c174486785ea 0x21ae1d884c690d3 0x1ac2436c55d0c81 0x17843f046938d26) (w 0x87c2cf46b18bae 0x1b743a8872890df 0x6b2438c1a5068e 0x8c412548738b06))))) (q (q (q (q (w 0xdf41c1885490eb 0x215618d800a8707 0x1b7e0d286970dbd 0x18fa43bc5b109d1) (w 0x6b243cc2ab0bc6 0xabc16c487b8c2e 0x11ac2f083ec90fb 0x115c234834e90ff)) (q (w 0xcec1b0833c9103 0x22160df81ac9107 0x11b4443c5630c81 0x222e18d84089113) (w 0xbd423480bd07d5 0x93c2e983f0911b 0x223e2f4814d05f6 0x672448c2570bf9))) (q (q (w 0x154c3204893843e 0x225e1dd83de912b 0x10da44cc60f0ca1 0x118425e489b8c2a) (w 0x227e2d983de913b 0x21e236ec6dd0349 0xe3c2c548a188ca 0x22961b4859c9147)) (q (w 0x3d61e880f5086d 0x229e2b282150b4d 0x22a62a7821f0335 0x90a416c8811059) (w 0x30c1f548ab826a 0xd3c005846905ea 0x22b641683c90796 0xd3c457c46910cd)))) (q (q (q (w 0x182431648b18792 0x22a45ac2811167 0x10d425240fb81f6 0x10d60868107071a) (w 0x175245bc2fb09ed 0x2a412148b98c3a 0xbd41d4833e9177 0x20b406288b0917b)) (q (w 0x22fe2d6862c9163 0x22c62ed841f1161 0xfea460c5b3047d 0x19cc2fd48c388ee) (w 0xd1c302876c918b 0x19a42fd48c78aee 0x232e30986549193 0x1b64466c7770d15))) (q (q (w 0xaa40d648cf800e 0x233439248d1852e 0x18aa466c347000e 0x1ddc39248d38aa6) (w 0x235e2d484e691ab 0x10da46cc3bb1185 0x13c246dc0f308b2 0xab40d648dd8ad2)) (q (w 0x4d427442998532 0x1a5634b869491bf 0x18a234bc0a907c1 0x16bc27248e18aa6) (w 0x2ec43a48e387b6 0x239609a817a90eb 0x167a473c3071185 0x23a630486290aa6)))))) (q (q (q (q (q (w 0x1952475c2810c59 0xca42d248ed8942 0x23c608b84b491df 0x110c1ee83bb0f75) (w 0x2d41ee48f3816a 0x23de22188f091eb 0x167c1c38567069d 0x23e60c483878b4a)) (q (w 0x167247dc5670b39 0x17ea47ec5a50386 0x15b247fc5db0826 0x17f2480c59d11fa) (w 0x16e430c81ad11f2 0x6b247cc04b02d6 0x23ec1a74903870e 0x6243018329035a))) (q (q (w 0x19541c6849b1206 0x7a40b582c311f2 0x6240b548f98096 0x17f447788fb83c2) (w 0x23e432b85b90bf6 0x145428885ed0096 0x240e30d81ac91f3 0x23ba482c28105b5)) (q (w 0x241e025816b03c2 0x144428a85ed0bf6 0x24240c488ee9213 0x14442f685fb0a2a) (w 0x7cc469859e9217 0x24161408117120a 0x1ee2486c499080d 0x2412485c90b0bb6)))) (q (q (q (w 0x241630485150a22 0xba417382a11071 0xb8a488c11f121f 0x8440d688390522) (w 0x244e0b3811f1222 0x5e402c82230f05 0x1e540ad81f3026a 0x1f2428a891311de)) (q (w 0x1e9c2ec87dd120a 0x17f42ed86030bba 0x176c3f285110bda 0x14442f6890b0bfa) (w 0x17743d147a791f2 0x242e1cb84b8920b 0x1ed2489c6090c51 0x17f412b818911d2))) (q (q (w 0x145428885ed120a 0x238427948e98886 0x22462ee8890922b 0x23aa48bc5ab07b9) (w 0xb8a48cc6090886 0x1a2c003491b823e 0x21bc3db468b8d1a 0x182448c86290aa6)) (q (w 0x1f1c22185150a22 0x176448a468d91d2 0x4b409a880310df 0x24562d983dc91d3) (w 0x17642784919816a 0x24644748240923b 0x14443d08917016a 0x23e434684430a26))))) (q (q (q (q (w 0x2452474c7a7016a 0x21bc3f449198886 0x2464120812d026a 0x20bc28985110632) (w 0x2d447484430c12 0x2454120486f8f4e 0x21bc18c879691d3 0x1a3422180b5105e)) (q (w 0x392437c8f90f4e 0xd942b64915822e 0x1ea248cc59f0b4a 0x17743da831911b2) (w 0x16407147a9860e 0x21bc3d48908923f 0x1a3647c87a70d1a 0x18a23d3c6df0ee9))) (q (q (w 0x59c0d647a986b6 0x2426078810090df 0x8fa467c8cf0349 0xa0405a89218b5a) (w 0x1b640d248eb91d6 0xf742d586288db3 0x24962d686289247 0xd1a493c5a909c9)) (q (w 0xa3c0d647258e4a 0xa9c14a81ac851f 0xf6c2d5862c9253 0x24b607984369257) (w 0x13ca497c6190936 0x227c12049318aba 0x24d60e2824a9267 0x8d249bc0b50481)))) (q (q (q (w 0x45c25b40a5814a 0x24e6112824e846b 0x17f249dc56b09e5 0x16b4328493d8ce6) (w 0x250622083da927f 0x1a163438685000d 0x20ba343c9290495 0x19a43e34943816a)) (q (w 0xeec18388c3128b 0x186424d865e928f 0x252e23784b49293 0x1f1434689470f75) (w 0xbac1ed468d8632 0x2536339868c928f 0x16924a7c6130cad 0x17f428a804b11f6))) (q (q (w 0x175c4a685fb0652 0x1a3628885ed0d1a 0x241a4a6c3bb07fd 0x17b42fd851502ce) (w 0x1e9a483c5d70a22 0x19440ef85770562 0x23bc2fd49518c9a 0x12c483816a91df)) (q (w 0x6242eb88ee920f 0x17b42fe8515120e 0x22c20c4c5d70a22 0x180228ac04b062a) (w 0x19cc0c448b1883e 0x23be23b84b48313 0x1454346c68d0f71 0x241e05880e48a2b))))))) (q (q (q (q (q (q (w 0x20b2469c28111a5 0xf1c20985db0096 0x3fa416c68d063e 0x107c456495381de) (w 0x1752456c5db0096 0x43c078861f014a 0x22b41a68391071a 0x205c1dc80cb055e)) (q (w 0x1eec23b88c30802 0xc1c323882d0f8a 0x14540c485130bda 0x242052c68d0bb6) (w 0x22fc11f409180de 0x6263bc86b2821f 0xfaa052c0a51289 0x11dc3d043038606))) (q (q (w 0xf0446145138f2e 0x187e161865e8a2b 0x176c359c41f0bf5 0x1a3428885ed014a) (w 0x1446221862c814b 0x1d2a346c20105b5 0x181624183470c0a 0xa3a30fc61b0c3d)) (q (w 0x154c318428f8536 0x22b621087bc905b 0x90a47cc8f90f8d 0x255e09a8955816a) (w 0x17ea4acc12d0485 0x123c25f495b8842 0x257e17583ea92bb 0x23e4052867f0ff5)))) (q (q (q (w 0x139a47cc8f90cd2 0x258e12089618b62 0x167a458c5db1161 0x18024b2c5a506ca) (w 0x15042fe49678a96 0x25ae2e884f892d3 0x24a4b6c20d05cd 0xa840d6496f80f6)) (q (w 0x86417442918522 0x1c3e3bd870e92e3 0x55c12449738e5e 0xba24bac1a9045e) (w 0x15cc43849778256 0x108443049798ae2 0x25c614d897092f7 0x11844bec3a7098d))) (q (q (w 0xba410c883892ff 0x118c263498185c6 0x14bc2ec86009307 0x85c41c49858bda) (w 0x9d24c3c2e305d2 0xbac274498981e2 0x26362b785169317 0x18f24c7c0f101fd)) (q (w 0x19f445049918aba 0x22160f188849327 0x25b24cac0410a39 0x1744124496d8576) (w 0x15ec32a49978b76 0x16ec2e8824c9333 0x1a5634a80069337 0x14324cec0790125))))) (q (q (q (q (w 0x24d4126499f8996 0x26860118102926b 0x195a4d1c4cb0a1d 0x14dc19e49a59206) (w 0x10c04549a78762 0x20e417349a9807e 0x11741f649ab824e 0xa8c14981ac935b)) (q (w 0x2636183898c935f 0x269a4d8c6090c9d 0x160c48149a7863a 0x1c424d9c65d0cb2) (w 0x2356179834711aa 0x15ec30f88491365 0x172427c49b58be2 0xb0c32c44f98c76))) (q (q (w 0x19724dbc903035a 0x55a32dc65b0b82 0x23fa32ec023038e 0x19fc4bd48ff8bde) (w 0x102e06a840a92f7 0x24ea45bc5e5116d 0x177c27c493b8bbe 0x261e091898689f3)) (q (w 0x1221c1c47d0705 0x1a44003404983ca 0x1a26344800683cb 0x692003c68f000d) (w 0x1b5c0d2468f8daa 0x69636d81a48d23 0x8b236ac6ed0459 0x1bc411646d78dde)))) (q (q (q (w 0x1bae375822c8db7 0xd1a116c6f30459 0x1c8c1a346ed8e42 0x1bc639383468ddf) (w 0xd1a379c729068d 0x1cec1e243478e56 0xf1639c83c48e43 0x1332391c7550999)) (q (w 0x1de436444cd8eae 0x1c9e3bc87488d93 0x1a3a394c7790ed5 0x1de4375468f8ef2) (w 0x1bb63bc86ec8dd7 0x1aa21e2c7790789 0x1dec35f46a98ef6 0x1bde3bd86f68d7f))) (q (q (w 0x1d8a395c77b0e7d 0x1dec34447398ef6 0x1a463bd86908d13 0x1aaa377c77b0ddd) (w 0x1ddc36046ab8eee 0x1b363bb86cc8d83 0x1c6a388c7770e21 0x1ddc3ae471b8eee)) (q (w 0x1b563bb86d48e77 0x1b0a391c7770e45 0x1dc438946c38ee2 0x1a8e3b886a28e27) (w 0x1cca372c7710dc9 0x1dc400347338ee2 0x6963b881a4800f 0x1a72378c7710de1)))))) (q (q (q (q (q (w 0x1d4438a469d8ea2 0x1c763a8871c8e2b 0x1d1239ac7510e69 0x1d443a7473f8ea2) (w 0x7963a881e48e8b 0x1c22379c7510de5 0x1c2c35247098e16 0x1b1e38586c68d4b)) (q (w 0x1b4a35cc70b0d71 0x1c2c34f46d38e16 0x1bfe38586fe8d3f 0x1ba235dc70b0d75) (w 0x1c2c11646e98e16 0x1c2e09a8962845b 0x8f23a4c13509d9 0xd3a3a7c13510ee))) (q (q (w 0x89c46747518922 0x8fc09987558452 0x72c31f47578486 0x534118824c8ebb) (w 0xec42a7833c8ec7 0x1dc61ad88708ed7 0x1dde27384e9036a 0x1de629c857b0b3d)) (q (w 0xfc23bdc3a50979 0x15bc327487785d6 0x26e6012824892c7 0x40a4bac975045e) (w 0x16a431449bb8cba 0xef446649bd89ce 0x227c11f49bf877e 0x18fc0e1887a9383)))) (q (q (q (w 0x57c467487b8c82 0x184c32c49c382ba 0x8bc4ba824a938b 0x85c10581ac92eb) (w 0x6040278094938f 0x27260b7812d0cba 0x2a44cc4731131 0x27407549cb8176)) (q (w 0x27361178988813b 0xb944e389cf8c2e 0x10e4303863e93a3 0x236a4e9c4b10ca2) (w 0x236e30a8499079a 0x8c41e780d3014d 0x1dfa053c0bb01de 0x1c35749d5938e))) (q (q (w 0x2b401b89d781a2 0x394071817f0166 0x276e094877e93b3 0x27524eec4d90b69) (w 0x44408a82e5139e 0x10ec23984b4939f 0x278625089c493bf 0x22524f1c5f31389)) (q (w 0xb043e349e58872 0x27a621c84b493cf 0x1bea4f5c6170c7d 0x27be14589ed834a) (w 0x12844f8c2c113c5 0x35400549f38cce 0x171c118840713eb 0x27240df815693ef))))) (q (q (q (q (w 0x12d423789f7049e 0xfb41f7843905fa 0x272620883c702de 0x1394273813705e1) (w 0x27e608e878093ef 0x3144fdc41107d9 0xf1c2f1846b13fb 0x28060de89ee93ff)) (q (w 0x2082501c0c507d9 0x119c42b48218626 0x281624c834e90af 0x18c04a4a07893e) (w 0x199c1724a0980da 0x283633389c49417 0xf724cec05f1339 0x1e40264a0f8872))) (q (q (w 0x284e16082e49423 0x3ec0834a158cce 0x2c02f80d500f2 0x22a07dc0a70182) (w 0x1f1a045c07900de 0x6a083c9e71416 0x4dc02b80b305de 0x216e06a885a8037)) (q (w 0xa1a505c4430971 0x28663478a178dea 0x20ec403426984d2 0x18a250dc3070632) (w 0x27f2134c63104d2 0x181250ec3c70bd2 0x287e459862d0c16 0x181436e82650c9d)))) (q (q (q (w 0x3544454a218de6 0x13b402b82f09117 0x127c2024a238302 0x2c06a831b069e) (w 0x289e306862c944b 0x2a514c5f30cbd 0x28b65048a2b933a 0x27d241ac5e91069)) (q (w 0xed450449f581a6 0x29c06a877f0016 0x7540eb864e945f 0xabc33d89ce9463) (w 0x2b42d980eb04de 0xa3417683e107b6 0x1ad437b86910dde 0x8dc51882050dc6))) (q (q (w 0xa3608a8117036a 0x178c303867b0c79 0x11cc1464a338556 0x154c2588a3308f2) (w 0x75c329428d8556 0x1ba41028a3383aa 0xd5c256855b0ed2 0x45408b81b5051a)) (q (w 0x13403789a8851b 0x17c03c80d5095b 0x28244e8800b1072 0xaac3c6867b076a) (w 0x199c42c49a9814e 0x7cc14689a9146b 0x45408885e30aa6 0x29c515428d8556)))))))) (q (q (q (q (q (q (q (w 0x1e04515c3b51412 0x4440f9828d146f 0x258a146c115022e 0xdc34249638c0e) (w 0x2b427180e302fa 0xf741ed80590166 0x1bb439a83bd073a 0xdd42ad87610ece)) (q (w 0x28e625c84b506ae 0xa3451dca2b0f15 0x6d451c8111022a 0x1e4256428d83e6) (w 0x2744005883900be 0x1dfc33d83b51412 0x12b605382ab145e 0x168c4e8c5651071))) (q (q (w 0x12b2517c3b50cf6 0x26a2256c1150222 0x28da4d4c2ab142a 0x45408b8111095a) (w 0x193c2b785a2895b 0x276c0834a158aca 0xe7439686ed13be 0x285251bc2ab03e6)) (q (w 0xd1c36f81ad0c22 0xb9415782bd0572 0x277c155811f0cf6 0xaac08f8106942b) (w 0x159415d89e29473 0x28e251ec67b146a 0x28dc0fe81f7142a 0xdd41cb82ed03e6)))) (q (q (q (w 0x28de05480e4942b 0x1eda51cc6ef0e5d 0x28fe51c839d0402 0x5f2520c261048d) (w 0x290e02980e3006e 0xe7402c80d101c5 0x1c34a86af0e6e 0x2b4520812d1486)) (q (w 0x28fc1de83dd0152 0xbb40b782ab142a 0xdd414688e305de 0x7cc25684b9096a) (w 0x44408a8a3a800f 0x19bc08f8a12851b 0x1e00387c4895b 0x1cde37687610ab5))) (q (q (w 0x28ba50ac05702f9 0x18f43c182af12c6 0x178c33d89ff05ca 0x45408889a9053e) (w 0x28ee41c82e4945f 0xa7c33d8a3f8aca 0x1f22517c111145e 0xa34517811713fe)) (q (w 0x1cde0da873693ff 0x1932509c66f1425 0x1a3c3704a2f8aee 0x5c2764a45840a) (w 0x1c0f989fe948f 0x18f44b185a293ff 0xb9415788390aca 0x28e41ce49638cf6))))) (q (q (q (q (w 0xe5c0f989629473 0x292614f85e313b6 0x292e2fa83190805 0x41a526c1b50ab5) (w 0x27c2083c29f03e6 0x41c091878d0cf6 0xd3a083ca4908de 0x101422a89f18626)) (q (w 0xf1c208885707da 0x1c5a524c5e30f72 0x5c527c2f10d2a 0x1a1435380b894a3) (w 0x2a40658a4894a7 0x164524c0e501c6 0x12d4237810714ab 0x104420341078972))) (q (q (w 0x5dc5244a57878e 0x28e41a9835709da 0xdd4237847314aa 0x295633188ca9493) (w 0x1f043e385f50af6 0x27dc52dc4cb14b3 0x1cbc3878739149a 0x29761ba846f073a)) (q (w 0xd4c1ab8a5b09c9 0x39252dc46f14ba 0x17cc52b4a5d802e 0x1f243eb80cb14bf) (w 0x296c02c820101c6 0x12e400381071492 0x1e4ff84b508de 0xa7c2f189db12c5)))) (q (q (q (w 0x258e51e87c6820f 0x24e62da812d1271 0x1b624ffc6ad0171 0x193a51ec26b0daa) (w 0x1c3e24a498aee 0x8143748346800f 0x18a451881b30aaa 0x1824459847308f2)) (q (w 0xa7450987c68dd3 0x45c08887b714b7 0x45c0f986e914c3 0x99c2da46e9822a) (w 0x12e41ba8a3894c7 0x1824314855508e6 0x136c287857694cb 0x290c01b80391442))) (q (q (w 0x39407180ad01a2 0x6cc5188a6500b2 0x1dcc37886af1166 0x18a42aa84730de6) (w 0x288625c83750c12 0x1abc06880010171 0x25c37686f10d4e 0x299402c80e501c6)) (q (w 0x11cc25c8375046e 0x288430486290aaa 0x288626585b48d5f 0x1cd431485550739) (w 0x81452286e70c1a 0x18c2532c3750dcf 0x29a62ab8a678366 0xa1c37d87330739)))))) (q (q (q (q (q (w 0x12e41ba8a6b943e 0x155417688e294db 0x29940d18a6c94df 0x299653784b914d2) (w 0x1b74536c7350739 0xdd450f827b14e3 0x29d613d8a2694e7 0x29940fa8a730971)) (q (w 0x275a532ca6f14d2 0xef41ed84e31486 0x6c056860504d2 0x2040fb80e501c6) (w 0x29bc53280590402 0x6e25c837514d2 0x12e41ba8a690dcd 0x9a652b87b88103))) (q (q (w 0x1b9e1ba823714d5 0x12e2532c1231425 0x249c31446e78dce 0x1b9a535c55506a6) (w 0x29ac53480810346 0x29c2040c6e90972 0x29d425c8a6b06ea 0x25ce4b9839c8dcf)) (q (w 0x29a404081f50dcd 0x136c2da40818dd2 0x29c625687e48dcf 0x295e40485f514ad) (w 0x1f5a538ca71095a 0x297e10087c914be 0x132c2da842d0c09 0x18b413b826714e2)))) (q (q (q (w 0x29c6065846f0c1a 0x1a3c37a8287143d 0x32c52f823714e2 0x16410081f701c6) (w 0x1abc00d8a6b0102 0x11bc37484b906ea 0x1c53481f3046e 0x28cc1328a448037)) (q (w 0x1f5a040c8b3102e 0x7cc53046af8942 0x297e0968a408dd3 0x45c08a808114c1) (w 0x1c534801b096a 0x29643e2400783e6 0x20601c850e8037 0x29660eb81d3133d))) (q (q (w 0x203c3c681231351 0x15c05980e49353 0x29c626584e694d3 0xf741f082ed137d) (w 0x29de1bf850a94e7 0x15c52e4a7986f2 0x38c04b869494bb 0x29ee0bb813701ca)) (q (w 0x20252bca570fc9 0xd4c1784081806e 0x29fe250880e94fb 0x1392540c57b0b49) (w 0x4dc5234a838996 0x1a1453d8a14948f 0xe7250ac7610ed2 0xd3a53dc3450686))))) (q (q (q (q (w 0x258c219836b093a 0x178c14f883d10b2 0x2a163e287b70f8e 0x1f14543c67b0f6d) (w 0xd641af84ec9513 0x2a36056844c9517 0x1c94378868b0e86 0x10a404d83c4951f)) (q (w 0xf1c4fd409b87aa 0x27ee1558a4087ab 0x11343a1871305e1 0x27dc1ec84e49523) (w 0x274c15789ce93ef 0x1f143db85e3053e 0x1c25584af1512 0x276c51f8640895f))) (q (q (w 0x7cc3e287b7053e 0x4b452149cf8872 0x1734523824f13ae 0x18fc05480970aa6) (w 0xa7c07180e50c82 0x1f143db80590bc6 0x18fa4e7c439139e 0x1a4e9c24f0b9a)) (q (w 0x12be2578a89139e 0x27fa4e7c35f0e6d 0xac443881a50882 0x25c520827705ae) (w 0x4dc07180e50152 0x5bc11b812d02ee 0x7ec0fa81170592 0x29224ffc479084e)))) (q (q (q (w 0x21c437782b10eda 0x2a2c2738a710b52 0x11e44e789ff147f 0x7ec0fa8007084e) (w 0x1b7c3b449ff895e 0x2e2549ca4d1493 0x16a43264a958876 0x2a54438837713ee)) (q (w 0x69436f86ad0e2e 0x9dc16b82b11526 0x39405480971482 0x4b40bb813701c6) (w 0x7d4164816f046e 0x45c25b835503f6 0x273c158889893ef 0x16a44a849cf9526))) (q (q (w 0x273e4e784e714e2 0xac42d48a9309cd 0x273c1bb86530c9a 0x27fc25b89f706aa) (w 0x7ec0fa8117000e 0x17a41ea44af895e 0xac43088650939f 0x198c33d87d693ef)) (q (w 0x2a5e213860493ff 0x27fc3ea866f101d 0x2a6650e87c893ff 0x1392542c9ff1509) (w 0x178c4e94a9b86be 0x2a762bd865a93a7 0x2a4254fc5e90fc5 0x12bc5424a9187b2))))))) (q (q (q (q (q (q (w 0x2a8618c8516950b 0x202551c57b0a6e 0xaac4e94aa58996 0x1aa454a86ee954f) (w 0x6a354c39d0e5e 0x2a9454ac7c70942 0x25c09b84af13ae 0x45c0bb80e301ca)) (q (w 0x2a2c54b4aa9950a 0xbc452684ec952f 0x2b4397870f0e72 0x2a5c25b86a9073a) (w 0x38c02b80df1516 0x285439f8a8c8d53 0x2a442768a4d0ece 0x15c0ba86a9068a))) (q (q (w 0x2a2c52180e301be 0x29f421d86ee8d53 0x1c3c39c8a4d09da 0x2856545839d0e5e) (w 0x2934546ca7102c5 0x1a5434487690d96 0x2a460be80e5012e 0x285654b8a15096d)) (q (w 0xc6454bc3b50671 0x2aae404878d0a6e 0x11bc1bc89a30035 0xdcc4d18a948037) (w 0x5d450a801b096e 0x1aa45458a431522 0x8dc08b820103ea 0x1d8436481628037)))) (q (q (q (w 0x13b42748a4d0996 0x6c02b8a5d02fa 0x1c5548a431516 0x2a140fa8117095e) (w 0x17cc33189e08037 0x26c05080e082eb 0x18ac26d85b5078a 0x1b84522826b04ca)) (q (w 0x4542558205102e 0x1824518843d0886 0xe64517409b8362 0x1ac10280850952) (w 0x1ab439486a30dca 0x2e401a8aa50d4e 0x38c072809714a6 0x6c40bb81370136))) (q (q (w 0x182451884450886 0x1ee407d89ce8137 0x12ac40b82af0efe 0x10e40f98111022a) (w 0x1a4c06840fb8886 0x13a426581630da2 0x25c5298a5d095f 0x5f407186a981ca)) (q (w 0x1ca652186091462 0x11e425b83770c99 0x155c0d9862a93c3 0x81402c8728942b) (w 0x3ec4f086ed0dc2 0x111422182370136 0x182450a8a31087a 0x2e437686a68137))))) (q (q (q (q (w 0x4dc07180e5012e 0xac416b40fb82ee 0x28fc43886270dc3 0x26c08b89e101f6) (w 0x10f42228443046e 0x26e3048a151462 0x1ba207dc3c713f9 0xe6437646e98136)) (q (w 0x188c3734729810a 0x249e493862a8dcf 0x249a4fec4a10f8d 0x1bac14382f10dce) (w 0x1ac39482050346 0x1c4c35186e50df2 0x1ab43558035078a 0x25c05c8a530d4e))) (q (q (w 0x8dc37480e301ca 0x6c4221843d088a 0x1b9a102c13702ee 0x9ec16b892704d6) (w 0x110c22282f10d1e 0x1a9c35683c50e26 0x38c07280970172 0x4dc102811703ea)) (q (w 0x10f411b81b102ee 0x25c52940b98886 0xf16014800a840b 0x295c351c5f304d1) (w 0xb5c31384ec8d4f 0x1c0438682b705e2 0x1a9a355c6910d1e 0x1aac3068a2113fa)))) (q (q (q (w 0x11144eb80a1013e 0x32c08b8a430886 0x2974257817c8d4f 0x290c353800300ae) (w 0x273c3dc44af822e 0x1aae06f80a90d4f 0x45c21c8443095e 0x2e404d81f503f6)) (q (w 0x296a257c0070036 0x1b9654c86ad93b6 0x1aa40be46e983e6 0x8dc374805903ee) (w 0x38c02c86e483ef 0x7cc5308a4303ee 0x155c46b8a1483ef 0x2e425781f68d53))) (q (q (w 0x10e400d84430136 0x2fc0054007800e 0x26e2b281568037 0xf72003c0070f7d) (w 0x299a05cc0ad0142 0x278415b41f7836a 0x21c43488701095f 0x1b9616d82d904ca)) (q (w 0x9a2374c57b0cbd 0x2902134c5f30942 0x9a4389c7e5018a 0xacc0ec817b025a) (w 0xb240b780cb0dca 0x1aac16c82db04ee 0x10f431282db0506 0x9a616d8439088a)))))) (q (q (q (q (q (w 0x6f40bd8a431519 0x1c1434886cf0262 0x9944f746ab8e02 0x1c5a367c2d905b6) (w 0x29c451181630da6 0x6f40bd8a8b1486 0x1b3e16d86cf0262 0x1b9609b80570301)) (q (w 0x1ca62138a7b096d 0xd041aa8483096d 0x1ccc39f8729089a 0x1bd437d86fd0e4e) (w 0x104442847298516 0x1643944851878e 0x67c15981d902fe 0xb6c16c8265046e))) (q (q (w 0x9a611b82690d9e 0x58c36584af0ddd 0x29c427385a91486 0x27bc09881bd02f6) (w 0x110422182650d56 0xce2257c2370876 0x201c50d83b50a6e 0x198c31f46ab8f16)) (q (w 0x1aac367c5e30c26 0xefc1ef82eb1556 0x14c02c8685015a 0x27644cf86f5009e) (w 0x77c15981d90516 0x10e411b84af033e 0xb6c16c826504ee 0x1c13484430dca)))) (q (q (q (w 0x39401b820484d3 0x1a9a257c17f01c6 0x1f92353c7b9018a 0x10e435346ab943a) (w 0x249e2f18a9e8e53 0x2a4e7c12d0301 0x282450ac0a700f2 0x286e1da82230126)) (q (w 0x3940c080a914bd 0xb940f781ac943b 0x88c30b85650126 0x276c43c8641076a) (w 0xa7454487c50efe 0x288e02780591443 0xa7454489d30f89 0x273e07280a9139e))) (q (q (w 0x1c3db84391446 0x9a6394844304d2 0x1e0a511c20d0359 0x28be07d8a1b9436) (w 0x13c51785e91435 0x28be4dd8a409437 0x21ec182859b0671 0x23404981e100e2)) (q (w 0x17c18d83b5009a 0x304005807901aa 0x29c2f182ab145e 0x45c08887810faa) (w 0x88c146404d822a 0x1942146c1150f16 0xa744d482e5055e 0x159430386171446))))) (q (q (q (q (w 0xa7433d864110f2 0xa74146883d0222 0x13414685e3022a 0x12ac39483d30886) (w 0x1360b7843904d2 0x474134c0fb0f05 0x8dc37284af00b2 0x32c50a810c851b)) (q (w 0x9a405480c101be 0xa3423782af145e 0x12d413b84af00b2 0x2a6416d82d90dca) (w 0x134003816f046e 0xa3637284ae84d3 0x1f7a2cdc16f1439 0x7644cf86ab0dd2))) (q (q (w 0x1cbc34881df0566 0x29ac2378375073a 0xb6425c84b5055e 0xa0c13d828d00b2) (w 0x17a449387c905b6 0x8dc13485b70b72 0x286a134c04d000e 0x12bc02c87830252)) (q (w 0x3ec146c2370dca 0x1aae09684ec81f7 0x3ee134800701f5 0x9a407d85e90519) (w 0x1a2c39840fb800e 0x164539839d015a 0x9dc50f426980a6 0x29bc134828d8b36)))) (q (q (q (w 0x238a394c37514d2 0x1f52471c35306ae 0x166c13b82db0556 0x1ca44718a6904d2) (w 0x1c25c84b506ea 0x18a2394c0fb009a 0x1c941ed842f09c6 0x2e401b868b137e)) (q (w 0x9a4071818102fe 0x9a201bc37514d2 0x12d4471837514d2 0xb244e740b98972) (w 0x12d447180370172 0x3ec02680070972 0x88c3bf40378e52 0x3ee08b87b68173))) (q (q (w 0x2982394c4790ca1 0x98c132872913aa 0x1a2c0de86f9050e 0x16ac1df86290c5a) (w 0x14c06e8a7307ba 0x1b9408a8117046e 0x17c06a8a108df3 0x29c50489a98016)) (q (w 0x4443bf8223076a 0x2e453049cf822a 0x3bc4d44a11822a 0x40c07f877f00da) (w 0x18a427183e10152 0x56c14e8a110c12 0x44437c818102fe 0x13c51046f9822a))))))))) (q (q (q (q (q (q (q (q (w 0x1e324d4c115022e 0x56c4e74a118446 0x3ec37c89a902fe 0x13400380370d4e) (w 0x37c0548a40806f 0x4b438986a30196 0x1a4415981d902f6 0xb6453a82770506)) (q (w 0x12d4237816f05b6 0x31413b89c88d47 0x1e042f48a1f023a 0xe5c00386a30f92) (w 0xdd4535839d0e5e 0x16402684b9096a 0x12d41ba828c8d47 0x1c35184b914d6))) (q (q (w 0xd4c4b9428d809a 0x76450046a394fa 0x1a9e132817b09da 0x29ec24182b313dd) (w 0x1bd437d87270e66 0xdd435381310516 0x166c02c86a304ca 0x8dc16d82d904ee)) (q (w 0x12e425a83750dca 0x1a9e4fa84048b37 0x10441a788350626 0x1f541e3846708aa) (w 0x12d4237859b0f92 0xa340268037000e 0x18b43058482806f 0x68c0b1428d9166)))) (q (q (q (w 0x13a42ab84cb050e 0x120e37b817b137a 0x1bbc23989d50d59 0x120c098828704c6) (w 0x16402982c9046e 0x1b24393828d0dee 0x1a8c1ce872f0e5a 0x12d41ba86e500b2)) (q (w 0x12ba146c4b914d6 0x1b941468483846e 0x258c1118106851b 0x11bc1cb87c50efe) (w 0x1f12083c059124e 0x193a083c107053e 0x1b9424144af8c22 0x12e425a828d020e))) (q (q (w 0xde0268007006e 0x2162083c5811195 0xa362f182a90aca 0x238c1ba826913b1) (w 0x1c53484b9096a 0xc12003c037009a 0x3ec00340379412 0x3ee445800a809b)) (q (w 0x9a608882231455 0x9a4241c1150efd 0x1e3df8007009a 0x1361a983571035) (w 0x47c4d9821905c9 0x1562134c66f0582 0xd5c2cdc6f30ece 0x1ab63ba85768d47))))) (q (q (q (q (w 0x73e0378565039d 0x100a37bc283119d 0x14a43df46f99296 0x169a003c0070e27) (w 0x18b2393c2e513a2 0x9ec37049278c16 0x7d40fd86dc8dc3 0x258e06289fa9297)) (q (w 0x1eea4b9c2b305b1 0xaac3674007800e 0x2726331828c9353 0x28b24e7c4a3069d) (w 0x1c1415b49f5823a 0x1e00387c29403 0x113250ac5c90cbd 0xf6a50dc6ed0e7a))) (q (q (w 0xd40414a1d877a 0x83415d89a4806b 0x13a2041c66f0432 0x1dcc2bb49a58996) (w 0x28861ab8628943f 0x28ae111812305c9 0x88c1da81230e4d 0x15ec4b247278cf6)) (q (w 0x19bc2bd80830a6e 0x10441e38a4a945b 0x28fe2b7864c945f 0x147428b81ed0359) (w 0x18fc2b285c90c2e 0x15f41a74a438c82 0x295e18c833c9497 0xea41a74a5b8a6e)))) (q (q (q (w 0x27a43204a5d8742 0x2986444834e94bf 0x18a2533c6170c79 0x12d253ec3db09be) (w 0x7c44db4a8586ea 0xa3614689e31196 0x18f24f1c57f0a3d 0x2a360d688d10aca)) (q (w 0x15ec32a85c90a31 0x145a548c5350cd2 0x29454ac6550b92 0x19a429a8a910af6) (w 0x2a6616289b29523 0x2a7e23c84730de5 0x11cc3924aa98ca2 0x104c1f64aab88f2))) (q (q (w 0x110c25a4aad878e 0x19cc1558888955f 0xe6e1cd84b89563 0x8645114ab38882) (w 0x2ad622187c49447 0xcfa55bc3c71069 0x182c31442f985f2 0xc4c24f84029573)) (q (w 0x24a4117824e9577 0x83c1e28abd835a 0x304504833f0436 0x2afe1da800b00c6) (w 0x2afc18d805f0679 0xc1419d4abf876a 0x29c55f4ac19106 0x10642ee877f023a)))))) (q (q (q (q (q (w 0x2a55fc0070bf2 0x2adc0054ac381a6 0xf1c4458419014e 0xcf2562c5ef0832) (w 0x5aa563c3b500c6 0x7b628e851703da 0x1ec10d80291579 0x1b40468095067e)) (q (w 0x27e41da80630182 0x11bc25b408d8f02 0x17c1da833c93f3 0xcf40108334957b) (w 0x2b2618283348043 0x2b024ecc52513b1 0x7b428e8009007e 0x1be42e789d90f82))) (q (q (w 0x1c20c85ef02de 0x1be63dc84430f7e 0x1be418c89d90f81 0x16400386730f8a) (w 0x1edc3dc82010f7e 0x1c5628abf0bf2 0x1be605f83ee8bf3 0x259a4dcc9b90495)) (q (w 0x10642f785dd0bf2 0x10e443c45f9800e 0x27662a585fa92cf 0x10642f785dd0bf2) (w 0x182432645f9800e 0x95434085fe957f 0x17bc2ee85f90bff 0x2a2fcc0070832)))) (q (q (q (w 0x29c3c08ac7157a 0xc6c046800a9583 0x29c20c85dd1582 0x17fc08a81170a96) (w 0x17742f784190bf2 0xb0c32b4007800e 0x86c1078903035a 0xc6e2c08900811b)) (q (w 0x17e62b1846707e5 0x17fe2c182c50cad 0x1eea343c0c50d0d 0x2342d24007800e) (w 0x23262f588c8811b 0x18f44dc809b0491 0xb6a04dc5c10b8e 0x137c1ed4ac18506))) (q (q (w 0x2b1e52c82d8958b 0xc3a53cca79096d 0x1c543b34acb8076 0x5c566c55905e6) (w 0x2872567c3dd037a 0xbb440d4ad189be 0x2a1425c481b8aaa 0xddc1b9850a950b)) (q (w 0x2a53cca7915a7 0x24c04a807900da 0x2b5e2bd85a095ab 0x1f0256cc1ff05b5) (w 0x125c2014adb8a46 0x4fe0dc813e95bb 0xf82551c5f31545 0x146256fc2ef0166))))) (q (q (q (q (w 0x17ac323851711f2 0x2b86140862a91f3 0x1312430c41f10c1 0x18ea571c493073e) (w 0x11bc1fd4ae58cf2 0x177c2ae863a95cf 0x17c42bd808295d3 0x265601f89948107)) (q (w 0x1902575c55f0b4d 0x199c4a74aed8aca 0x2bc615d82e295df 0x19ec3c94af392e2) (w 0x266e4cd84f695eb 0x1c36342870d05e5 0xfc257bc06f0129 0x5442794af98792))) (q (q (w 0x17b42fe4afb8ac2 0x145c052851895fb 0x2bfe26784f2814b 0x25a200dc0c70035) (w 0x11ac41e40c78ce6 0xe0c1c24969854a 0x2c061e383e8870b 0x151c581c4190c01)) (q (w 0x196c0f382908a8f 0x244408f82c105c6 0x48c4e382de960b 0x2c1e33586588247) (w 0x272a584c3b10b4d 0x11c425a4b0b8182 0x7dc16d4b0d887a 0xec42624b0f8506)))) (q (q (q (w 0xf72589c4151623 0xf7a216c427085a 0x94c4344b15816a 0x2c662478b12962f) (w 0x2c763418b1b8256 0xfb258fc6090b69 0x176c590c3e9004e 0x92c11883c49647)) (q (w 0x12f21e2c3f1048e 0x160c32d4b258cfe 0x25ae4b5824e964f 0x2ca61d884150979) (w 0x2cae06182fd07d5 0x1ba21dbc3b70985 0xc5428b46e98be2 0x2cbe2f88587165b))) (q (q (w 0x2a824ccc5f11331 0x124432d4b318bea 0x177c4c84b338b02 0x1d8e2f387629323) (w 0x190259ac1c902a9 0x94c1234b37854a 0x13bc1f84b39829a 0x2cf617d83ee9677)) (q (w 0x2cfe2c084a30cb5 0x2b22409c5e11025 0x10542b18ac98042 0x13d25a0cb090762) (w 0x17844d64b4385f6 0x2d1630985fe935b 0x17ea5a3c54b1191 0x2d2e29d8b498bda))))))) (q (q (q (q (q (q (w 0x2d225a6c20105b1 0x4ac2614b498a5e 0x2d462a085fa969f 0xeb45a9c3a5069d) (w 0x354190840496ab 0x175c2f788c496af 0xe241e6834e918b 0xcf44418409080a)) (q (w 0xfc02385ef0832 0x105c33f85fa9107 0x220c28e4b598bde 0x2d6e02384089107) (w 0x23e2548c5ed1521 0x8842d248f98af6 0x2cf62f28b3c96bb 0x104442bc5e110ad))) (q (q (w 0xc842064b5f878e 0x2d861d0833e8643 0x2d8e247841510b5 0x2c4a1d3c3a7097d) (w 0xa7459c4b65891a 0x2da61d884c296cf 0x3925b5c21f0b4d 0xf2c1f64b6d80b2)) (q (w 0x299e2ae8a6696df 0x13da5b8c1e30b45 0x124c25f4b73899e 0x226e242889a96eb) (w 0x196a4b4c5e112d1 0x18ea5bbc3890716 0xd841b283e90b96 0xc6428f43658bc2)))) (q (q (q (w 0x48425f4b798bea 0x114c21b4b7b88c6 0x17bc44181ec96fb 0x133c441c53b0632) (w 0x2e0622188ea96ff 0x2561d780710129 0xebe2ee82550bf9 0x26425c1c2ab10d9)) (q (w 0x16925c2c6130556 0xe2c2cf4b878742 0x198c5a24b898b4e 0xa325c5c5f3168b) (w 0x4b427a428d8cc6 0x2e3e22183da971b 0x31a580c2fb1601 0xf3448640c78bb2))) (q (q (w 0x13dc59a84f0921b 0x13d25c8c5bd0b9e 0x198c31d4b938ac2 0x2e562ef86130aba) (w 0x24f25cbc1db0af1 0x10e4321493d8bae 0x41e24881069733 0x13ca5cdc1c702a9)) (q (w 0x133c4274b9d8ac2 0x3de07b8274909f 0xc1213ac28105ad 0x2e7e19a802106d2) (w 0x19b41a483a50635 0x24a416189cc8637 0x83c4e6c1ad1206 0x8bc1244ba18436))))) (q (q (q (q (w 0x81c4324ba3829a 0x15fc104859e90cb 0xc125d2c6410532 0x145a013c02707ce) (w 0x109c1a343e78be2 0x17d44284ba786be 0x15ec2f8851e90a3 0x211e20e88469753)) (q (w 0x7145d5c02902a9 0x18ec2e484f3123a 0x2eb6339855d10da 0x142c28781db02c1) (w 0x2ec606d84b6975f 0x2ece152867b0c81 0x2ed605780b70d29 0x226a5dbc4431255))) (q (q (w 0x6b244dc451079a 0x18fc31d81cb04e2 0x1d563aa823e9773 0x2b72580c5e51601) (w 0x18b256ec5f3079a 0x6e43184bbb850a 0xc425dec285047a 0x107c1f64bbf86e6)) (q (w 0x2ade2088ab69783 0x139a5e1c115096d 0x2e641ed4bc58aa6 0x214e42983fc978f) (w 0x15dc1ce87350ee5 0x12d41aa864d13c2 0x2f2623b8117096e 0x21625e5c4cf1545)))) (q (q (q (w 0x17c44a74bcd8ac6 0x133c5504bcf8af6 0x1c8637887209543 0x19325e8c6690bf9) (w 0x20ba5e9c60908ee 0x15643154bd58886 0x2f662f8865897af 0xa3a4f1c16713c5)) (q (w 0x25b6579897112da 0xfc2579c0d70801 0x207a5edc5e505f6 0xec420d845f0256) (w 0x2e1e2c08b86903f 0x107c2f5866b0bf5 0x110c1ee466b8bb6 0x225613b889497bb))) (q (q (w 0x22ea5efc4650c7d 0x172c1f848bb84ee 0x257e054895e97c3 0x11321c4c389098d) (w 0x11dc478444d86aa 0xec420d84c697c7 0xdcc2d588c297cb 0xe5c25b4be793c2)) (q (w 0x2fae08b82da97d3 0x43a47cc53511f1 0xe2c2c54bed8886 0x158c1d685a697df) (w 0x2fce152899097e3 0x9a5fac2a51111 0x176c556402786ce 0x2f3e3318bce955b)))))) (q (q (q (q (q (w 0x2fd2580c4111601 0x148c4d14bf58cf6 0x2fde291899e9347 0x29925fcc5231549) (w 0x17b40524a658446 0xd961b18364814b 0x299a583c5eb160d 0x198c5c24a678bbe)) (q (w 0x2e8e2f38ba2970b 0x29c24f1c53913c5 0x111c40d4bfb8a46 0x28b62f88a2c9037) (w 0x26a343c5e90d0d 0x17a41e2409b8b6e 0x2eb62ec8bac878b 0x1aa2546c5e31519))) (q (q (w 0x47456a46a98362 0x2d0633c8b4095ab 0x147a5d2c5391749 0x29ba28dc51b0b86) (w 0xd54471451f888e 0x29be2a08bac91c7 0x132535c35514d5 0x17cc146404d888e)) (q (w 0x149c29487fc851b 0x10ec2208346975b 0x237e26588de97fb 0x2cea5ffc4651705) (w 0x18fc32089d30b96 0x2cee06282ab08d6 0xcac2d28585069d 0xda40ab8191031a)))) (q (q (q (w 0xfc412581ad0052 0x185c30a81c907da 0x274c32085cb0b9a 0x11ac06282ab10f2) (w 0x148c46f418d8bc2 0x300609e82408323 0x300e0af805302f9 0xeda465c6651195)) (q (w 0x86c2d343b78cda 0x19740908102980b 0x185422c8878980f 0x24f62a6893c90f3) (w 0x131a604c7350ecd 0x199c5ec4c0b8766 0xaa43204bd98c26 0x106c25e42a98aca))) (q (q (w 0x25c5284c0d8762 0xff2607c0e501c6 0x4ac2634c11819a 0x1a0c1d8841b08be) (w 0x233618488cc9827 0x305640c83fb019a 0x305e377874b0901 0x6c1f8832507d9)) (q (w 0x17cc1e6840c8037 0xd1c21f83da9833 0xf6a60dc6950e1a 0x1bda60ec4470f52) (w 0xf741ed862d002e 0x307e0d881428def 0x130a1c4c3890981 0x130a610c3ad08c6))))) (q (q (q (q (w 0x1c2a611c39f0922 0x44c56c4c25816a 0x183c23d864c95b3 0x30a638f8310984f) (w 0x30ae23d847d10e1 0xfc2322c2270c89 0x12d2616c5bb0b9e 0x1f021aac4b706aa)) (q (w 0x2b6c3df4c2f8bda 0x1d0e37887429863 0x14c45504c33889a 0x28e40ff88709543) (w 0x139c1ad855a986b 0x30de09a84cb11be 0x6fe0e481bf0b41 0x1a6602d86850d31))) (q (q (w 0x30e60a081e50d89 0x30ee2fe85eb0f8d 0x30f636c86cd02c1 0x12d261fc47d0ca5) (w 0x1672620c4710876 0x25da621c5630752 0x4d412049778522 0x66c00f8194988b)) (q (w 0x1bb439e8448988f 0x72c0e182e49893 0x6960d28a008387 0x280623a84710e49) (w 0x23a2625c1d70aed 0x14b428c4c4d826a 0x1c9438d8310989f 0x16dc2e389b898a3)))) (q (q (q (w 0x3156195891c98a7 0x151a62bc54309e1 0x195a2a3c5ef0bb2 0x1a546144c598be2) (w 0x294e1e18a529853 0x13c2356c6df0d59 0x2bba62dc4f31756 0x45c16c4aef8be2)) (q (w 0xfc262fc2af18bb 0x6f4273498b9316 0xa0416a4c61836e 0x9e413f86de98c7) (w 0x319e141887098cb 0x1b62634c1b705b5 0x10fc3144c6b8d82 0x171c1244c6d8c16))) (q (q (w 0x12c5ad4c6f8b6e 0x31c6096823c96b7 0x3052639c6090c55 0x10f44bc4c7585de) (w 0x31e609a823c98ef 0xf6a63dc4770961 0x2d44e04c7d8776 0x1754112823c98ff)) (q (w 0x13a409f84e4844b 0x175622188f4827f 0x1932640c2270479 0x12fa641c4790ae2) (w 0x321622f848f081e 0x602643c43f1439 0x382644c13103f6 0x13a2645c0cd015a)))))))) (q (q (q (q (q (q (q (w 0x268a09bc13705de 0x323e0af8c8d861a 0xf52648c47d068d 0x5427443d58bc2) (w 0x325646a83de9927 0x257264bc1db0dbd 0x7640bf495d882a 0x182c21386289933)) (q (w 0x206406b882e9937 0x3340678694993b 0x183413e862a993f 0x328e17588969943) (w 0x1b7213ac11704e9 0x3072652c2b30562 0xdec1a34c1d8776 0x19f42328b36994f))) (q (q (w 0xc0e06183029953 0xe6a655c5a90a19 0x11c41a3439b888a 0x7640ef850c995b) (w 0x32c61cb8336995f 0x3825a6c1191699 0x5fa659c053019e 0xc4465ac0330076)) (q (w 0x20641bc83fe996f 0x32ee33289c49973 0x76413281b70db9 0xb6c0bf818103ca) (w 0x35c06c80cf05b2 0x3746348142997b 0xffa634c17f02f6 0x32fe64f8695061a)))) (q (q (q (w 0xd1c17984271439 0xbc4a64cc18e2e 0x57e0af830d02fe 0x1b6c135826705a9) (w 0xf6c5d384e49987 0xde4217872505da 0xeec65e881907fe 0x330c2da80ad0166)) (q (w 0xeec65f81e50d16 0x132c0af80ad0166 0x9b6136843082bf 0x2a6e1768a9b07b5) (w 0x2e9e4d1837b0af1 0x29345fd8171133e 0x296652c87690eea 0x1b741a3847b13ed))) (q (q (w 0x2fec0b8899f0ae2 0x7943b48a59149a 0x323c0fa81fb197e 0x2a6c05680b3149b) (w 0x267a52cc3bb0996 0x1c9460a817106fe 0x29d41ec843f09d2 0x7d40fd83bb0dba)) (q (w 0x2cc34581e50996 0x2a6c52c8cc5815a 0x29661dd84cb191e 0x2a9e33c8465154d) (w 0x1c9416b80d71971 0x9ec2da843f04d6 0x1a2c36e860d14ea 0x2b405983bb03ca))))) (q (q (q (q (w 0x331e21585b49973 0x7943a38cc30896 0x1d0c2254cc9997e 0xffc21683790e87) (w 0x8dc66480cd1032 0xf7c17783dd06b2 0x332664784cb0776 0xd1c60a830914ed)) (q (w 0x2fea53bc3bb197e 0x5740b988710aae 0x5ec098897882e7 0x16d41158173133e) (w 0xde460b84cb0c12 0x334645881907fe 0x132c1dd843f14ee 0xf741ac8cc9191e))) (q (q (w 0x5ce1dd83df05de 0xfec664c37b157d 0x124c1a74ccb88fa 0x333e5b48889199b) (w 0x2fea668c11300b5 0x5dc21683790e6e 0x334645881907fe 0xbbc1ee8359149a)) (q (w 0x16d2669c3bb07be 0x2fec3bb86230456 0x20641ff817706f2 0x10fc53b80cd1916) (w 0xd642658c8f19a6 0xeec1ef82ef07ba 0x5cc3e0422b83ea 0xe4403c832282e7)))) (q (q (q (w 0x1f0203cc3390126 0x112a0b9c1730456 0xfec64f842d0e8e 0xf741ef835907fe) (w 0xec421143918776 0xe423bbc33b0672 0xf4c2fb8777060e 0xeec1ef82eb07ea)) (q (w 0xd142254cd38a6e 0x1d1c1c88cb719ab 0x13c0708c9f0e3e 0xf741ef835919a6) (w 0xb52669c4fd0776 0x58c2da81d90c4a 0x1a240f286cb1986 0x5fc0c080cf09ba))) (q (q (w 0xbbc1dd8c8b01c2 0x1b740ec817a99af 0x189414185b509ba 0xb6416d8cc304ca) (w 0xffc06680db03ca 0x13c0298777060e 0x17dc29b8cd319ae 0xbac1ee83f507a6)) (q (w 0x13f41dd83df05de 0xd141884625846e 0x1c7c3a38cd38896 0x13c07080cf193e) (w 0x335e1fa83070eee 0xbac1e985f70722 0xf7c17783dd06b2 0x336629b84fd0776)))))) (q (q (q (q (q (w 0x18340be84e30c55 0x79436586dd02c6 0x39406782d10d12 0x7ec1778c8b01c2) (w 0x9ac2da4cdb83ea 0x9ec31582d709b2 0x36c0f286dd0c1a 0x1ddc18383ff019a)) (q (w 0x336466d804f00a6 0xfd41e985f70a6e 0xeec1ef82ef05d6 0x18940fa81fb09fa) (w 0x494263417382e6 0x16a42658bc8824b 0xa2c0cf8c61056e 0x45c62e82db04ca))) (q (q (w 0x13665df83fa8517 0xa2c1158a01096e 0x1641ee844306b2 0x327c38f868b01ca) (w 0x79437e86890e02 0x45c06f80cf019a 0x5cc1dd83df05de 0x12541db4173846e)) (q (w 0x5ce0b987908457 0x5cc52c823702be 0x1a5465a83fe8517 0xde418843b7993e) (w 0xde465b462587fe 0x32f41dd881907fe 0x2cc1dd83b70e3e 0x2a9c3e24a59815a)))) (q (q (q (w 0x2f260be812d0f7a 0x2a440c8cb581b2 0x336e62584ae99b3 0x336431280a91969) (w 0x1a2438f86cb02c6 0x2b405983bb0d2a 0x336c36c462583ea 0x16a43274cb58ede)) (q (w 0x1dd41a38c4b1536 0x16c454d86ee99b3 0x18442bb826f0eda 0x1ae436f80eb095e) (w 0xec5e440eb99b2 0x1894067805307fe 0x189652c80a90776 0x16a426d827b0c55))) (q (q (w 0x58c65c86d902fa 0x33c34586890d96 0x7ec05680b301b2 0x10fc49344db83ea) (w 0x1ae40758c168d73 0x14c07182cf05a2 0x20641ff83791852 0xeec312851f09b6)) (q (w 0x7d40fd80ad0166 0x3ae0b9828b14b2 0x57c54d8cc51499 0x2cc1dd84cb191e) (w 0x10ec392415f815a 0xfec1aa84b506e6 0x12e2145c3bb096e 0x28045fe84db91c6))))) (q (q (q (q (w 0x327c345828b08ea 0x30a2145c117019e 0xffc071847500a6 0x45c1dd828b1032) (w 0x2cc11b80eb02be 0x18aa075c173015a 0x3ac3c8415f8aae 0x2cc1bc8c2881d7)) (q (w 0xaac6674173815a 0x19f432887d68c4b 0x1edc093862491c7 0x178c155885d11c6) (w 0x1b6c13587c50f7a 0x10ec215843f0b6a 0x3ac11b83dd0872 0xeec2658819019a))) (q (q (w 0x24e42744625884a 0x238e05483d90856 0x9b62d6826d0db5 0x119442e89930fad) (w 0x16545cf485d8bc6 0x199c51a839705ca 0x1ef43e384b3023e 0x217421187b713ce)) (q (w 0x9b42da86070c1e 0x17dc2f182ab11c6 0x134411b83f507a6 0x16561dd83fb060e) (w 0x10fc305826d0b69 0x189406b85950f8a 0x4dc54d81e514ee 0x3ac11b83bb0996)))) (q (q (q (w 0x9b640c80cf019a 0x1f1a2cac6cf0fad 0xaac2f18595107a 0x36c5198c988b2b) (w 0x194c25b8611056a 0x10e422585950c9a 0x9ac36d40db8c42 0xd6407580da8b2b)) (q (w 0x1c0464f874707ba 0xdec1b983450d12 0x33c1ef82ef1852 0xfec1368819019a) (w 0x3cc5aa46258776 0x1254338810b0986 0x21763e387bd024e 0x110c55f87b713ce))) (q (q (w 0x30a41bd86250f8a 0xf741ef843905de 0x32c1dd83fb01d6 0x9b440c80cf019a) (w 0x6040e981628c4b 0xdec06d48e382fa 0x110421d837301b7 0x20641dd83fb17fa)) (q (w 0x2efc25949278e8e 0x17344c987bd124e 0x178c155824f1482 0x2a41fd80eb0bee) (w 0x1c0464f871f01ae 0x1b2c471812d0776 0x36406680b30d12 0x2064067826d0c4a))))))) (q (q (q (q (q (q (w 0x114c231834e924f 0x1dfc53287c69273 0x2afc3db829d1467 0xdcc1bd837d010a) (w 0x1f1428f8c2900d6 0x1a844718131124e 0x36434486850d96 0x9b431280b301ae)) (q (w 0x20641fd80cd019e 0x46a136c0eb0776 0xde425583470d76 0x322c1ff80df00b2) (w 0xf742168a77019a 0x4dc647826d01d6 0xdf61dd84cb1536 0x1f1c3de86131325))) (q (q (w 0x1ae43ea46258f6e 0x28d602c8180924f 0xb9427181f313aa 0xa74095862f0ce2) (w 0x279c3e287c70f7a 0x99c1318625124e 0x11ec1ed85b50db6 0x7942388427085e)) (q (w 0x2a6c1be80ad14ee 0xeec2658c8f026e 0xdf613680eb046e 0xe4439e83790dd9) (w 0xf7c1ac842d0896 0x2ff21c8c3bb07ba 0x11d406f8625993e 0x249e1dd83dd0956)))) (q (q (q (w 0x327c34a805301c1 0xffc0028310949b 0x1bbc64f8a4d0e32 0x32c42e4005868e) (w 0xde423e83ff13ce 0x141dd83dd0872 0xd6417787b7124e 0xeec1ee83df085a)) (q (w 0xffc01d817c800b 0x238a42ec0cf00a6 0x1a241ff86cb01b2 0x2cc1dd885d02e6) (w 0x1bac50b4173815a 0x137431785b504ce 0x109c21783db09c6 0x994373862a8c5f))) (q (q (w 0x1b742bb84af0b2a 0x1bae09886091462 0x196250bc0eb0f6d 0x11dc4f387c70cce) (w 0x171c2e689930f7a 0x11bc2f182ab049e 0x1db4375844a94b3 0x1bbc37983b70e7a)) (q (w 0x11ec23e83470dda 0x5cc05680b30776 0xf6c27189128dd7 0x147c0b983bb0dd6) (w 0xb9404289d48dd7 0x42c338806b01e2 0x1f1c14e86a10256 0x35c06c86850f7a))))) (q (q (q (q (w 0xffc4f380cb019e 0x305c1bc83750702 0x147c059846f0dd6 0x4b452c87c50c5e) (w 0x2b40b981310152 0x1ae1dd8237000a 0x18c4314860d050d 0xd1c27186ff0703)) (q (w 0x1ac221847507b6 0x29643e2851f0c5e 0x5cc0968131142e 0xdf400280a9015a) (w 0x3ac11b83bb04da 0x11945b440058f22 0x2f62035c12b0cfa 0x1cf422540eb8582))) (q (q (w 0x2c02f8ad48263 0x9b6066870c82e7 0x147e1ac837d819e 0x18be32186070c99) (w 0x1f1a350c67917fd 0x194c375c7bf170a 0x5f40c08509059e 0x1c34009801914d2)) (q (w 0x1cac38e8cd293ab 0x238c08b86cb0da2 0x147c009801914d2 0xeec1fd862113aa) (w 0x27561ac80cf019a 0x1d8450bc60d17ad 0x10fc376887115ab 0x5740fd87c5173f)))) (q (q (q (w 0x29a40be818105a2 0xc2438680130032 0x18343154bc986b2 0x1a441a2844b17af) (w 0x1ce438e85590622 0x1b2c36881fb0e56 0x60408b82d103a6 0x64534817d11c6)) (q (w 0x27545e4851f0026 0xf741ef83590f6e 0x33c06683bb07f6 0x67c0b149d59032) (w 0x238c60f814302fe 0x27dc4a58cbc82c7 0x2f2606680cf03ca 0x67c0db82b705a5))) (q (q (w 0x67e60f81430342 0x9ec30684470c59 0x252c37587c51972 0x6040ae850703f6) (w 0x1edc5e4819f02fa 0x1b2c38086c502c6 0x35c06c868903ca 0x1411b89d50166)) (q (w 0xfec40c80cf019a 0x15743df415d8776 0x178c21c862f033f 0x10e442287c7053e) (w 0x640be8509056f 0x33c066870d0026 0xf7c1ac83fb1032 0x36a169c3bb07ba)))))) (q (q (q (q (q (w 0x1c0c1888bbf068a 0x1b44366872b0e3a 0x4c00c88e30d96 0x206406782d30a3e) (w 0xf7c1ac82c907f6 0x1ef206dc3bb07ba 0xb4e17287c70ce2 0x2afc317c9e7053a)) (q (w 0x238a381c7c50886 0x14241bd83470da6 0x7cc3e2843f0e06 0x29a40be81810222) (w 0x36c28f80130032 0x33c1ee83df06b2 0x36e1dd83fb1032 0x264c3de8bfd0969))) (q (q (w 0x178c096824f0b9a 0x32a43de4703853e 0x1c341a984b3033e 0x5f428482b707b6) (w 0x1b140b183090e06 0x8dc34486cb03ca 0x28ca15bc3bb07f6 0x1c0e11b8c1f0112)) (q (w 0x6040f9811f05a5 0x244c4f3829d0e06 0xd4c1ad835d0966 0x1f1460d844707b6) (w 0x1b140b18309056e 0x327c34481e50d96 0x2a405980d701b2 0x334067815d01b6)))) (q (q (q (w 0x8dc1dd881907f6 0x11f437640db800a 0x112c39e86eb02bb 0x16d215bc4ab0c42) (w 0x99c25782d38a0a 0x1bb45cf813086bb 0x1a3c04e826e8263 0x18ac2ac87610312)) (q (w 0x142c3e285b10b52 0x7ec167813106fe 0xfe415b87b705a2 0x6040be81d30956) (w 0x9b453480130032 0xf7c2168cb306b2 0x36c1dd83dd000a 0x62637587c4813b))) (q (q (w 0x7ec2ac869117ae 0x1bbc23e87b705a2 0x27447186cb0e72 0x6040be81d314d2) (w 0xd6413680130032 0x36c2168cb307ba 0x2761dd83df000a 0x112c3e3815d0e79)) (q (w 0x57621c8621108a 0x99413382d31361 0x7f430488710262 0x1d34471811b0902) (w 0xd1c37886d30d76 0x5f40e984ab0776 0x1f14317847d0302 0x7cc255811102ba))))) (q (q (q (w 0x29a404e82c90302 0x1413680130032 0xd6465980db085a 0x2761dd83dd07be) (w 0x3841bc805711a9 0x10b41ac809d07fe 0x141dd83dd07be 0x9ec50b409d81b6)) (q (w 0x1edc65e894b03f6 0x1d9c3458a010896 0x2b40f286850e7a 0x46e21380cf0166) (w 0xac4308835d05ad 0x32f460f894b02fa 0x1104098c4810f6e 0x36c213811b0682))) (q (q (w 0x58c1dd874b01ae 0x1a2436581e50d8a 0x27405980d9015a 0x46e11b8005019e) (w 0x58c3a580d70261 0x1a2436581e50d8a 0x12e411b80cf01b2 0xdf41a0834306a6)) (w 0x141dd811b07b6 0x35c05680b301b6 0x11b813a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,54710091988563472859979861),(3,1026920227353051177),(13,73752592523266994566766726),(16,1044953874766020741),(19,125359158239381),(26,14508290530588405591506951),(27,564564738657337358001124933777),(36,68009752131199995640807559),(38,68725181653069),(53,139103322226881),(60,4706088545150464891001834642219144),(64,468430992672219143),(65,140203236270257),(69,6494033124651959386247),(70,77380661402830224840327313),(72,7674638263316085088398),(74,923334691372802184),(77,633901773785923822537653264552),(78,448185073570311961972239048724),(82,9187550532977523703905),(83,14429888659),(92,12953460752),(99,1139547611433050296),(109,448185073570311965820664324137),(117,1148557008704356545),(122,1126021967399051411),(123,9224227824150620029075),(125,9076770979996205465732),(131,9445881522749001441487),(135,563000534983155732),(141,3894670828974691033359844485963799),(145,7121298999747664085137),(146,9445746396616225063057),(155,3837377684775725506565),(159,722988418740655753939327975428),(167,101167217877125),(175,563017030409093165),(185,936845489315389572),(186,140204712845502),(196,99514259046500),(198,1153060608130326709),(200,4464575992129231691817),(207,16980484196),(210,567488191557648428),(223,1071984268623061157),(225,9445800424966601416864),(231,9334899274795613192337),(242,222652312633348),(246,74357498236005667501834374),(251,68725651152941),(258,3099287204209620992004),(274,619044377583625474082601345060),(277,1148541614802862225),(278,1842004136921817106),(282,53332622835777),(291,846777897163456660),(296,846777897163497605),(308,1148553159809441980),(310,30226355566146061204504580),(314,563003284097843253),(325,2109620691987370612871330703491076),(326,1148557008100319413),(327,106115557138606),(328,12953559214),(332,16980091054),(340,1153060607593193645),(349,140200686117036),(351,69825297276990),(380,8560262142083711697029),(385,1031445275444158597),(397,9408974512256620175567),(400,74357129229057803783684231),(419,224306412503116),(426,53332622811168),(434,9445872495206566863053),(446,3689740669695564111876),(448,95509751922013473775976492),(449,69824827482127),(450,38387453479846891496267846),(451,77380034150470326601253037),(452,9445746396616225054880),(456,37480242610805455710224388),(461,563003284902903825),(467,8302034753247350726816),(471,9445854497302006735029),(475,1012666387416853835611963015172),(482,544758000333941088814342766726),(490,1139531666433941652),(499,9408911461862038323398),(501,990910679573102740),(505,9445881522748330311893),(514,999917878962077846),(517,140202229817479),(534,52232909922324),(538,628941247698974383220416757902),(550,12839492372788973043793),(577,9664471073),(598,140200686092464),(599,69826370846779),(614,222108194734179),(620,98531217857769513719308294),(621,31435797989182994966487072),(634,1062977070777794724),(636,77380587570812985120686244),(637,1153061708313116883),(648,563017030140862524),(649,9371909852130196578344),(650,572010485097619526),(653,1071984270166769830),(655,3689767697340642287620),(675,136904567349432),(714,1819488887564034066),(717,4021840617514677665836),(746,563003285440184373),(764,1153061709319676109),(767,1153061709118619823),(769,1153058409375531192),(770,4649007398023202455628),(783,1148553160883421371),(786,29319882611912369523318788),(791,7121258460752202678368),(800,1153060608667254972),(802,46733271195701),(813,1153061708313116862),(814,125355601207437),(821,1148554809748136129),(834,213856219611140),(835,959367887847833774),(836,216055242866692),(837,218254266122244),(838,292766963879641105),(839,213858904293420),(840,216057927548972),(841,3318039),(842,224851335888900),(843,81919790981188),(844,1475820599486753849348),(846,3318025),(847,3350793),(848,139103590686901),(849,4021840617514879008812),(850,3350799),(851,999917878962077828),(852,563007134804353069),(853,743153319124181060),(854,4095636594410358423596),(855,1004420927289540672),(856,139104663568468),(857,9445854497302812360917),(858,3219739),(860,68725584339004),(863,3219749),(864,3252517),(865,3285285),(867,3350821),(868,3186983),(870,3252519),(871,1148557007965880501),(873,3350823),(874,1787960941393371154),(875,1801471740275482642),(876,217707194990636),(877,1819486138784964626),(878,222105241501740),(879,224854020571180),(880,572025876515348512),(882,468429889805295621),(883,37782953708079925550268453),(884,1148555359436914878),(885,139100368650340),(886,213861052039244),(887,216060075294796),(888,220458121805900),(889,222657145061452),(891,20771662115917615945649282286008549382),(892,73752444949314404689027219),(895,3350845),(900,3350847),(901,3984965149811403989012),(902,3689691126247949647876),(903,3219781),(904,3252549),(905,125352446599209),(906,3318085),(909,3252551),(910,3318087),(912,27204004159657838140555282),(913,218259904036963),(914,217709342736460),(915,1139538262027108497),(916,572024229395554366),(921,3285329),(922,3318097),(923,4575283472122610548785),(925,3252585),(927,3318109),(929,4575224926977527496780),(930,3318111),(932,3984965149812410720297),(935,3837377668281373466665),(936,1148541615004664012),(938,18135842856281024290144260),(939,18135842856281025699545094),(942,77380587633871627382128813),(945,8449437547607555735699),(949,1013428676703101064),(952,32946549349750620708782124),(955,74961961069244091842723976),(956,9445881513402145570985),(957,9445746397716005191887),(979,201764276387884),(980,563017029805252677),(1032,463924093772251215),(1033,1139548160517644476),(1034,46732801212438),(1035,69827377741886),(1036,51682885672982),(1037,68726255427661),(1038,8523332619641111781512),(1039,140202833780929),(1040,1148536666665402575),(1041,563003286044123168),(1042,123710025089228),(1043,15101321420),(1044,51682885394454),(1045,117107988676740),(1046,130300517253180),(1047,50583374045204),(1048,846776246486589580),(1049,9002984002601855647877),(1050,972894631594729605),(1051,1157564209166024768),(1052,12953575596),(1053,495453140528439366),(1054,9408979022452780179644),(1055,1157494381789249600),(1056,1153045214564942040),(1057,9445881522748867182780),(1058,1148557007965921461),(1059,9445854497302006997205),(1060,140200551858348),(1061,1153058408301527209),(1062,1049444273005002792),(1063,9335151507164964364501),(1064,127008023158934),(1065,572017632124526614),(1066,118210855846020),(1067,1139529467276443853),(1068,9445881522748867313852),(1069,122060287959175),(1070,3837314625581896466439),(1071,8412724170455587283040),(1072,140754200207544),(1073,9113790554088039424148),(1074,106115355779241),(1075,990910679573176468),(1076,9445602263833815359648),(1077,1153045214430691488),(1078,1153060608197492924),(1079,1040433780048076967),(1080,3320765255823988736044),(1081,140203773083820),(1082,1098981675520925843),(1083,9003002017000365129797),(1084,140754468692149),(1085,77380587606836832189685934),(1086,105007722922016),(1087,1139529467276443796),(1088,14832804046),(1089,1121523315976626344),(1090,105015844151461),(1091,1153060607593390268),(1092,140754468577468),(1093,1108004270019068039),(1094,118761551667347),(1095,69219120699700039325655188),(1096,9445854497302006636713),(1097,8560158546095726952584),(1098,1153060607592603709),(1099,47834460618772),(1100,69825498669118),(1101,1139534415481462938),(1102,77380587521269540660576461),(1103,46733808001044),(1104,1153060609606820021),(1105,1144045712428294318),(1106,9445804950007913750725),(1107,9445872504002324045993),(1108,869295894495019144),(1109,454896551270359060),(1110,16711884896),(1111,118761551667348),(1112,1121531562716471480),(1113,69827377725500),(1114,572025878327337013),(1115,1044961022799683748),(1116,74357940935341590908985522),(1117,103913848479780),(1118,1044953875101622408),(1119,68725651243059),(1120,45633759518740),(1121,572010484829143110),(1122,1139547610493419735),(1123,4095636601008770613294),(1124,1148554810553598168),(1125,9408979023553500029150),(1126,255042852133805447216663412740),(1127,2140029502323630850052),(1128,139100905971886),(1129,1067421839351357493),(1130,3689754181594427990020),(1131,554002134774620196),(1132,572010484829167686),(1133,16980336855),(1134,76473561146694288360972484),(1135,3837386693623106936873),(1136,130300517498972),(1137,88859885123832280323784710),(1138,3837377660034230853670),(1139,896286151345365074),(1140,414377898519330836),(1141,563000536660975669),(1142,9445881521099734106327),(1143,572010485164728352),(1144,53332622934081),(1145,963839046244278325),(1146,50583239802933),(1147,563003286044188737),(1148,140204444541154),(1149,101716705206406),(1150,1153052362061512877),(1151,1153058409375523029),(1152,77380550686333686760734924),(1153,140204578291884),(1154,16712114228),(1155,29139205685253),(1156,990895284665188492),(1157,114905475416096),(1158,1108005919353659542),(1159,1153027619828400288),(1160,140750441873584),(1161,69827377856604),(1162,53330676187144),(1163,67626139820052),(1164,77380550686333686760472748),(1165,1153027620231151800),(1166,9187541525778134745284),(1167,22542136033297),(1168,67623992074260),(1169,563009333223923732),(1170,68726725247027),(1171,3579096240098713436164),(1172,12685058222),(1173,563000536661000252),(1174,1126021967399051474),(1175,140202498285778),(1176,9335151507164830122148),(1177,382843355278901268),(1178,9002839869819446468756),(1179,46732801359908),(1180,15101305038),(1181,9335097462319832473764),(1182,1139547611432681641),(1183,69825297104947),(1184,436895898602676292),(1185,50583374045237),(1186,17249017982),(1187,108308070047826),(1188,1148553160883396798),(1189,1819489987478298665),(1190,47834460635158),(1191,9445881522749001547966),(1192,38387896237737305700835372),(1193,990895282853150867),(1194,46733271146532),(1195,454910295635566633),(1196,90713736257556),(1197,9445854497302812360929),(1198,1013430876867526816),(1199,990910679572062229),(1200,486445941139071012),(1201,76473708635058141132030116),(1202,1153052362061488304),(1203,1153060609606459485),(1204,140204712829121),(1205,604186074244114431924260602004),(1206,9445881489759491498144),(1207,7674638264415596716168),(1208,9445602261634590810272),(1209,571992890025566240),(1210,73752887558569537844977832),(1211,9445746381770670342318),(1212,38387490413869084560539692),(1213,16711950520),(1214,9445746396616225038496),(1215,9445872500154570481824),(1216,1153027620096901280),(1217,9445746394416664912032),(1218,1121523316177961144),(1219,1153027620096901265),(1220,1126004373065261234),(1221,4949452701291341344343972727504932),(1222,9076843046387409870919),(1223,990895284665188500),(1224,1153060609606852796),(1226,9076843046387410083975),(1227,1022420481855627428),(1228,1153061709118496990),(1229,604184865318294815096062640276),(1230,936845490254913671),(1231,495453140528439334),(1232,8117414159882596286597),(1233,544992186539229222),(1234,468430992873914404),(1235,1040455223477338247),(1236,140204712886453),(1237,9445746381770670342316),(1238,9335065929974743187604),(1239,139101174472878),(1240,69827377872958),(1241,9445881518899099844780),(1242,1153061707843354796),(1243,9445881518899099713708),(1244,9002857885867424759941),(1245,68916889132195395157622932),(1246,4612172464368527310884),(1247,3136320334185749331972),(1248,382843355748802580),(1249,31131979875570177766735876),(1250,9445881522749001416894),(1251,106115355779217),(1252,140204712566957),(1253,99515802632324),(1254,140199880671404),(1255,140202699604172),(1256,139104127295679),(1257,77380587498732848476881044),(1259,387322213545590788),(1260,1153058410315284696),(1261,12953329680),(1262,4501496501875354673202),(1263,572010485097603104),(1264,572024229395554336),(1265,1108012515215138985),(1266,1153060605445120093),(1267,12953575550),(1268,121502545199136),(1269,9445872510600199241915),(1270,174276485693484),(1271,4575067281746565644332),(1272,119861197504711),(1273,140204712845505),(1274,114361021644945),(1275,69825297129531),(1276,122602056712224),(1277,76473708540476500770848916),(1278,14967038078),(1279,141295700901952),(1280,1783478785128718412),(1281,9003002018649834406069),(1282,122609976590540),(1283,14967038156),(1284,936845490254913669),(1285,563003285440167968),(1286,9408979023552426025150),(1287,121501739794452),(1288,1144020420103487504),(1289,1148524020469465248),(1290,9408947493957323702462),(1292,2361457992901419450412),(1293,4575211414528975290444),(1294,50583642480708),(1295,1819515279198765102),(1296,563017029805285453),(1297,12953534641),(1298,8043753311868067922052),(1299,68725651243067),(1300,9408965508355497582782),(1301,1153027620231151761),(1302,140203236368577),(1303,127008492937429),(1304,69827176046639),(1306,468400752277356561),(1307,9999482888),(1308,405368501919383568),(1309,9445602263833278513312),(1310,2324523968508660645906),(1311,131400163344478),(1312,74960485212607560323203220),(1313,5192923330552646993319381700231356),(1314,2361444477154332344336),(1315,3984965149810598518789),(1316,200664764760108),(1317,131407143452876),(1318,15089828488003325149188),(1319,3099395315889243996164),(1320,3099395315889445421062),(1321,26297236003449925537939460),(1322,1148557009711120606),(1323,8560329700476840444040),(1324,76471679349079449627517015),(1325,1040450275608494216),(1326,1786065),(1327,77380587570790436877090848),(1328,1153060607459180732),(1329,549493036112388155),(1330,140200686092433),(1331,1153060608197230779),(1332,46731995906053),(1333,563007134804615245),(1334,1824002384541089808),(1335,9335174023513095176360),(1336,486445941273698340),(1337,30528771529027799841030148),(1338,68725651284027),(1339,17282053276056534210795337963624513540),(1340,3837386691975785865248),(1341,184724061036560),(1342,37783433341444639225978962),(1343,1135029716073300092),(1344,9445881511203122577584),(1345,486445941273698372),(1346,53332488609824),(1347,17249050688),(1348,17247993920),(1349,468429892825489444),(1350,9445872513896452366510),(1351,307037240588845604124800106500),(1352,1148554809681100897),(1353,37480722140567033904218156),(1354,633902378211985201893505482950),(1355,1044943978355630216),(1356,9445881518899099721900),(1357,3837377684775725842509),(1358,1153061707843354814),(1359,1824027674583752780),(1360,1108016365720871127),(1361,140203236540631),(1362,468430992873545735),(1363,1139534412930908308),(1364,14942434723934132338750),(1365,1783495277937418316),(1366,1121517267924459668),(1367,563003286044188704),(1368,139104932700341),(1369,436895898266763281),(1370,138544975421525),(1371,118211795656837),(1372,68726725247067),(1373,1108004270019068111),(1374,1044953874094497927),(1375,69827377872990),(1376,562985690770808864),(1377,118207634522244),(1378,4021863141561068068946),(1379,31435871794158843363450912),(1380,70126110225840185393381574),(1381,1468220762757849127),(1382,4021840609817492029444),(1383,269901155104287026273338302525),(1384,4021863141561068118101),(1385,468430992672694351),(1386,117270416639039205540323372),(1387,9408902454662783434928),(1388,35738154803217),(1389,126451958227045),(1390,1148538315999994054),(1391,55531511914501),(1392,563017030878896181),(1393,1153045214162182304),(1394,9335178535360133865692),(1395,122601385640006),(1396,1153060609606852828),(1397,9445777926760882086064),(1398,1153060607593250989),(1399,9408979019154983493822),(1400,77380661164111953577476256),(1401,423386198426525717),(1402,1157564203729944616),(1403,7674638263316085088392),(1404,9003002020299101733012),(1405,9003056068993060610221),(1406,9445854496202495418552),(1407,9003074085041173471396),(1408,125908847091925),(1409,9187586568371679453368),(1410,1153061707239137464),(1411,9408965514402811355326),(1412,1153051262550024368),(1413,12147925126),(1414,563003285842878496),(1415,563000535318634528),(1416,1153045214564909216),(1417,1153045214564901024),(1418,46734747664437),(1419,9445602263833614033056),(1420,140752589611168),(1421,140752589611201),(1422,15101255873),(1423,572025878730129458),(1424,9003002018649834406021),(1425,9187469459386929922181),(1426,9187491980684071469264),(1427,1153061707239112879),(1428,1153045214564942039),(1429,120960776315013),(1430,9076870068535266394319),(1431,1148545463832297679),(1432,1071984270166999255),(1433,1153061707440578750),(1434,1067452079008948356),(1435,1153060608667254977),(1436,8449478083853298245780),(1437,9445872510600803426485),(1438,1031443076219551892),(1439,140754602811582),(1440,626467785988668793330532401328),(1441,1062977070777933988),(1442,140204713099439),(1443,140204444647640),(1444,9445854496202428293336),(1445,1153058410180960472),(1446,436884902143926289),(1447,9445746397716005126337),(1448,9445854497302812336344),(1449,123709689569484),(1450,15101280465),(1451,999917878962151559),(1452,1121530463204942039),(1453,9076770979996205637767),(1454,9445804950007913455761),(1455,139102651064525),(1456,1044953874698895496),(1457,15101255815),(1458,1153061707440644256),(1459,1031430429688012948),(1460,1153045214564941984),(1461,9445795942808658911401),(1462,22542136016913),(1463,9003002018649833898131),(1464,9445804952206936891567),(1465,9003056070092773687460),(1466,8302025743848535875744),(1467,1153061706366836926),(1468,1071984270166909094),(1469,1013431976446263501),(1470,9224385468831423414426),(1471,1121523316177952936),(1472,563003285440045109),(1473,1153060608197492917),(1474,140204712960181),(1475,1153061707910340784),(1476,1153051262549876912),(1477,140204712845487),(1478,1062977070777794597),(1479,563003285440184388),(1480,70126147096801536703266948),(1481,1044961020786090148),(1482,140204712960220),(1483,1648386740299874343),(1484,9335178535360133562461),(1485,810740302977540228),(1486,9003056068993060544676),(1488,140199880695953),(1489,8449455565305607004329),(1490,9445872506202891190441),(1491,906210194384828244073138995238),(1492,1148545463832068262),(1493,887308094182588581),(1494,1035953266741813289),(1495,88859885128367218314510342),(1496,436900846270341129),(1497,139104060408001),(1498,1842018980395655174),(1499,563003285440069692),(1500,77380587633871626241040558),(1501,563017029805056045),(1502,563000534513369133),(1503,1468229559052197894),(1504,9187577547977010069652),(1505,53332622835729),(1506,1067410293070250020),(1507,626473226745202394264494555204),(1509,140203236565207),(1510,9445881522748867059900),(1511,140204712976574),(1512,9408961009155393257656),(1513,572025879535558743),(1514,563003285574426644),(1515,68726724984891),(1517,1031445275242807444),(1518,563003285440184340),(1519,9445872513900345041084),(1520,9261364524271848161428),(1521,572010485164728385),(1522,1153045214430666912),(1523,4685909891720273322016),(1524,114905475432480),(1525,53330676514864),(1526,4612122914324513988628),(1527,1144045712428376238),(1528,9445872504003465158832),(1529,1153060609606852801),(1530,16980222145),(1531,544996034964398118),(1532,544992186538844167),(1533,544994935452770340),(1534,1837521980522930254),(1536,454892702778163205),(1537,468430988847120391),(1538,9445795942808658747537),(1539,68917073743762315646640276),(1540,2990417),(1541,9445746396616224669841),(1542,1153045214564942037),(1543,3099395315890183536646),(1544,51682885648403),(1545,15101239489),(1546,2089320949107548762807283214237700),(1547,4649011904371877331020),(1548,9408839397120100843670),(1550,563017029469773901),(1551,10773348927599706152964),(1552,1153045214564819104),(1553,9445881507354093674656),(1554,3984965149813551570985),(1555,69826371084375),(1556,3763487110841554223108),(1557,38386900045993434027507756),(1558,1022438075987951764),(1559,16712130662),(1560,126459139006569),(1561,37480131907821365780660300),(1562,222853690697250030531020988462),(1563,901257829137551587253078556713),(1564,30224768984008543076139012),(1565,9445854496202495033470),(1566,2140029502325107515398),(1567,572017631654699070),(1568,436899197473169440),(1569,1153060608801571021),(1570,454892702778335252),(1571,8560118009301034123397),(1572,3542193746401240399948),(1573,1648378493358686257),(1574,3726656680787848798228),(1575,9076870067985376362662),(1576,3763541157889266212870),(1577,1112492474403037317),(1578,75264340179174479833538769),(1579,1099008066820260036),(1580,9445881521099197178046),(1581,604186074354943536044875022504),(1582,53330676531248),(1583,105009870544944),(1584,468429893160902701),(1585,562985691710398512),(1586,1842007985816510510),(1587,309512213530320782689804173358),(1588,48518931464355863955035419908725972996),(1589,161082346160172),(1590,68726725238869),(1591,1112492474403037348),(1592,90713736257586),(1593,69827377856572),(1594,17115859201860692109058475289821618182),(1595,2576175538225075449395465706487852),(1596,454896551270432809),(1597,572010485164728400),(1598,50583374045252),(1599,46733808074805),(1600,32989308690468),(1601,572024229798355023),(1602,1013428127954239648),(1603,68725584339012),(1604,3837377666631099293704),(1606,4464575992130506637319),(1607,4464575992130506661895),(1608,15053115173532513001548),(1609,3837377684774584492037),(1610,247615211824333214722377809924),(1611,1842033274382549031),(1613,68726725271643),(1614,423388948346871841),(1615,224855966539780),(1616,68726724976693),(1617,108307734503444),(1618,1819524072808636460),(1619,1837529676902924359),(1621,554003234286264358),(1622,15052980065543490486348),(1623,468430992672546863),(1624,972886384317628497),(1625,47831507435527),(1626,980486898272281048092235907116),(1627,98531291680769657035685929),(1629,9408979023552627589310),(1631,15089900570890291265540),(1632,123314123377395616809844740),(1633,14905261974123822055442),(1635,441403896880578610),(1636,572025878461669447),(1637,572025877991931983),(1638,123710025187532),(1640,79791502351457235413024772),(1642,12839492374438441771084),(1643,22655862553664040534565440144722331539020498239492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc03480890171 0xa7408f862f0206 0x109c1a3837508fa 0x9b41ed41318872) (w 0x33c1dd8a010262 0x20e40f982e48263 0x54408f867d0302 0x29643df87bd025a)) (q (w 0xf6a0aec29d0f8a 0x574223891306b6 0xd0c1a083bb0902 0xf6c1a984b882bb) (w 0x4c41a0815d17fa 0x1a54345874b0236 0x36c00283bb0d12 0x33c05680b30152))) (q (q (w 0x46e04e80d901ae 0xedc34a8c1f10b9 0x142432741318d8e 0x252c167817d0c22) (w 0xb520aec6c5183e 0x50c2da81b70c96 0x5fc0c08cc30a0e 0x79461486c502ba)) (q (w 0x1b0465a415d86f2 0x6c40fa8c1f059e 0x574186885d196e 0x1c7c1ff837901c6) (w 0x140c531415d8262 0x329430884af05ae 0x16d20b1c1fb1296 0x31a4661864b0a0e)))) (q (q (q (w 0x30a4362816305b2 0x57402980dd03ca 0x1d4c24087b702bb 0x1405980ad0262) (w 0x46c1ff8379046e 0x27406d84270776 0x36c1ff837917fa 0x2cc056811b0262)) (q (w 0xeec11b8005013a 0xecc024817282c7 0x1d400581ad069e 0x544117823101e6) (w 0x92c07f810302a6 0x179c155812113f6 0x1263e787cd0faa 0x1d624083431981))) (q (q (w 0x244c3ea84650091 0x11ec1a3835106b6 0x98403a87cd0bee 0xffc1bc80a90bee) (w 0x46c098875301b6 0x1404e80b3015a 0xeec0b183db046e 0xffc1bc815c8093)) (q (w 0x1d41dd80b3015a 0x4c43a983ff06f2 0x1241dd80b3015a 0x1404e811b01b6) (w 0x6cc0c04049846e 0x1d63068287036e 0xc3442e8c1f196d 0x1bd437d86850d86))))) (q (q (q (q (w 0xbca0aec1310e3e 0x1edc08b84b906a6 0x2b409887170092 0x8dc002809d0166) (w 0x1261dd816307b6 0x47c0b1cb550985 0x1ef43e2867d10f2 0x4c42378347088e)) (q (w 0x109c21c83bb046e 0x2b41dd83ff06f2 0x11940b141738166 0x1ef433e8879023e) (w 0x1204489846f0f8a 0xde4179834306b6 0x4c43a9871707fe 0x5cc1dd83db046e))) (q (q (w 0x1d20b9c0b3015a 0x12e4314863101ba 0x5741a9835b0312 0x4c438b83ff05e6) (w 0x299203ac2c9046e 0x1d41ed40dd853a 0x1240b9847717fa 0x46c1ff83790262)) (q (w 0x36c04e80b3015a 0x1600282370776 0x1e42024c3590e19 0x4c3864005800a) (w 0xde400988d480eb 0x39204ec3ff01c2 0x249c25580db8026 0x46e1dd83df07ba)))) (q (q (q (w 0xd6440c842d0139 0x5761dd83dd07be 0x90c1138c610511 0x23920b9c7a5026a) (w 0x9fc61b417f8a12 0x5cc3d181350486 0x10ac61484cb0b6a 0x79437e844b068a)) (q (w 0x626313824282e7 0x2da20fecc25026a 0x2afc3da866d092a 0x1eac1a3812106f6) (w 0x33c0b9843f03fa 0xf741ef83590872 0xfec52687690e8e 0x147c40c80cd0776))) (q (q (w 0xeec1ee83df1032 0x9be4f6828882e7 0x24dc12182270366 0x1e8a15bc7a5050f) (w 0x74c15b82d10486 0x1eac115877c856f 0xb4440b82430f6a 0xadc3db8113059e)) (q (w 0x29a40be81810222 0x10e40b980130032 0x5ce1dd83dd07be 0x5cc115c0b50f45) (w 0x6f42ad4173800a 0x1e8c61281350486 0xd6440c8c9f0ed2 0x147c1dd83dd07be)))))) (q (q (q (q (q (w 0xeec1ee83df1032 0x7f60fe87a2856f 0xf7c1ac82b70e1a 0x206406780cd07ba) (w 0x1e8a15bc22b0776 0x21c2143c2c9050e 0xb7a167cabf06f6 0xa1416789e704be)) (q (w 0x24dc121822704ee 0x74c143843f0f46 0x640be818103e6 0xf741ef811106b2) (w 0xadc059805714d2 0x141dd83fb02e6 0x9b404e41738bee 0x7f41ee426d9966))) (q (q (w 0x140b983910776 0xd64216826c83fb 0x7f41dd83dd07be 0x79436d41fd82e6) (w 0x9a415089b284db 0x182460e834684d3 0x1e8a143c47b08fa 0x7f405a82b7800a)) (q (w 0x1b2c28588e283fb 0x74c438869106fe 0x89c0d9817d0302 0xadc49b82430b62) (w 0xd6400c83f90302 0xf741ef842d01c2 0x7f400080b300ae 0x25020b9c3bb02e6)))) (q (q (q (w 0x2ec447141fd85da 0x2ff43658c1506e6 0xbbc09a8c9f0d12 0xfec40c80cf019a) (w 0xf74220843b07be 0x9ba15bc3bb016a 0x60411381b303a6 0x6449b824302fa)) (q (w 0x1d4072811706fa 0xf7c2208443056e 0x33c3d180b507ba 0xade1dd8819019a) (w 0x279c50683810f65 0x45c1ed87a509c6 0x6c407185f10956 0xedc029885d0f5e))) (q (q (w 0x1a2c37a8c9f197e 0xeec50086ed068e 0x1ed4238847508de 0x46c05680b308ee) (w 0x7f61dd81fd056e 0xb8a167c1170971 0x47c152866704be 0x29943be42d38582)) (q (w 0x18c425c8277022a 0xb3c3d282d30f66 0x2ff41ed835306b6 0x2b40fe8131068e) (w 0xeec3da811b0166 0xadc238847708ea 0x4c60b980050bee 0x4c40fec0b50235))))) (q (q (q (q (w 0x160028173056e 0x4c613f813b0485 0x1944329842b194d 0x4c464f81e5194a) (w 0x3341ac80b505de 0xcc6684173819e 0x327c1ff80e101be 0x143c842b78d3e)) (q (w 0x132c58f839085a7 0xcc34a83110452 0x327c38d83ff01c2 0xd6423e83470e4a) (w 0xf7c177842d07ba 0xad21a8c3bb016a 0xa0c0af435d8e12 0x1624162894e82bf))) (q (q (w 0x19b45b4437d8be2 0xc4428185b48703 0xe461a2842b184e 0xede2ae85430b4d) (w 0x1aaa0a1c14302f5 0x5ee32089d30aa6 0x120600780150301 0x184c3de86651141)) (q (w 0x141629b8ba88967 0xdec283c60f068d 0x1d0a28fc6530ca2 0x1944329860f06f6) (w 0x16541bd86f28c5f 0x192e2d6893f0c9a 0x1a7e30882650ca1 0x14b42bd84cf07cd)))) (q (q (q (w 0x1aee15287b68d57 0x1b0e223843f0e49 0x13d237ac4650fe5 0x320237dc55d0a86) (w 0xd0466a470384fa 0xf7402483de8683 0x1de0ee80768093 0x1ed43d68b950f65)) (q (w 0x1c265f987ac83bb 0x21b413b895909f1 0x4845b444f98aba 0x1ce634587648e57) (w 0x3162011c0231735 0x11ec648474b8af6 0x18c41ad85588e9b 0x133c2bd8c4e8ea7))) (q (q (w 0x8ec318477d8be2 0x228638a86c48477 0x1724278492785e6 0x253e33c87bc9283) (w 0x5524acc52d09e1 0x133c4ac49938ad6 0x1ed407587ae92b3 0x8b44ee40eb8f4a)) (q (w 0x7644d8422d9226 0x188c4ee49b383b6 0x275614e82e28c47 0x124eec5ad0c55) (w 0x32fc1a3400582de 0xf741ed80ad05da 0x1dfa4f6c3bb15be 0x38c08a87b701ba))))))) (q (q (q (q (q (q (w 0x1a2c64f83ff0066 0x2b41768725068e 0xeec56f83dd07b6 0x3763e3847108ea) (w 0x305c1bc837f1075 0x27ee1dd83db05da 0x484129867112d9 0x279c08f89d492db)) (q (w 0x1ef43db82530ce2 0x1b440d18160942f 0x143418681e504da 0x9b2368c4cb1076) (w 0x15e40d181db191a 0x26465f87750da2 0xeec2da8adf07ba 0x1f1a0edc4cb000a))) (q (q (w 0x37606e82d3142e 0x3741dd822b07b9 0x1b4647a87b481bb 0x1a0c10f89711355) (w 0xba414d82ba9357 0xa3c578429b85ce 0x84614d82070422 0xb9c17482a10575)) (q (w 0x179c4cd428f843e 0x84214dc14d0a8a 0xb4c129866f023e 0xbac054829a8423) (w 0x203c4018b8f17aa 0x94c06e83bb0422 0x2d9c3f9421185a6 0xa6e169896d0152)))) (q (q (q (w 0x25b60548b671005 0x84416980dd0536 0xa4206ec3bb07ba 0x87c32d84ad0b06) (w 0x11bc108c2c10cde 0x3741dd86d105a6 0x15140a48b9c81bb 0x15140a48b928537)) (q (w 0x37606e87b68293 0x199c4f386bb1235 0x94c4f680ea895b 0xf7405a82d3095a) (w 0x3741dd847508e2 0x199c58240eb88de 0x246e03587aa895b 0x246c256c2530959))) (q (q (w 0x20bc05a82d308de 0xb7a075c0dd01d6 0x8bc08f883910ca 0x2a4123824b028a) (w 0x1fea432c11b04a6 0x178c14f886500d6 0x11bc1dd80eb0da2 0x1c22035c2d301ba)) (q (w 0xb4c23780b5095a 0xeec1ee86670c26 0xf7206ec0dd00d6 0x1ac06e86d112da) (w 0x1ae3db83bb05a6 0x234406ec2c5164d 0x12b62db886281d7 0x173411788730cbd))))) (q (q (q (q (w 0x29d458786dc90c7 0x16b463884f490cb 0x2eba439c62d0aa6 0x138c0a040818102) (w 0xb6c0ea82d69237 0xa04318496d90ca 0x27b63d187c51337 0x38c34a803307fd)) (q (w 0xeec08b80ad193e 0x11c423a8347142f 0x28ce1dd83db002e 0xb3a526c5ad0479) (w 0xeec1ed8a3306a6 0x29660358a33905e 0x19b4610857b1201 0x298e3e085390762))) (q (q (w 0x1c5c17984d113f6 0xde41ff8c9f0242 0xf6c00b846f182e 0x29643de82d30776) (w 0x76c53149fb905e 0x1ef4090846f09a2 0x179c4b541db94b2 0x9dc0ed87bf029a)) (q (w 0x10bc64d86b90aa6 0x2a411b89fb068a 0xeec1ed82eb105e 0x13da0edc7c705a6) (w 0x9dc217c24f0ba2 0x1e440a685e70a92 0xbb41ad87bf0c62 0x20bc054800503b6)))) (q (q (q (w 0x76e1dd83db05d6 0x1f124b5c53316e5 0x14cc3e041db83b6 0xde41bf84f50a16) (w 0x4b42718c170f7e 0x1ae42d685a9047a 0x27b414085530c5a 0x296400287910f46)) (q (w 0x1ac0ed83db05d6 0xd6c4f645338776 0x1ac0ed83db0a66 0x9fc36e45338776) (w 0x2d43d949ed84f2 0xeec0ed83dd0a66 0x14ce05a87aa83b7 0x138c3d9ca4d0c59))) (q (q (w 0x20ec5cb89a293f7 0x28cc25981da94b3 0x13d2531c7c700d6 0x10ba532c5450aba) (w 0x11bc395442f8a92 0x2bc629984650cca 0x2bc2582c0b50f59 0x298c1ee86d11466)) (q (w 0x1ae0ed83bb00d6 0x3bc0d680730015 0x1ce08180ff01e2 0x1edc0edc0b3142d) (w 0x110c21c87c5108a 0x1b46035847517fa 0x3ae33180eb0d9d 0xd3a08dc6d10235)))))) (q (q (q (q (q (w 0x1a4042877f00e2 0x1a607f810301e6 0x1ef4038c1210701 0x216035843908de) (w 0x1c621c846f00e1 0x25aa042c11b0109 0xa3a08dc5e7029a 0x2143d1428f8ce2)) (q (w 0xe0602880e2810b 0x1b3e10482150359 0x2163de81fd0109 0x3fc03780f10359) (w 0x212078c2990206 0x502035c06b00e2 0x1a1427181b90d7a 0x90c2d680190c56))) (q (q (w 0x33c0668c7f047e 0x1eda038c005016a 0x1f1a042c791051e 0xd641ef406b80d6) (w 0x53453241fd8e86 0x1b4612987b6851f 0x1f12422cc9d0969 0x1e8c22184391352)) (q (w 0x1b443d14845908a 0x327c06d83de8da3 0x2ff20edc3bb03b6 0x76e0ed84b706e6) (w 0x12da422c06b1089 0x327c60a871f177e 0x33c08880e50026 0xb9250bc3bb07f6)))) (q (q (q (w 0x1f141528667043e 0x13c658466793ce 0x1f42519c0e5096e 0x213429f82ef182a) (w 0x4543c0484d8776 0xcec027806701ca 0xc1c50b8667109a 0x33c1ef83fb05d6)) (q (w 0x110c2208819016a 0x141dd89430876 0xfd421182d300d6 0x211425383d30bee) (w 0x45c0ed88f48ccf 0x2114333881907f6 0x23420edc06b0776 0x310c31e85a703ce))) (q (q (w 0x199e2f185630752 0x212422c49b139d 0x143de87b70256 0x21616986d103b6) (w 0x1ef2259c4b30f89 0x5144db484d8cda 0x9dc24a84ad048e 0x3274432896d03a2)) (q (w 0xe40f280a905a6 0xeec1ed801707f6 0x213440c882f012e 0x1ac0ed87bd010a) (w 0x1caa042c1db0966 0x10e4259c66d092a 0x76c04287bd109b 0x2e1c1a740858f46))))) (q (q (q (q (w 0x114c3bb819310cb 0x19b42598c210a9e 0xf4c1ed82eb0242 0xc1c16985f707ea) (w 0x213424a83bb07f6 0x76c03580850f7a 0x2160f9887c80d7 0x12ce1d8854f0b49)) (q (w 0x122038c28100e1 0x76c3de47778032 0xeec42683dc83b7 0x1ae03581db016a) (w 0x30e20edc4951331 0x1f1a426c01904fe 0xdcc1a3406b80d6 0x12dc4ef8355193e))) (q (q (w 0x25b623b80d70166 0x1ac46184771032 0x21bc28e49cf8776 0x1f042e8822f0a7e) (w 0x30543e285e30496 0x12b43df814505de 0xeec14e8b39048e 0x31d43df4a178f6e)) (q (w 0xcec29f85490f82 0x2ec005806114c7 0x2bc617583bb04a2 0x2bc258fc12d1789) (w 0x108c50b87b7053a 0xf4c2fb83f5094e 0x20644618039060e 0xf7c1ac8bd508ee)))) (q (q (q (w 0xeec4e783dd0876 0x1e8c16986d100d6 0x47c4d587bc939f 0xa1a4d5c9cf05a6) (w 0x26ac3db49cf993e 0x1b4616986d10f46 0x13324d5c1270f79 0x9ac31185b50a06)) (q (w 0x1824326869f17ae 0xf6417782b684d7 0x1ef215bc0050776 0x1a52266c06b08ee) (w 0x272311c0ad0166 0xa1c23d882f056e 0x1ac3048c1d0776 0x235453a822c813b))) (q (q (w 0x27405680b307b2 0xeec143847d08f6 0x1ac30486d1183a 0x1ec4948072845b) (w 0x19c1d982210126 0xcc07181130efe 0xf6c3118439005a 0xa1c169822d07be)) (q (w 0x1b4409083bb07fe 0x10ba03dc4cd00d6 0xbac17687bf029a 0x3cc4a78162845b) (w 0xaac090846501fe 0x1f14035847708de 0xade0d882da82c7 0x1ee266807b02c5)))))))) (q (q (q (q (q (q (q (w 0x13242678baf0f81 0x179c0a6854909ee 0xf7c17582ef0f7e 0xa1c4e786d30c46) (w 0xfe403580050776 0x253c0bd4163819e 0x534553417b8f8a 0x1f140bd82878f7e)) (q (w 0x11941558347045a 0x5ee3e285e30c46 0x58c0bd81fd105d 0x11dc16983bb019e) (w 0x1334035847d08f6 0x2741ef407b80f6 0x1d0c05481630776 0x11ec417835908ee))) (q (q (w 0xeec05483df08fa 0xb4c368807b00d6 0x27614787c480f7 0x267a0b1c1df0aed) (w 0x5ee159864902c2 0x10fc1a380b3193d 0xf7c1ed8609183a 0xdec03588190776)) (q (w 0x1ac1dd83fb157e 0xa1c2658a9a83fb 0xe441a0844b1852 0x188c136871f0e8e) (w 0xeec3de87c50166 0xe44fb82d30152 0xf7c04b83db07f6 0x7f403588190776)))) (q (q (q (w 0xf7c4b686d100f6 0xeec03d83fb1032 0xf6437b41fd80d6 0x27c3254287812e) (w 0x10fc62885030b6a 0xacc1bd8287105e 0x182440b8abf183a 0xeec1fd803913ee)) (q (w 0xa1e03586d11032 0x2efc1b8838300d1 0x5ec21840698622 0x1c3428f8069182a) (w 0x178c1558465045a 0x143de87c50242 0x1a5438f83d90152 0x36406b86890d96))) (q (q (w 0x5c34586b701d2 0x25c1dd83fb0072 0x2f8c03589f71032 0x1ac36882d307b2) (w 0x1a603d81fd050e 0x1c7c3a383910895 0xe44fb869504da 0x1efa0bdc3bb07f6)) (q (w 0xb4c0bd82ef013a 0x1ec14382eb1032 0x1b44034882f06b2 0x206406681fd00d6) (w 0xa2c024409d80f6 0x4c48a417b8776 0x1a404e80cd02f6 0xeec1fd803903fa))))) (q (q (q (q (w 0x1e8c368807b1032 0x1a41dd8b1480d3 0x27665289b080f7 0x5ee3278c4b05a9) (w 0x7f633c83a50985 0x2442116ca3105a9 0x1edc3418287843e 0x6e400c891a8517)) (q (w 0xa3e140862b0486 0x1c43db868316d1 0xd643a1812102ba 0x8ac47a83510872) (w 0x1a411b83bb0f7a 0x11f423d847708de 0x1b0a038c07b00d6 0xf6c05780b70d16))) (q (q (w 0xa3c15a434187be 0x1bcc360870104d6 0xf6421f86c30dde 0xd040ef8609183a) (w 0xfec01c8abf06f6 0x2dc467426b8776 0xf745dd869f015e 0xe40ef826b1166)) (q (w 0x205c40c83fb157e 0x1ac00283bb0c12 0x90a002c07100d2 0x1240728019059a) (w 0xeec0b980cd00ea 0x18bc01c835907b2 0x1a403584a706b2 0x1c440c83bb07f6)))) (q (q (q (w 0x2da45f8882680d7 0x49c33e821f0a9e 0x1ec21c806b0f6e 0x298a002c0050f8a) (w 0x28cc08a877f00ce 0x143de84230876 0x206406783fb060e 0x1ec17583d906b2)) (q (w 0x17dc1dd83f507a6 0xb4c034894300e2 0x8fc0db8140800b 0x1ae51182e480d3) (w 0xfea038c4211095 0x1ee1dd881912da 0x77c0b9c1bd1431 0xa3e22188ee84d7))) (q (q (w 0x14f457e42d3822e 0xd462bf85188683 0xe0e10481650335 0x168a1c8c49303f9) (w 0x234431c82090b0a 0x17602e808a8767 0x13ca045c67915d1 0x6b21ffc55d0a8a)) (q (w 0x24ec0d6442f8ad6 0x147e00287c2899b 0x23445d189970999 0x5340cc819d03c2) (w 0x133631183468333 0x24f229ec97b0a3d 0x12b449e456b8bda 0x1984448462f8556)))))) (q (q (q (q (q (w 0xa7425646498bd6 0x1a041d78bdd0152 0x1f143de82d30f6e 0xbbc1ef42d38776) (w 0x147c2a882d28c97 0x84c02e42d38a7a 0x17744a28c3a80bb 0x84e28f82d30aa2)) (q (w 0x3052169c0a90c5d 0x11dc220862f8c96 0x12d408b83bb1882 0x2c016856b0f82) (w 0x1efc155825110ea 0x1ef408b84770bba 0x154432487c705a6 0x132c58f863c84a3))) (q (q (w 0xa7c3fa85c118de 0x20dc3e683410bfa 0x23ba1a0c5dd0fe6 0x18fc58b84390222) (w 0xa7c33b85fd0b82 0x15ae2a885dd0f6e 0x87c0a2883905c1 0x20fc14f85fd18de)) (q (w 0x9441a0856b0fae 0x14f410986210c92 0x147c2a885dd000a 0x2c05d876284a3) (w 0x84c0cc806100ca 0x66628f855104a2 0x1e8a109c2c1160d 0x95c3e141998332)))) (q (q (q (w 0x26da0ccc0050332 0x6643d142519532 0xd0623e83fa8333 0x13d21d9c3a50765) (w 0x1d4229ec55f05ee 0xb0c367456b890e 0xb844e8863c8c93 0x1ade26788f88c97)) (q (w 0x1b460d6886f06a1 0xd3a37bcc550b4d 0x8b23a1c45108c2 0x15bc28d422d8566) (w 0x1d8e00c89c08ea3 0x13da41fc67f0a3d 0xe7243ac5b70b86 0x20fc3de48918232))) (q (q (w 0x20fc5c08198907f 0xc4287483f8f8a 0x1fdc34187d2919f 0x1a043e648f5800a) (w 0x23d641f88f50cfe 0x202a26ec4dd07bd 0x140cc83bb0baa 0x29242ac48f991ea)) (q (w 0x110c4a181989237 0x1a0447a883f0faa 0x1364258483f91f2 0x23d61d485a689b3) (w 0x23ac21c842110d5 0x147c41f81990f6e 0x24ee2108b1091f3 0x48447c493d892a))))) (q (q (q (q (w 0x250e183833891f3 0x1ef247cc8f90f89 0x23e40cc89459702 0x25b42ea87cc92db) (w 0x1f1447c81990776 0x20fc12c82868333 0x1ef20ccc51f0332 0xc34466407180e2)) (q (w 0x20fe090893c8bab 0xf7a3a8c3070ea1 0x233612080490032 0xc47cc44111a9) (w 0x233646683df07ba 0x50249ec07d0125 0x25b611f824104fe 0x502000c00111f1))) (q (q (w 0x213449b48f998d6 0x1892426c0b5047e 0xeec1ef83dd05de 0x265e1838a328c4b) (w 0x21124e7c5650359 0x184c4cc857b1886 0x22c2e483fe942f 0x81c43d4a198bbe)) (q (w 0x39402a8c9e9467 0x1544834a4981be 0x27043bb824294c7 0xbdc4a0863a8eef) (w 0x9ba2b4c5df0ad2 0x147a54cc265036e 0x290a0ccc1990ce6 0xc1228fc9e30532)))) (q (q (q (w 0x63c0c983ff17e2 0xec43b58021066a 0x11bc50784bc860b 0xfec21083b10776) (w 0x17ec2e18305060e 0x1ef4038854d0842 0x1c62eb83bb07a6 0x175c2f688e70a3d)) (q (w 0xeec23b84b50872 0xa6431f43058a9a 0x27145078bb88a3f 0x1daa473c46f0ed7) (w 0x21a23b5c6130bfe 0x21a63db82a5023e 0x1eda4f1ca3f0149 0x6660cc886904b2))) (q (q (w 0x1d22434c1e310f5 0x1d3a43dc6410aa6 0xe4c4e24a3f84ee 0x18fa1c9c6130cae) (w 0x26a4e2c3bb141e 0x4545b6409b9322 0x247e08a891e9537 0xcac5d582190b4d)) (q (w 0x1574267891d09e6 0x2bc629d86770bae 0x1dfa583c3b50b4d 0x1e44393c7271536) (w 0x2d40cc86bb0a96 0x1e8c2a583ae962b 0x256a58fcb150cee 0x11441a7495b8a76))))))) (q (q (q (q (q (q (w 0x26ac4bf84c115c6 0x175c21089d8964f 0x90a4ecc7bd0cee 0x2c7c4ec4b3984ee) (w 0x13cc1518baa93b3 0x1efc2ae8991123a 0x95414f809a963f 0x170433b87a30137)) (q (w 0x66658a89d90332 0x2c9a4ecc9ab15c5 0x10844bf89d9104a 0x66433b87bd1356) (w 0x25fe12a87a28333 0x1c2a0ccc1990f6d 0x146a44ac243112a 0x2ce439349d98afa))) (q (q (w 0x9643c887bf026a 0x14842eb86770bfa 0x1f02393c0b50332 0x9641d7872715e2) (w 0x175c33b85fd0bf6 0x29ba393c1990a42 0x1e4429287bf141e 0xebc1dd80b50e4e)) (q (w 0x175c33b85fd04b2 0x17f44bf81990a42 0x66429085d70cee 0x1c9e2b282ba875f) (w 0x1eda4bfc23704b5 0x13841ef43af875e 0x20dc45685fa89c3 0x66429085d7075e)))) (q (q (q (w 0x157410f86f6875f 0x30bc1d746f78cee 0x29be12c8790906f 0x29bc3c88677050d) (w 0xa1e0cc88370a4a 0x170c2e085d7163d 0x148412c82550cee 0x175c11b8b1e906f)) (q (w 0x29be0b786770a42 0x26c33b85c10e11 0x29bc0b786770b82 0x180a04dc5c30b82) (w 0x1e443df86770dee 0x26c29088370b86 0x1edc0cc83af050e 0x2f3c39388588137))) (q (q (w 0xa1e2be85a48333 0xebe17289891445 0x177c278899309ed 0x2f3c393859e8cef) (w 0x13da37bc0830af6 0x1472384c2ff02a6 0x2ed438f4727808e 0x13661dd83dd09b2)) (q (w 0x16442db85bb0a2d 0x181c08882e50c7e 0x30fc32684b7055e 0x1904628837b06e6) (w 0x136421c84410876 0x230c40c83070072 0x1e622c8c3bb08ee 0x1bd637a852908ca))))) (q (q (q (q (w 0x288c17b8b89069d 0x1fca40cc4f10c2a 0x24c241bc7990a52 0x172440c49318bbe) (w 0x15742ef899114ce 0x26262c48aee9033 0x1e6a2c4c5890a31 0x279438549939032)) (q (w 0x8dc12f49e587ba 0x1bda577c16f14df 0x26c3e146f78a6e 0xa8c15d89888137) (w 0x150c40c42bb935e 0xede1d883b69033 0x1efa024c2290091 0x20643f949899032))) (q (q (w 0x14294898895e3 0x1ae41c806a962b 0x1f0258ac2a51629 0x164600285210b22) (w 0x142c885231311 0x2c543c845918f46 0xec44538838963f 0x26ac3de8b2785ca)) (q (w 0x142908b39843e 0x28cc1724b55963e 0x16462c88b549467 0x12d421c82a91071) (w 0x94c1708b170222 0x2a9a5aac791043e 0x2a437a812b1376 0x26ac58b46f58f32)))) (q (q (q (w 0x2c542c88b55163e 0x225c06d870c9377 0x1f1c37b87c081b7 0x200a37bc0050a46) (w 0x1bdc4c4470d9032 0x283c26149899376 0xeec3cc83b1024e 0x2c9a4ddc47708de)) (q (w 0x264c578821f024e 0x1437a89ba824f 0x13442c88b3908ee 0x2c540028521024e) (w 0x26a093c98908ee 0x49c37b4591963e 0x84438646f58136 0x1644093898908de))) (q (q (w 0x12ca04dc09b0dea 0x49e3de87c10afe 0x26e33d82a50135 0x8462cf857f135d) (w 0x27622c8ca671445 0x26c3db46f5862a 0x6b443785888137 0xbdc46e45898be2)) (q (w 0xa1e1d082868def 0x290a386c25b15f9 0x185431a834f062a 0x285c40646358b82) (w 0x2942bf81ac90df 0x23762b285c90c2e 0x45c46e89e90c7d 0x11dc08b8a5f0136)))))) (q (q (q (q (q (w 0xc541a748dd8136 0x283c31f8a430c2a 0x283c32049898ac6 0x256c46e85331312) (w 0x18fa46ec3bb0bda 0x10e444486410c6a 0x26c23b8117096a 0x158c31a8bde9313)) (q (w 0x11842288a4a8c6b 0xec431a86410b3a 0x18d646e89890fee 0x237604d82c90e19) (w 0x6b231ac63510de 0x14dc31a486f8586 0x262623b807a8c6b 0x25ba46ec53711b9))) (q (q (w 0x255c3d8496f841e 0x1ffa46ec27711ba 0xb2431a88dd0e1a 0xb6231ac5370136) (w 0xbbc0f2894b194a 0x9e406780cd07be 0x255c08b80df04fe 0x1fdc40683bb016a)) (q (w 0x19e433187b10ffe 0x18d604d86350ce6 0x1f0a386c57d1659 0x23c231ac6350bae) (w 0x149453848dd8872 0x26ee05a89e49327 0x1efc09a89930f81 0x19cc2eb863d0aa6)))) (q (q (q (w 0x170412d85fc93b3 0x175c04d82c913b2 0x1e8c31a854b0ce6 0x27662c2859c8bfb) (w 0x1efa455c2771155 0x17f62fe827712ae 0x334220813714ed 0x37c62084b5019e)) (q (w 0x1e8a09bc4cb0a4a 0xeec4dd45fd8bfa 0x8a412049bb8a4a 0x7944a588e493cb) (w 0x9e406780cd1386 0x45c4ab80df04fe 0x132c09a84e905de 0x1fdc05a809b0a4a))) (q (q (w 0x22ac4dd49578cf2 0x1ffc31a880512ae 0x1ec405a85fd0f62 0x71427945fd8bfa) (w 0x17042e1899118b6 0x1504339855d0bbe 0x21642ff82988c6b 0x1ec62ae85df0c26)) (q (w 0xb2431a825b018d 0xd3a063c5fd0136 0x116432145fd93b2 0x31c3e146358c2a) (w 0xac44bc40c78f22 0x21223ffc6510c9a 0x1ec43e348498586 0x22ae2968afe8f63))))) (q (q (q (q (w 0x255e2e4860713c5 0x131a4a1c94307f5 0x17b44ad49bb8242 0xe7c24984bc92b7) (w 0x278e1cc84b69387 0x283e02c811301c9 0xf7a217c617085d 0x646683dd0002)) (q (w 0x233631d85c918b5 0x190250bc05301c5 0x119414c863f085e 0x290e097823c885f) (w 0x2a82525c4971831 0x150c29e4a5f8bea 0x1bd629b86f48a7b 0x41a533c5d91691))) (q (q (w 0x149446f41078cca 0x29c62f38b3a91bf 0x321253bc67917e1 0x177c1ff4aa18242) (w 0x24ee33f893a87ff 0xeda384c5e70e11 0x14dc38643b78cf2 0xa36250828c8e1b)) (q (w 0x20fa549c1b51525 0x177c217483f8cfe 0x6e2f4801a885f 0x2d02431c5c710c5) (w 0x149461b4aa7876e 0x9a6160826895e3 0xe0a1d9c6790765 0x6b41f68331065e)))) (q (q (q (w 0x240e48157045e 0x174c1f884ef078a 0x11ac12585cd0c86 0xaac06282470bc6) (w 0x636538818c865f 0x17203ac03300e9 0x19bc134405d823a 0x175c33a895a84d3)) (q (w 0x184c4b3882e8663 0xe0e06387c70cc2 0xb141e2c2c31519 0x19cc4b344ef8c26) (w 0x11dc08b8957096a 0x26c29d83310f7a 0x19cc4f4886c905f 0x45c09b87bf0556))) (q (q (w 0x20bc3e0809b08ee 0x270c41284bc826f 0x114431c85fc897b 0x199c4e288d1097a) (w 0x152c1d885fb0b82 0x1ef445686750bae 0x1e440638383026e 0x64c1b38942826f)) (q (w 0xea42b185a70c76 0x175c1dd876b108a 0x154433086130bd6 0x175c1dd85ff11ce) (w 0x1f1c33086130bd6 0x15343398c3a8327 0x64e09b81930bae 0x18fc3208617139d))))))))) (q (q (q (q (q (q (q (q (w 0x16142d243838532 0x18541a745fd8742 0x1104620862e8cc3 0x37c06783bb11e2) (w 0x1982317c477022e 0x18bc3df8ae90ad2 0x1f041c182090bfa 0x23c421c8673060a)) (q (w 0x15442eb8477022e 0x19d403843058136 0x64c09b83050f7a 0x192432d40718f86) (w 0x190a09bc581170e 0x190a0c9c4390b92 0xc1621c82eb1282 0x184c1be83c5179d))) (q (q (w 0x4cc12045518cc6 0x22b44c487c68267 0xa419f456980e2 0x93c2b28157003e) (w 0x171c1d089910c7a 0x21e42fd834f0b82 0x2a4339854b1562 0x15a406382ab0bae)) (q (w 0x1ec038402980e2 0xa43fb880d08ee 0x1ee02783388053 0x27242f58b451399) (w 0x25d22b4c029018e 0x91a14bc5e3052e 0x23440d688590392 0xa5c1c982c50bc6)))) (q (q (q (w 0x55c130834f18a6 0x198c4e4888910f2 0x26c16482ab1482 0xa403880a9018e) (w 0xa40638b850ad2 0xaac60389d28053 0x484261429788ca 0x31c3508028858b)) (q (w 0x2a433c82968727 0xe4c063802900e2 0x31e11580708053 0xb4a14bc6731695) (w 0xa4063807104ae 0xc141ee40298f86 0x1429083bb112e 0x45c4cb40718052))) (q (q (w 0x2482063c4771186 0x193432980b5059a 0x230c1b9837b096e 0x3142169c3bb08ee) (w 0xe426c84410876 0x230c16983bb07fa 0xd3a182c3bb08ee 0x71438686f70c6a)) (q (w 0xa4002852118b6 0x177c2ae88ab099e 0x1854386834e8727 0x177c5e344d98b82) (w 0x2d400045698aba 0x1404613864d0b5a 0xeec23b88c305a6 0xe7c5ba4001800a))))) (q (q (q (q (w 0xe7e389879085a7 0x15a22fec029000a 0x316c1c981c50b82 0x13c417588ab0776) (w 0x17f42ae85df099e 0xe4e01480050a42 0xaac2b486f709b1 0x133c27882eb0726)) (q (w 0xa400285210776 0xe4e2fe855d0bbe 0xe4c3e085270f21 0x15a21c9c029000a) (w 0x162226cc2eb0556 0x126c2b4c6cf070e 0x15ec4cc82c307ce 0x16263098663179e))) (q (q (w 0xa400285210f8e 0x15943bc45fd8726 0x2d1416186cf035a 0xe4c3e38663179e) (w 0x1eba2fec5fd0b86 0x12317c7ad0a46 0x17f43df802915b6 0x18d642f87f48bfb)) (q (w 0x25341fd8c9f0e99 0xbac1ac82ef19ae 0xf4c05a889707ba 0x1429085f70776) (w 0x13f418287bc85df 0x192604d85fd0f46 0x129c014862105dd 0x1e8c2fe864909fa)))) (q (q (q (w 0xc143fa46498f7e 0x14324862f0a46 0xc16014809b0bfa 0xc143fe80010fe5) (w 0x17f400286490c5e 0xbba000c0290136 0x18bc2fe86210a46 0x129c01480050c92)) (q (w 0x11bc49f42ef8002 0x1ddc08882cd16d2 0x33c06680db109a 0xf740ae83590872) (w 0xeec1778b05112e 0x1924317839302de 0xa404d85fd000a 0x1f1a000c0010cf2))) (q (q (w 0xeec1ed8439172a 0x198c3d842cd8002 0xbac27885c30f8e 0x177c0028521059a) (w 0xb3601480010aba 0xb6c0f9890b0b4d 0x33413b877685df 0x2d40ae8071019e)) (q (w 0x15742ef84d10776 0xd5406d40718002 0xe408b8989019a 0xeec23b83fd1186) (w 0x26c16684d10f56 0x10ba038c00100e2 0x1c433c83b70412 0x31a000c3930002)))))) (q (q (q (q (q (w 0xfd4211889705d6 0x1ef42fb83bb07a6 0x1c6014809b0bfa 0x17f403889890f79) (w 0x1d41b9862480e3 0x110407288c3096e 0x225c06f84b5019a 0x1d623b83bb022e)) (q (w 0xffc53285c909b1 0xe4c1dd8071029a 0x27ac0d640718002 0x49a04dc5e311a2) (w 0xaa404d84fd0412 0xe4c33c84a708ca 0x14618800100e2 0xecc1a740298052))) (q (q (w 0x114423085c91322 0xa40a68a1907fe 0xe4c00080710cf2 0x17242dd863e8003) (w 0x1c633986b28053 0x2542063c1351129 0x49e2d680db93c2 0x1d520aec0cd01bd)) (q (w 0xb360988243027a 0x1bcc5df842907f5 0x33c1fe43058e3a 0x1bcc18284290727) (w 0xede65282d68767 0xffe22a8467069d 0x108e05e83cb10fd 0x14ec00080710f71)))) (q (q (q (w 0x1c600086b10bda 0x20f2217c46b166d 0x944d044d98576 0x14c417d88b70cee) (w 0x1f0a29dc4cf08d6 0x5dc121407180e2 0x210c3e3417785b6 0x27b416c82b308d6)) (q (w 0x79413b82791296 0x37c02b8177019a 0x1ee42f08cb301ca 0xfca2fec0010f46) (w 0x18962f086130eba 0x261a2fec5fd0f21 0x2a6c317c77f0d76 0x17f43db879104be))) (q (q (w 0xb922fec0710bee 0x19261528383041a 0x4543db825f0c5d 0x1c42fb85fd022e) (w 0xe7c47287be8bfb 0x47416c853b03b2 0x9dc13c89ed1296 0x5de3d1879102ee)) (q (w 0x15c06681e51512 0x32cc07280df0efe 0x18843c887b91536 0x14ee2fe80710002) (w 0x17f429d81171511 0x7d44b9453b8c42 0x1dfc0f281768bfb 0x1ee43db805900ae))))) (q (q (q (q (w 0x37c01780cd0f22 0x5de000807101ca 0x302a317c5290e15 0x30c08146538836) (w 0x1174329466180da 0x1edc089877f129e 0x5dc08887b90f7a 0x22da0bbc0010a76)) (q (w 0x1aea329c4cf0a62 0x21a417446678592 0x19f433389ab05c6 0x97c3de85e108ba) (w 0x17dc00081770f72 0x562038c53b00e2 0x5de0ca8c470392 0x2ee20e4c1e30359))) (q (q (w 0x7140d641e38b92 0x97e4f682cc838b 0x11ec1e0860f0861 0x119e233884485c7) (w 0x279c2f884d9141a 0x172c57244d98f8e 0xec425e856310ae 0x11742f0841b0cf2)) (q (w 0x14ee00087b9097b 0x329402d81f918b9 0x1a240f2869b04be 0x49c600425f8262) (w 0x49e08b813104be 0x11dc093884f0f7d 0x43dc85e109fa 0x37c06780cd01ca)))) (q (q (q (w 0x119c0f14127822e 0x16245e785ff1332 0x1f1c30985f10cc6 0x1edc29d87bd024e) (w 0x43dc85e102de 0x49e03887a30a72 0xd3c30a86bb0c7d 0x26ac10f839114ee)) (q (w 0x1784253867d08ba 0xb2429c80010f72 0x97e2f084d883c7 0x11ac21789d10c91) (w 0x1ee42f081110cf6 0x26bc4f544678002 0x1694453857f035a 0xe5c21c8a89043e))) (q (q (w 0x11dc23384b7096a 0xb240f187bd04be 0x1ee42f08539024e 0x1c603880010c42) (w 0x8fa076c6b501d9 0x2f44a94127844e 0x9fc15b824283c7 0x66615d819884bf)) (q (w 0x147a15bc0671279 0xe0a15dc5e108d6 0x106c4d6446782ce 0x4845f244d98b96) (w 0xd3a28fc7bd08ba 0x147c3dc43018602 0x8240bb451f8002 0x2e941c184670aba))))))) (q (q (q (q (q (q (w 0x14e42f0825d08d6 0x97608b82d682ef 0xe7c3bf81351469 0x15740f9820f0f7e) (w 0xe5c29b859d0b4a 0xe0c08b84b70afe 0x11dc23587b70f22 0x147c0bb87c30bc2)) (q (w 0x5de4a780010f72 0x214c1bd80331851 0x2ac05880d90802 0x1454226420f88ee) (w 0x327c38f8747177e 0x2f8c10780e3019e 0x18843db8117096e 0x11dc05884fd0002))) (q (q (w 0x18fa0bbc07102ee 0x1ef435d846b09b2 0x1c405485e10592 0xc9428b420f82ee) (w 0x21fc326856f0a6e 0x17042e5860707e2 0xa9423580290c7e 0x2a42f0820f08ee)) (q (w 0x43dc817700e2 0x285a014c1770cf6 0xa43d14071819e 0x175c20f82968053) (w 0xa600087b90052 0xb6c16b82b11295 0x184c1be82ba82ef 0xdee01487c6841f)))) (q (q (q (w 0x1ee41bd8663041d 0xf041fe420f8002 0x3c21bec47b06f7 0xe2c1a740f1823a) (w 0x258463c436186c2 0x1fcc2a981350707 0x21da1c5cae90c76 0x1784063874f0152)) (q (w 0x1d3c4af8242873f 0x15940354467826a 0x1ae31f86410c2e 0x1366121822914a1) (w 0x211428ac0dd0575 0x1aa28fc6130bf2 0x1ae2f0846b023e 0x1aa29dc5af07f5))) (q (q (w 0x16bc4c5406b854a 0x94c17045898772 0x514124460f843e 0x192c41c85cd04a6) (w 0xa7c10f82530c1e 0x18560c687b48c1f 0xb0c59f464b92d2 0x1aca161ca8d069e)) (q (w 0x74c52246678a96 0xe7c2e5838a8d43 0xbac3a4438b8bc2 0x172c2a983f1073f) (w 0xe2c13b863f0c82 0xe2e2f080c70152 0x17841f880a909f1 0x13e6243899887e3))))) (q (q (q (q (w 0x2cfa358c4a301b9 0x154c4c946b38582 0xaa6154809a8d9f 0x1bde13b84d918f1) (w 0x21ba3a4c18d0f55 0x2162358cb3f0d62 0x2fec1ad85530dee 0x409a8c8f0322)) (q (w 0x196c06e83c48def 0x37422a82c2878b 0x184c3d7884501d6 0x126c07542c38bf2) (w 0x13bc59f834f08aa 0x184c42283c489df 0x10be21787d6878b 0xe2a3a6c20f1011))) (q (q (w 0x1d763cc883708d6 0x1e4a325c64b0fad 0x10e443d476b80d6 0x41aa84b514a2) (w 0x1de64b487d08eef 0xfcc13b85530705 0x184c09a85e10c7e 0x1de40cc87b68707)) (q (w 0x28fa0ccc5e10dee 0x217404b877714a2 0x31c054858907fa 0x41aa84b50872) (w 0x25e09a85290bc2 0x4544f38a1105c9 0x1f5c04b8111054a 0x26643e041998332)))) (q (q (q (w 0x10ba37bc6130dee 0x11bc37b874d0d9e 0x6662f081350332 0x66432589690f49) (w 0x17e427741998ed6 0x6660cc82370c96 0x2a42c480d707f9 0x4d429485e1018e)) (q (w 0x10be23b809708d6 0x1ac277c18d0f49 0x6660cc876b085e 0x6660cc806b0f9d) (w 0x1d240cc875d0fe5 0xd6c39241998332 0x217434581911326 0x162405880ab1012))) (q (q (w 0xe0c06380a9041e 0x178423a847108d6 0x31e2948135046e 0x31c04bc117012d) (w 0xf12063c1990f22 0x264c0b8899f0ade 0xb6c1578bcf0586 0xfcc2a9852905ae)) (q (w 0x178431f87a304ee 0x11ac08b85f90c26 0x66406387910c2a 0x2a4c11c8bfa818f) (w 0x1e420b8c2db059a 0x322204bc477012e 0x64651e826d00ae 0x31c04b818d0f45)))))) (q (q (q (q (q (w 0x1d2204bc7bf0332 0x1fcc41b87990716 0x14dc1434097812e 0x25e2358096818f) (w 0x2ba42e582fb07e1 0xa8c2a188cc831b 0x21b42ae85e1053e 0x25c235818d09de)) (q (w 0xe5c0f985a28333 0x15bc08b84b705b6 0x2e0c3da42398c9a 0x157411c426d972a) (w 0x21b413b8ae90c0e 0x11ac0c6826d08ee 0x25a0ccc0970332 0x11ac0cc8749031a))) (q (q (w 0x32945f38a6c812f 0x80416b84b706aa 0x63623b82db03f6 0x6662538af5012d) (w 0x79411cca6314f5 0xacc08b89ed0e6a 0xf041fe80cd1132 0x2fec0068c2884db)) (q (w 0x6bc0db81bd02ae 0x1e3c4f780c51482 0xb242fb827704da 0x45c25b8be713ee) (w 0x230c01c88990566 0x1e6c1e083fd019a 0x1e746078a82850f 0x8dc166802901b2)))) (q (q (q (w 0x30a2014c1170002 0x13b45fd8c0f0026 0xaac0628a41025a 0xb6c54980290f1e) (w 0x27dc16485f7050e 0x230c01c88990566 0x30cc1e083fd019a 0x45c1aa84b717ce)) (q (w 0x43d0819917c6 0x25c33185130c42 0xa63cd83f5094e 0xa42918305143d) (w 0x230c1fe82b30072 0x30cc1e08899184e 0x2f8c1aa84b717ce 0x198c3d08513022e))) (q (q (w 0x25c00083f50c42 0xa60cc879b094e 0x286a06cc46b1351 0x2a1c04b41999516) (w 0x13643a74287894e 0x327a161c13518f2 0x14c547438380ae 0xe2e64f80df01c6)) (q (w 0x28e21e2c057120d 0x286c25a84b1022a 0xfce5f384b687e3 0x27b4165817f0609) (w 0x12d41598529031a 0xe2c1a3417f896e 0x12e448f839c831b 0xd1c0c6872d193e))))) (q (q (q (q (w 0x18841f8418d8dda 0x4c39c438b8002 0x202446f8af1181e 0x8dc161827f041e) (w 0x28d21f8c0010c42 0x40c08e878d0402 0xb24520812d0cba 0xfc43da82ab018a)) (q (w 0xfc61d98a1e8207 0x5fc0c885b50996 0x27dc44c8c270bfa 0x10e421580cd0206) (w 0xe429485f7096a 0x8d41e083fb07fa 0x129c04b86630716 0xa1c08b8029050e))) (q (q (w 0x33c066810282ff 0x2f9c21c83730802 0xa1c2fb84b5096e 0x25c33180290a52) (w 0xa1c08b817f094e 0x40c08b83548207 0x1cdc5234103850e 0x63402b86e501ca)) (q (w 0x258c3da417f8a52 0x13b20c6c12d026a 0x66425c835706a6 0x11c408b817f031a) (w 0x198c081847708ea 0x25c2fb80010c42 0x14a414382c9094e 0x11dc1f940298052)))) (q (q (q (w 0xa601487be812f 0xafc081c1630c99 0xe462841638b56 0xd3a0bfc3fb07fa) (w 0x6461d5818d8746 0x4b453c805711c5 0x1bec2d780cf193e 0x1b241fd840105f6)) (q (w 0x286c39e874706e6 0x12dc0008621089a 0x13c51b419986aa 0x150c2788339185a) (w 0xf041fd830705f6 0x10e42f0855d0332 0x1e4425b8397096a 0x90c0ee41998052))) (q (q (w 0x204c05480c504ee 0x13c409685c9185a 0x11ac17d85430df6 0x13442f086210aba) (w 0x45c014819908ee 0xab40aa4199850e 0x30b440980c3018a 0xbec37d84f10b92)) (q (w 0xa42f0855d08d6 0x2daa014c1990a42 0x9dc17741998cf6 0x14520eec9910872) (w 0x6b211ac6130cc6 0xf2421b80f90c4a 0x37409b834f08aa 0x184c33185f90a9e)))))))) (q (q (q (q (q (q (q (w 0x18844ff851e81f3 0x2ac34a41378c8e 0x19ec30742878162 0x1f5c4ff806a857f) (w 0xbec19c42ef8c42 0x2c434c438b8a92 0xff406f80e30786 0x2a3a1d1c401061a)) (q (w 0xff406f83c10162 0x8e21d5c355096a 0x1c0438286890e66 0x3342da8227056a) (w 0xfec0ef8503019e 0x10ac44c8c2707fa 0xbbc1f98c330782 0x425b84b506aa))) (q (q (w 0x4de3d181370c42 0x4de09b820f0f81 0x198c2fc884501f1 0xcc1d540f98052) (w 0xe8c07184010732 0xcc5294239896e 0x37c1fe8401001e 0x67c2d0400f81c6)) (q (w 0xb6c2da81f302e2 0xfec159856f0a06 0x10ac44c8c2704da 0x27dc2a78c330782) (w 0xe5c1aa87c7012e 0x12dc25a8239019e 0xa4310816f0002 0x318456c8a7a82e3)))) (q (q (q (w 0x16d436a8a3d0e62 0x3e40b887a2833f 0xacc2bb4171826e 0x30cc11cc899184e) (w 0x202404b83b30ee6 0x12d41aa817101f2 0x43108137096e 0x11bc11a40f9841e)) (q (w 0x1f1a0b8c0f9026f 0x3e60b880f908ee 0xafc3db40d981b2 0x5c607c80290bc2) (w 0xacc281819f0f7d 0x2264613888f07f6 0x31415583c10856 0x1f1c04b89f71866))) (q (q (w 0x12d421c8355096e 0x3640b8800f019a 0x401480f9046e 0x1f1c09b819f8c42) (w 0xfc209bc19f08ee 0x30cc44c8c2703be 0x25c09b80010c42 0x1f1c1aa84b5096e)) (q (w 0x15443e3419f81b2 0x3e43e0819f08ee 0x2a245194137826e 0x78c005805d1072) (w 0x1aec3bf846b0cc2 0xa42f086210f6e 0xa608a81170222 0x2e54618405d826e))))) (q (q (q (q (w 0x4de27e84b50872 0x184c2ae81dd1729 0x4dc2378514833f 0x4de331861300ba) (w 0xf0461385011185 0x25c5f183551436 0x431087c708ee 0x17609b805d02e2)) (q (w 0x1dcc0b1823902fd 0x12dc1aa80cf060a 0x25c23b8be3001e 0x1740b880d90f8e) (w 0x3e07c82370002 0x1763e885230f9d 0x2e52007c029001d 0x22ec321402988d6))) (q (q (w 0x4b42e485e1185a 0x3e00787bc81b3 0x24ba07cc5b1195d 0x10419a41378792) (w 0x12f40074163867e 0x33c1868400801f 0x7761e18c1082e3 0x100a0f1c1ab0551)) (q (w 0x1472107c48d082a 0x1a3211ac3190a7e 0x1a0c5a741198232 0x9b62de84028473) (w 0x552154c8c107b9 0x113c25f42bf8ac2 0xdd429d42ef8912 0x12c0b5430595a6)))) (q (q (q (w 0x21021aac5190a2e 0xbc072439988a2 0xa8e1518aec8747 0x232a1d5c48b0ef5) (w 0xeb41a743b38be6 0xfc624283988787 0x83a136c5b704d9 0x19f458d420f8be6)) (q (w 0x4de22b813687e7 0xc7e2c3831f07cd 0xff655f875107f5 0x30aa215c1fb1581) (w 0xd1a217c28304f6 0x29d436c44378736 0x123465d444d961e 0xbc53944bd8be6))) (q (q (w 0x136656f80df01ca 0x3de30b829301ed 0xa4e355804b0ef9 0xd1a277c2851485) (w 0x4c4df4503887a 0x3941f083dd005e 0xcc287451581be 0x143e5fc80e30062)) (q (w 0x319a28ec1f91471 0x100a28fc92b14ea 0x1ee229dc5c70ba6 0x1f2a29fc7bb0002) (w 0x15bc5e94577800a 0x44c3464589814a 0x16b446984f48b57 0xa04121823f025a)))))) (q (q (q (q (q (w 0x400787da8c1f 0x185e2a688928c2b 0x176427b8b351239 0x13ec10746258a82) (w 0xd7c624420f891a 0xece24683b289f7 0x192e30986631321 0x21c21d3c463074d)) (q (w 0xefc1ee465d86f2 0x25f2057c0af0cc3 0x2a7c652467d88b6 0x1434565850a8d1b) (w 0x1b3e21e8ab88d93 0x8d236ac44f0981 0x11ec1c942358bea 0x2ac22481e50782))) (q (q (w 0xe4e39f80b1016a 0x79237bc46f17d1 0xf9a382c0ad0166 0x172430c861b0ad2) (w 0x19b44cc857b0a72 0x15a62f48af887cf 0x2b1a398c0ab0d11 0x31e2399c4cb195e)) (q (w 0x18cc1254737917e 0x21c2319c5e30b9a 0x176c33347398e66 0x1cfe52e833e8e7b) (w 0xd3a0f6c72703d9 0x17a437c472788ae 0x6f40da82da8df3 0x1d3665684b48e93)))) (q (q (q (w 0x13aa37cc3cb0df1 0x16a631584eb8b52 0x1b8c06783810405 0x75436e869103ca) (w 0xe723a7c2db05ae 0x1d4625c84b506ea 0x2c9225fc41b097d 0x115c1f6475d874a)) (q (w 0x12fe22f84be8ed7 0x1dde20c854b1189 0x12e23bcc66d1501 0x23d23bdc443009a) (w 0x7c40d6478f8ace 0x199e33986668f27 0x24fa3ccc67310c1 0x72c3c9479b8956))) (q (q (w 0x1e4e13885a70b4a 0x2d1a3cec4a104d1 0x17ac3ce47a58832 0x1eb62b78abe8f57) (w 0xa44150857f1231 0x260410682908543 0x1ebe488811f0aff 0x1ec655f898d07f5)) (q (w 0x2baa3cec5f30f39 0x26bc2c847b58752 0x157c4ac4591841a 0xcb619683ea9027) (w 0x2562417c1171415 0x163431f48378ac2 0x173c59885cb0c86 0x19ec2c8483d8b7a))))) (q (q (q (q (w 0x210600b88d48b23 0x210e1ed83dd06a6 0x2d72426c5f314a9 0x2132427c3b50a9e) (w 0x194224ec581093a 0x9ac55f41038206 0x205c45982650c52 0xe2a135c1170c12)) (q (w 0x20aa1c5c061062e 0x116c1a7484d8186 0x13b60db84ec90a7 0x12d242bccaf0c9d) (w 0xa0c15a426b84d6 0x2afc0ef869f10e2 0x1bcc38386090ca2 0x2166341867c8e0f))) (q (q (w 0xb6242fc4571259 0xa4448448618366 0x2a72105c20b138e 0x198c2fc48698cde) (w 0x113e22788528bf3 0xc12398c0b10e61 0x7040e4430586e6 0x77c3d341c184e2)) (q (w 0x309c40b81030d3e 0xbc20e4c60908f6 0x16bc04042f18026 0x2bea040c40107f6) (w 0xdce29885e7099e 0x2bea1e8c3d11171 0x30401547a78bce 0x179418084f08057)))) (q (q (q (w 0x1f8400087ec8603 0xdbe011836e90a7 0x75c1bf8427118d 0xd7c16a86510c9e) (w 0xa04459860915c2 0x179417d88368ca3 0x7541ab8870906f 0x29d416d82d70c62)) (q (w 0x9940b94631961e 0xd241a584a482e7 0xb540da862a90df 0x77c55f462b8506) (w 0x7ac0b541df902e 0x146c1ca804303d7 0xa5e2eb82968087 0x185a359c66f0d65))) (q (q (w 0xae407b461784b2 0xae62a187b481ef 0x217a2ebc5d70ccd 0x19ec40c46678792) (w 0x1ae33d806a8f6b 0x82a3c9c1c10f25 0x2ac4f241298252 0x192633d86488417)) (q (w 0x143a28ec51d1869 0x148c400450f8a46 0xec43bc4819900e 0x21de00087c490bf) (w 0x2d443dcca30c1d 0x21ea43fc0050a42 0x266a43dc0050a42 0xa0417583d910e6))))))) (q (q (q (w 0xf6c36187c487b3 0xeec000894d0616 0x1d7c0598623193e 0x13440b7852b0e76) (w 0x46c175800509fa 0xc2e08d82eb112e 0x1df21f3c48707cd 0xa2a0c1c7790306)) (q (w 0x1e8c00087c510fe 0xff2145c30b030a 0x1f1447486c308fa 0xeec00087a3016a) (w 0x1cec1fec0050a42 0x14268816f0a56 0x60c14587c709fa 0xec40028521025a))) (q (q (w 0xf9c1a741838616 0x1429087c7165e 0xa2e0c1853d099e 0x109460e83410ddd) (w 0xc543e2834f0c12 0xd061dd8001060e 0x87c4bb818b1039 0x225c3db82eb0d06)) (q (w 0xec400087c510fe 0x1e8c1a08167016a 0x60c29e828b0616 0x13440b7852b0eb6) (w 0xc1c4fd000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,66527433515093),(3,1026920227353051177),(7,139102516093015),(13,8117526774614909689990),(16,1044953874766020741),(17,98967322140813),(19,125359158239381),(20,140204712960213),(21,7231938918596048126085),(26,14508290530588405591506951),(27,564564738657337358001124933777),(33,589329584920774334878307631272),(36,247613700556247612757293187076),(38,68725181653069),(46,8486529200182671515712),(52,722987208043732520057752944644),(53,16980287681),(56,47831507533831),(57,8117414164830398611590),(58,4685909891720541642772),(59,1216014784571498502),(60,4706088545150464891001834642219144),(61,1044949476048404489),(64,88859885128365020432351272),(65,140203236270257),(66,105015239254048),(69,1139548160047980764),(70,77380661402830224840327313),(72,7674638263316085088398),(74,923334691372802184),(75,572010484829118496),(77,9445872497403442348204),(78,14905541237436853002284),(82,9187550532977523703905),(83,14429888659),(87,50583239565331),(92,12953460752),(99,140752992198832),(108,626468994877572400713565511733),(109,314473645979557527896218501152),(110,140754602934447),(117,1148557008100360373),(118,216060075130907),(120,1139531663681945745),(122,1126021967399051411),(123,1139516821147631763),(124,468430990323638319),(125,9076770979996205465732),(129,13503588686185123004494),(131,1148557009711014095),(135,563000534983155732),(140,436884902009708561),(141,1040457421158785193),(145,7121298999747664085137),(146,9445746396616225063057),(147,32989308690452),(148,990898032773046412),(152,454899300049461268),(153,238718270792957957),(155,17114554581),(159,722988418740655753939327975428),(161,5922721126019523290836145675747332),(164,125907236135081),(167,101167217877125),(174,47830903455763),(175,563017030409134125),(177,1044953874766004359),(184,56631157776391),(185,4021678473083544305710),(186,140204712845502),(187,14905541204448148529184),(189,906210496653136089734894305340),(191,30831076793430702073430092),(193,571997517454814657847312965717),(196,4612176961917619044372),(198,119860794851473),(200,14631444625),(201,9335151509363718848605),(204,9335115478366401601705),(207,633902378470212595669413666848),(210,567488191557648428),(223,1071984268623061157),(224,12819341489),(225,9445800424966601416864),(226,103916332499109),(228,314474552673895213422917165100),(231,9334899274795613192337),(237,1153061709118496993),(238,6308945939),(239,69827377741871),(241,1153060607593242805),(242,222652312633348),(245,92370185085062),(246,74357498236005667501834391),(251,68725651152941),(254,9335065933273747808416),(258,3099287204209620992004),(261,3557064723),(263,9445881514501254865094),(264,633901773380113490954656653488),(265,1148555360644874433),(274,619044377583625474082601345060),(277,12080291861),(278,572024227247915055),(282,1040455773166313638),(284,1013431976714698945),(285,4612172457768235868181),(291,846777897163456660),(296,1153061708849987756),(302,53330676531260),(303,292763115857379348),(308,140204243140801),(309,4686035998008270356532),(310,1103503968993730758),(311,4575080794195117850668),(314,563003284097843253),(323,224853684822022),(325,571997517454814635307324596309),(326,140204712845493),(327,4686035998007800537120),(328,12953559214),(329,140203236565127),(331,139104932913368),(332,16980091054),(333,1099004218327802025),(336,633901471001080129458791751856),(337,1153060607593291949),(340,414377898989232148),(347,7674777876554405118097),(348,140752857964720),(349,1153060609606721710),(351,8744788114220317450372),(353,257522056647699677509469937670),(354,1153045214564942032),(358,30527775292244086690578438),(359,53332488618049),(361,1013430876934627488),(369,572007736318550042),(375,8302021240249244057760),(376,1459212463857246217),(380,8560262142083711697029),(384,71335183677961896652873934),(385,1031445275444158597),(386,468430991934496847),(389,69823915506775043221413973),(397,9408974512256620175567),(399,9408884439714182652111),(400,74357129229057803783684231),(406,8117540287063730061449),(407,139102516609205),(408,139104932913377),(419,224306412503116),(424,9076843046387410395302),(426,74357719601440902301991080),(430,1842007436194955310),(432,131406270963909),(434,9445872495206566863053),(439,584374197137547174708000391333),(441,127008962420909),(445,51683154124822),(446,69825095983126),(448,17593662578695),(449,1842020079101992969),(450,38387453479846891496267846),(451,77380034150470326601253037),(452,9445746396616225054880),(453,8449568166842706763911),(456,1139534415548506272),(457,1002769818758124531896023425045),(460,9445872500154973249752),(461,563003284902903825),(463,7268503610982702424105),(465,17593729712135),(467,1013431976446238880),(469,9445746396616225120463),(471,77380476696672316262072480),(473,1148557009174143191),(475,14905541204448148553760),(481,123709689569486),(482,29139809861637),(488,74357940935341589365407891),(490,1139531666433941652),(492,574473393843658247406673633301),(501,990910679573102740),(504,9445872500154771898583),(505,139103322169537),(510,8032406185751998107284578306269220),(511,139103053717710),(514,999917878962077846),(517,140202229817479),(529,139102718173331),(533,562985690569449504),(534,52232909922324),(535,314474552415622775944287592494),(538,628941247698974383220416757902),(539,123315045723609250320875537),(550,14610384306913283522592),(551,123709890928846),(563,544758907138607916221928480809),(576,468400752277233669),(577,9664471073),(590,140204712845519),(598,1112492474403037332),(599,69826370846779),(601,1153052361591488681),(606,1148557008301646014),(607,1013431976244936864),(614,3320796782122099712006),(620,3726656680789526446100),(621,31435797989182994966487072),(622,3726688205987186515988),(624,3874271165776117669908),(629,554002134573023268),(630,3984965149812410785837),(631,562979093835259945),(634,1062977070777794724),(636,9445881521098727366875),(637,4021822604766240997454),(641,15053106167432971141196),(642,140203236311206),(643,1837538475210555468),(647,4464575992131244785671),(648,563017030140862524),(649,9371909852130196578344),(650,3394583758416938008596),(653,1071984270166769830),(654,27203819665191654117556273),(655,2535529008627654552108231844962350),(665,1008905279020638229),(669,999917878962077875),(670,15369609380),(671,16980295892),(675,136904567349432),(680,140204712976565),(692,8117553797861740028052),(693,140202833862860),(699,7896071221203576725568),(703,1153027619828408480),(708,616564265785070670788873166935),(712,139103590424753),(714,1819488887564034066),(717,4021840617514677665836),(724,4612172462717045014564),(725,35738154770449),(746,31133160660864922755940356),(747,139104933036245),(764,140204712829133),(766,571992889958408224),(767,1153061709118619823),(769,1153058409375531192),(770,4649007398023202455628),(775,70126147029208501911461908),(778,1139533859148005463),(779,1121502421430075528),(783,1148553160883421371),(785,224855832305670),(786,75264081897717705106325636),(789,563017027993190445),(791,4464598510126361813012),(792,309512818435974972918651650080),(793,9482766002593493065876),(794,8486529217774857560160),(800,1153060608667254972),(802,46733271195701),(804,9335151500565344141472),(805,140204712960188),(808,4686036000755103023157),(809,127008962683044),(813,1153061708313116862),(814,28715308972093318854197292),(816,50583239294995),(819,137453853434069),(821,1148554809748136129),(827,626467786025566774630070681732),(830,9445746394417000456352),(834,213856219611140),(835,959367887847833774),(836,216055242866692),(837,218254266122244),(838,38386973868998526354579500),(839,213858904293420),(840,216057927548972),(841,3318039),(842,224851335888900),(843,81919790981188),(844,1475820599486753849348),(846,3318025),(847,69825297096763),(848,2361444477154198085648),(849,4021840617514879008812),(850,3350799),(851,999917878962077828),(852,563007134804353069),(853,140203236565190),(854,4095636594410358423596),(855,1004420927289540672),(856,140754602811564),(857,17114456257),(858,3219739),(859,140204444541157),(860,68725584339004),(861,16980090944),(863,3219749),(864,3252517),(865,1783494178157273166),(867,3350821),(868,98531513050719486512644174),(870,3252519),(871,68726725288027),(872,74357498236005666696560809),(873,3350823),(874,77379554490088964776173728),(875,1801471740275482642),(876,217707194990636),(877,1819486138784964626),(878,222105241501740),(879,224854020571180),(880,572025876515348512),(882,468429889805295621),(883,37782953708079925550268453),(884,1148555359436914878),(885,139100368650340),(886,213861052039244),(887,216060075294796),(888,220458121805900),(889,222657145061452),(890,15503843494),(891,122609573044256),(892,972894630655205523),(893,139103590449316),(895,3350845),(897,68723436593188),(898,222656809050118),(899,38388006882170751916015677),(900,1044961022799421573),(901,3984965149811403989012),(902,135255434215631),(903,3219781),(904,3252549),(905,125352446599209),(906,3318085),(909,3252551),(910,3318087),(912,27204004159657838140555282),(913,218259904036963),(914,217709342736460),(915,121510330745036),(916,572024229395554366),(917,140752589668572),(920,216057591799814),(921,3837386693622905561120),(922,3318097),(923,4612140932571314167849),(924,17282053283484174114425687844971708448),(925,3252585),(926,140754200477909),(927,1044954974814503048),(929,139103322218702),(930,3318111),(932,59927746158624),(933,1153061709118496958),(934,123314012683421475182051360),(935,1764730585858829741031511661101060),(936,12396648917279309037584),(937,110016861721360227189096492),(938,18135842856281024290144260),(939,18135842856281025699545094),(942,9187491980684071469263),(945,3136216737647807332357),(949,9002997515050207035540),(952,32946549349750620708782124),(955,16980582615),(956,9408884439714115485872),(957,563003285440143392),(958,140203236565158),(967,1153049061714428077),(969,1153049061915877565),(972,139104932765880),(973,4685909895017532907553),(974,17114521793),(978,140204444647639),(979,1044961022799421613),(980,563017029805252677),(981,140204444410049),(982,131400163369054),(983,17181450424),(984,4990047236500343923830607028346962),(985,563000534983155748),(986,139103590424764),(1023,314473646016437503046470606892),(1032,463924093772251215),(1033,1099005318041018564),(1034,46732801212438),(1035,69827377741886),(1036,9298194966416557285481),(1037,68726255427661),(1039,140202833780929),(1040,1148536666665402575),(1041,563003286044123168),(1042,123710025089228),(1043,15101321420),(1044,51682885394454),(1045,117107988676740),(1046,130300517253180),(1047,563003285440168001),(1048,846776246486589580),(1049,9002984002601855647877),(1050,972894631594729605),(1051,127008962683053),(1052,12953575596),(1053,495453140528439366),(1054,76473118420327971163889852),(1055,17114800353),(1056,3689754181594427990037),(1057,30226540096645993136267342),(1058,17114587340),(1059,9445854497302006997205),(1060,17114325164),(1061,1153058408301527209),(1062,14295408774),(1063,140753461649553),(1064,127008023158934),(1065,1139547059529613432),(1066,118210855846020),(1067,38387896273771601955930159),(1068,8302007727800557510816),(1069,122060287959175),(1070,3837314625581896466439),(1071,1148545463832289456),(1072,292768064733552672),(1073,9408839381174900383916),(1074,9445881511202250129584),(1075,990910679573176468),(1076,1148544913472233662),(1077,1153045214430691488),(1078,1153060608197492924),(1079,1144037465621446861),(1080,3320765255823988736044),(1082,1112516666678870180),(1083,8322211925),(1084,140754468692149),(1085,567014321389071048804407877652),(1086,105007722922016),(1087,69215615403939337012256821),(1088,14832804046),(1089,1121523315976626344),(1090,105015844151461),(1091,1153060607593390268),(1092,140754468577468),(1093,1108004270019068039),(1094,118761551667347),(1096,101553347880813606199631905),(1099,47834460618772),(1100,69825498669118),(1101,1139534415481462938),(1102,77380587521269540660576461),(1103,46733808001044),(1104,2662693),(1105,1144045712428294318),(1106,9445804950007913750725),(1108,869295894495019144),(1110,16711884896),(1111,118761551667348),(1112,1121531562716471480),(1113,69827377725500),(1114,572025878327337013),(1115,1044961022799683748),(1118,1044953875101622408),(1121,572010484829143110),(1122,1139547610493419735),(1123,4095636601008770613294),(1124,1148554810553598168),(1127,3837386691973973352455),(1128,139100905971886),(1130,3689754181594427990020),(1131,554002134774620196),(1132,572010484829167686),(1133,16980336855),(1134,121502545199169),(1135,463926291520200745),(1136,130300517498972),(1138,3837377660034230853670),(1140,414377898519330836),(1141,563000536660975669),(1142,9445881521099734106327),(1143,572010485164728352),(1145,963839046244278325),(1147,563003286044188737),(1148,30225285519868054475153412),(1149,101716705206406),(1150,1153052362061512877),(1151,1153058409375523029),(1152,77380550686333686760734924),(1153,140204578291884),(1154,16712114228),(1158,1108005919353659542),(1159,1153027619828400288),(1161,69827377856604),(1162,53330676187144),(1163,67626139820052),(1165,4021840609816753848364),(1167,53329065590801),(1169,563009333223923732),(1170,68726725247027),(1171,1319609671501783044),(1172,12685058222),(1173,563000536661000252),(1176,1139538264443338916),(1177,382843355278901268),(1178,9002839869819446468756),(1179,46732801359908),(1180,15101305038),(1181,136904298971296),(1186,1008875041712513077),(1187,108308070047826),(1188,1148553160883396798),(1189,1819489987478298665),(1190,47834460635158),(1191,17249050720),(1194,46733271146532),(1196,1099008066954502340),(1197,1153058410180960481),(1198,1013430876867526816),(1202,1153052362061488304),(1205,9003051565391419875492),(1206,722987208486467894123423760388),(1207,936844940499099784),(1208,9445602261634590810272),(1212,38387490413869084560539692),(1213,16711950520),(1215,105565532782645),(1216,1153027620096901280),(1217,9445746394416664912032),(1218,1121523316177961144),(1220,572010484829167637),(1223,990895284665188500),(1224,1153060609606852796),(1225,486445391383175204),(1226,9076843046387410083975),(1228,1153061709118496990),(1229,563009333223759925),(1230,936845490254913671),(1233,544992186539229222),(1234,468430992873914404),(1235,1040455223477338247),(1237,12953329760),(1240,69827377872958),(1241,69827377356839),(1242,1153061707843354796),(1243,9445881518899099713708),(1244,9002857885867424759941),(1245,1153045214430691536),(1246,4612172464368527310884),(1247,3136320334185749331972),(1248,382843355748802580),(1249,1153045214430691535),(1252,140204712566957),(1253,99515802632324),(1254,140199880671404),(1258,9445602264933327085728),(1259,387322213545590788),(1260,9445795942808659026095),(1261,12953329680),(1262,68726724984883),(1263,572010485097603104),(1264,572024229395554336),(1265,436900846203306001),(1267,12953575550),(1270,1819489987679658030),(1271,4575067281746565644332),(1272,119861197504711),(1273,140204712845505),(1274,114361021644945),(1276,122602056712224),(1277,37782953708079374922121269),(1278,14967038078),(1279,141295700901952),(1280,1783478785128718412),(1281,9003002018649834406069),(1282,122609976590540),(1283,14967038156),(1284,936845490254913669),(1285,563003285440167968),(1287,35736879530001),(1289,1148524020469465248),(1290,9408947493957323702462),(1294,50583642480708),(1296,563017029805285453),(1297,12953534641),(1298,8043753311868067922052),(1299,68725651243067),(1300,9408965508355497582782),(1301,1153027620231151761),(1302,140203236368577),(1303,127008492937429),(1304,69827176046639),(1307,9999482888),(1308,405368501919383568),(1309,9445602263833278513312),(1314,2361444477154332344336),(1316,1842020078497988625),(1317,1148538315932745878),(1318,67623992074276),(1319,3099395315889243996164),(1320,3099395315889445421062),(1323,8560329700476840444040),(1324,906210194384796718875747663942),(1325,1040450275608494216),(1326,1786065),(1327,130857387729111),(1328,1153060607459180732),(1331,1153058409308528856),(1332,46731995906053),(1333,563007134804615245),(1335,136351858360373),(1338,68725651284027),(1339,1139538264174731440),(1340,3837386691975785865248),(1342,37783433341444639225978962),(1343,1135029716073300092),(1344,9445881511203122577584),(1345,486445941273698372),(1346,53332488609824),(1352,1148554809681100897),(1354,633902378211985201893505482950),(1355,1044943978355630216),(1356,4575080795294830805029),(1357,53329065574417),(1359,1824027674583752780),(1360,123709488275664),(1361,140203236540631),(1362,468430992873545735),(1363,76473118393303624419164336),(1364,14942434723934132338750),(1365,1783495277937418316),(1366,1121517267924459668),(1367,563003286044188704),(1369,436895898266763281),(1370,138544975421525),(1371,118211795656837),(1373,1108004270019068111),(1374,1044953874094497927),(1375,69827377872990),(1377,118207634522244),(1378,4021863141561068068946),(1380,70126110225840185393381574),(1382,4021840609817492029444),(1383,269901155104287026273338302525),(1384,4021863141561068118101),(1385,468430992672694351),(1386,117270416639039205540323372),(1387,9408902454662783434928),(1388,35738154803217),(1390,1148538315999994054),(1391,55531511914501),(1392,563017030878896181),(1393,1153045214162182304),(1395,122601385640006),(1399,136351857418281),(1401,423386198426525717),(1403,7674638263316085088392),(1408,125908847091925),(1409,9187586568371679453368),(1411,1153051262549622929),(1412,1153051262550024368),(1413,12147925126),(1414,563003285842878496),(1415,563000535318634528),(1416,1153045214564909216),(1417,1153045214564901024),(1420,140752589611168),(1422,15101255873),(1424,9003002018649834406021),(1425,9187469459386929922181),(1428,1153045214564942039),(1429,120960776315013),(1431,1148545463832297679),(1432,1071984270166999255),(1433,1153061707440578750),(1438,1031443076219551892),(1441,1062977070777933988),(1443,140204444647640),(1446,436884902143926289),(1448,9445854497302812336344),(1449,123709689569484),(1451,999917878962151559),(1452,1121530463204942039),(1453,9076770979996205637767),(1455,139102651064525),(1456,1044953874698895496),(1457,15101255815),(1458,1153061707440644256),(1463,9003002018649833898131),(1464,9445804952206936891567),(1467,1153061706366836926),(1468,1071984270166909094),(1469,1013431976446263501),(1470,9224385468831423414426),(1471,1121523316177952936),(1472,563003285440045109),(1474,140204712960181),(1475,1153061707910340784),(1477,140204712845487),(1478,1062977070777794597),(1480,70126147096801536703266948),(1482,140204712960220),(1484,9335178535360133562461),(1488,140199880695953),(1491,906210194384828244073138995238),(1494,1035953266741813289),(1495,88859885128367218314510342),(1497,139104060408001),(1499,563003285440069692),(1501,563017029805056045),(1502,563000534513369133),(1504,9187577547977010069652),(1505,53332622835729),(1509,140203236565207),(1510,9445881522748867059900),(1512,9408961009155393257656),(1513,572025879535558743),(1514,563003285574426644),(1517,1031445275242807444),(1518,563003285440184340),(1520,9261364524271848161428),(1524,114905475432480),(1525,53330676514864),(1526,4612122914324513988628),(1527,1144045712428376238),(1530,16980222145),(1531,544996034964398118),(1534,1837521980522930254),(1537,468430988847120391),(1538,9445795942808658747537),(1540,2990417),(1542,1153045214564942037),(1543,3099395315890183536646),(1545,15101239489),(1550,563017029469773901),(1552,1153045214564819104),(1553,9445881507354093674656),(1558,1022438075987951764),(1559,16712130662),(1560,126459139006569),(1566,2140029502325107515398),(1570,454892702778335252),(1573,1648378493358686257),(1574,3726656680787848798228),(1579,1099008066820260036),(1582,53330676531248),(1583,105009870544944),(1584,468429893160902701),(1585,562985691710398512),(1586,1842007985816510510),(1590,68726725238869),(1593,69827377856572),(1595,2576175538225075449395465706487852),(1596,454896551270432809),(1597,572010485164728400),(1598,50583374045252),(1599,46733808074805),(1601,572024229798355023),(1603,68725584339012),(1607,4464575992130506661895),(1609,3837377684774584492037),(1610,247615211824333214722377809924),(1611,1842033274382549031),(1615,224855966539780),(1616,68726724976693),(1618,1819524072808636460),(1621,554003234286264358),(1623,468430992672546863),(1625,47831507435527),(1631,15089900570890291265540),(1633,14905261974123822055442),(1635,441403896880578610),(1636,572025878461669447),(1637,572025877991931983),(1638,123710025187532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c60e801905e5 0x60c1fe87c50c12 0x1cec00087a3016a 0x5bc295875b0e1e) (w 0xc2c27e800509a2 0xdbc29e41838516 0x21041ee428b8abe 0x8ac44b430b87b6)) (q (w 0x31b42a989588683 0x14843d8817f0b6e 0x332c26784fd000a 0xafc4ac436f8776) (w 0x5e215fc5b710ea 0x7440ad86df0366 0x31cc1aa851904ce 0x1eda0adc5530b1a))) (q (q (w 0x6fc2b789b1194a 0x56c27a8155035e 0x1cac29585b5057e 0x1c8c00680190026) (w 0x1bcc46a84390eb2 0xc2c37683470e4a 0xbac1b7846f08f6 0xec400285210682)) (q (w 0x60c26784fd09a2 0xeec6658609183a 0xc2c21c8238801b 0x56e1dd846f08f6) (w 0x5fc1b7843f128d 0x3074665800d02b6 0x13441d883bb0c12 0x3600087c509fa)))) (q (q (q (w 0x124c021c3150085 0x204a0bcc3b10afa 0x122416241bf85ee 0xb161d882bf88a6) (w 0xc04c88d5112d 0x1654133817a8683 0x1db42da83410dae 0x1bc437786f30e46)) (q (w 0x109427e87b70e4a 0xeec3048c1d1996 0xec4212817f02b6 0x332c3048c1d09fa) (w 0x15f4021417b8776 0x14840bf846f069e 0x307427e83b1000a 0x10e1dd8ccb0c12))) (q (q (w 0x1ae463681bd0391 0x21dc665817b0086 0x3411b85e7037e 0x60c27e84d10776) (w 0x31b45678a1c801b 0xeec1a1843f0d72 0x14840bc834e8087 0xa2a0bcc183000a)) (q (w 0xbdc0df85e708c6 0x5e60c183b102f2 0x5ee336861909f1 0x3600681790f8e) (w 0x18ac163826312f1 0x42415781ef1362 0x1652084c6090216 0x13fc4d885b50682))))) (q (q (q (q (w 0x424065894d0a02 0x3cc11c87b710fe 0xec400284890242 0x332c37987c109a2) (w 0x182460e84250776 0x1f1c00087c508a6 0x19b41624109801a 0x10bc56a41098212)) (q (w 0x2742b986ed12f2 0x21ec3db409d8de6 0x53410f822b0f46 0x19b43e3410b8a7a) (w 0x42443287c682f3 0x5e400285210572 0x44c43e865a8307 0xd3c3bf85810922))) (q (q (w 0x42c08487c70f6e 0x60c0f9821f0442 0x42e3c8817910ee 0x2b620bcc221056d) (w 0x2743ff41838506 0xd3c0bc877f0306 0x1e8c090814d0a7a 0x332c08483b110fe)) (q (w 0x13440218609183a 0x12ca04ec8770776 0x1a0c10f815b0f5a 0x2743e041098762) (w 0x343c881090f6e 0x332c3048c1d09a2 0x27608583bb10ee 0x274084c5270f81)))) (q (q (q (w 0x12006c00d000a 0x1ea04ec00d1862 0x148444b80e105d6 0x1ee4a68307000a) (w 0x10fc6368ad10085 0x155c6524043800a 0x42e304865115c2 0xc2c0bccac51225)) (q (w 0x2004294879e8393 0x8ae452890083df 0x159c09582a11475 0x26c43e2412b8b4e) (w 0x15b20e1c1c3055e 0x3400081c30256 0xec400285210b4e 0x12cc2b7811f013a))) (q (q (w 0x5e2095c683043e 0x11bc0ad82390872 0x18246658c1d02fe 0x1409581ef0086) (w 0x341d883bb0002 0x1b6a095c09d09fa 0x18246398ae104f6 0x6e44aa8cc282b7)) (q (w 0x56c3138559036a 0x1c8c3b085b50682 0x1f3c36186ed0de6 0x332c3048c1d0392) (w 0x56e00283bb0086 0x330c04c809f00f5 0xb64088807280f7 0x10bc625802d03a2)))))) (q (q (q (q (q (w 0x26c4054862304ee 0x1db465288970b52 0x1bcc26a84d709a6 0x13f42da83470dde) (w 0x5e421c881b1996 0x18240af80050776 0x1ec62589b080e7 0x1bcc3b6810b194a)) (q (w 0xeec66580430dde 0x1cc304815f1036 0x206c27e8ccb02fe 0xec43db83bb0086) (w 0x43e2812b013a 0x1cc0ad880080e7 0x13f400680010256 0x78428c400d813a))) (q (q (w 0x1ce2f885c91206 0x15ec336877903b6 0x2741d880050a42 0x1f1a03dc00d0f8e) (w 0x19b447e400d801a 0x27403d800d0af6 0x3600285210762 0x1dd41a3847b0205)) (q (w 0x109c316407b8a0e 0x43ee40998c16 0x1f2400687ca813b 0xbfc27b409f8fa6) (w 0x1bc080410b8a62 0x1be15e88390522 0x1f7a095c0bd16dd 0x13020adc001001e)))) (q (q (q (w 0x10742328389104a 0x1f7c0ad88050cea 0x2d4a0bcc7eb0002 0xd940bc84bb0732) (w 0x56c402841d0cea 0x26ec3f580010fbe 0x201420e84650cea 0x1fac00087df02b6)) (q (w 0x5fe245875c82f3 0x11941d681fd069d 0x1194261817911b6 0x5e4090848f0cf2) (w 0x70e1bc8cc882f3 0x7261bb8375157d 0x2d620e8c4890da9 0xd9c56441db8a96))) (q (q (w 0x3cc5be41e1866a 0x7be08a878a81e7 0x7f630c849b0cb1 0xcda11cc66f1501) (w 0xe0c072426394ba 0x176c5a3428b81be 0x7341b6856c8543 0x155c6308c72839b)) (q (w 0xaf623b81de856f 0x3032162cc970ee9 0x1c5c17842c78cda 0x1c45288c0f0516) (w 0xc2e3c7834e85e3 0xd3a19bc1211305 0xafc1a0c33715c6 0xd962dc865486ab))))) (q (q (q (q (w 0x173c5c8801f116d 0xdb62218c7c86cf 0xdbe2ec85411191 0x31b21bbc5611809) (w 0xde63b483470ab2 0x182448981730c59 0x22cc27d8c7282e7 0xee4573865e8707)) (q (w 0x16fc32143898b96 0xf6e09084be8733 0x12c21f3c6310971 0x26721fec4451442) (w 0x2602213c223076a 0xa6c368442f854a 0xa6e26785b90c3a 0x27521edc49507b5))) (q (q (w 0x7042d1443f8d02 0x12442c083a50cb6 0x26442288461069e 0x22e309808b0aba) (w 0x1ea20e0c29f0f45 0xd6c178429f86b2 0x2272178c4e909ce 0x3c04e44878cf2)) (q (w 0x12462ed8bc0813b 0x1a044b88839087d 0x2d4212ac7a304aa 0x30c419443f8bb2) (w 0x12ce17588de8927 0x22a430b81e90389 0xba413887930666 0x96410f884b05ce)))) (q (q (q (w 0x243a0e2c54b0d02 0x2d45f642e78d02 0x1a042bf82e68667 0x45ea87c485cf) (w 0x14fc3e244bb816a 0x130e3dc88f30983 0x2cf445b80250c49 0x1efc20f854b05f6)) (q (w 0x1a0439e85c30b8a 0x12cc1f744d3846e 0x11dc4148c450152 0x1dfc05c8b0687df) (w 0x264c1788553022a 0x33409a84cb0a4a 0x107c2ed83d307de 0x1cf43e384d30b8a))) (q (q (w 0x130c2a586810cd6 0x1cf46178255038a 0x1e4412a84c30d02 0xeba178c7bb038a) (w 0x2fba1d7c5bf0b72 0xb742cf85a703e2 0xb9454d80b883e3 0x9dc314855303e2)) (q (w 0x2d42218609021e 0x2e632387b90f8a 0x1ddc05c87ab0f8d 0x17ec2dd888311fe) (w 0x17bc2a586810832 0x84a05cc1c505ce 0x23840f842138942 0x18241998277075e))))))) (q (q (q (q (q (q (w 0x1e7c22182130f42 0x16ec44180b90f2a 0x1ddc47f85fb0b72 0xb9c17885ef0832) (w 0x1a0412a854b038a 0x131c21983408173 0x71645683b11276 0x47c05c86810f7a)) (q (w 0x3ce24480f28173 0x186424b80f510a9 0x7c613e8a2681eb 0xfaa109c35b1599) (w 0x95621c8627073e 0xcd216ec45b10cd 0x2a1426c42e5862e 0xd1c50089e285cf))) (q (q (w 0xcce1b5856c85e3 0xd0629b83190041 0x23a210cc2190f1d 0xbac5c6436b816a) (w 0x15b21f7c553073f 0x12145944433834e 0xb7620d82dc88b7 0x12163f5800d0fbd)) (q (w 0xad2244c2a51455 0x6e412142b58e02 0x130e1428c73092f 0x8345118291131d) (w 0x26245ea420d823e 0xe7460485588523 0x10e45ed435786ae 0x56e0ad87ea898f)))) (q (q (q (w 0x1fa2269c6150fcd 0x111463b409d813a 0xad634882b489ab 0x89226bc4190f75) (w 0xc04096829b0792 0x16342be87b909e6 0x1ef414080a51702 0x1edc339867f0f8a)) (q (w 0x17b412b82590f46 0x299c29784cf0bb2 0x2f4c3e34225930a 0x1ef4052856f0cd2) (w 0x1eec533852f099e 0x2dfc533867f0f8a 0x2965338673044a 0x89620f84190a7d))) (q (q (w 0x10840524259814a 0x133c2c4429b8f7a 0x1adc3e3829b0a5e 0x29426b82590f8a) (w 0x96613c8644814b 0x5de2fe89ed02ed 0xf441a7429b83ca 0xf462d68ae08603)) (q (w 0x26f438580a904a9 0xf4411f4255826a 0x119c21c873687a3 0x1e00387a288cf) (w 0x1e8c47584391375 0x2e43e285dd0f6e 0xec4198842112b6 0x14d433f88470f72))))) (q (q (q (q (w 0x119a198c5ed0f7a 0xf456144d78502 0xf3c4ca800a89d3 0xd0427484090b9e) (w 0x17b424c8a5d14b6 0x1eec20c83190a6a 0x29740c58a5a8683 0x173c1e681ed046a)) (q (w 0x101413684030c02 0x1eec20c83190682 0x1ee20f6c5350bda 0xc5446c834f05ea) (w 0x8d619f833d060e 0xe540c5803f03d5 0xbd41a7857d0dea 0xbac1b687b91162))) (q (q (w 0x297411a85ed066a 0xcc40f68a910f8e 0x23741f541eb8a6a 0x74415434188ee) (w 0xc9c46c87b90682 0x8d40f583070082 0x1f1c05c87b70a6a 0x297419881ed1522)) (q (w 0x107c47b87b88083 0x7ae23b80b90f6e 0xc1c564839718f5 0xc9e3dc844311b2) (w 0x5a419e85930a35 0x31418e825b00c2 0x124c09584910016 0x22c42ed80b908ae)))) (q (q (q (w 0xf242f6873d0a6a 0x1041a5832704b7 0x14d454887c703d6 0x1060f68331014a) (w 0x16820f5c41f04b5 0x62c47d816b0866 0x15f437a8235007e 0x21bc0f584a514ba)) (q (w 0x1cf420f86690f8e 0x14d405285ed1162 0xfd43108331094e 0x1eda052c04103da) (w 0x11bc19880b911ee 0x10605287b90082 0x1043e28225052d 0x1164236834e8083))) (q (q (w 0x62e5c08006814b 0x4920f5c4bb0ff5 0x72c2b6412588ca 0x7b6238837a8397) (w 0xcec28d83610679 0x8d61e4876a844b 0x89212dc8d715c1 0x1f2a01ec03d008e)) (q (w 0x1e8a023c7c90002 0x8cc18042259252 0x95e12b87a2852f 0x79c0d3856d1611) (w 0xec456489011146 0xf3c06984068603 0xc9e2358b2a81a7 0x1e8a146c28d0f45)))))) (q (q (q (q (q (w 0x11d4258429d853a 0x168c30388e08663 0x26e43d143418caa 0xd862dc8be08697) (w 0xf821bdc53716f1 0x88c4fa43eb89c6 0x16bc26e89368447 0x217a204c0b50b62)) (q (w 0x3143d144338a6e 0x11661d68486818b 0x11b62c18b710cad 0x43a128c4a104a1) (w 0x8c43d1410f8502 0xa8620f82a08463 0xa8a243c43d0969 0x142446142a38cf6))) (q (q (w 0x3b6076869a8923 0xb6c57081b11499 0x1ba0d8c27f0e92 0x20e410b8091020a) (w 0x24615387a280df 0x1e8a082c1450f45 0x9343d141458492 0x53e0a787a2842f)) (q (w 0x1e8a124c24b0f45 0x91c3d1424b849e 0x93641887a2848f 0x1e8a064c2370191) (w 0x2ec3d140c18182 0x2fe05f87a28177 0x1e8a122c2450f45 0x17a43d1424f8bc6)))) (q (q (q (w 0x124e2f387a2854f 0x1e8a129c2530f45 0x8bc3d1414b8296 0xa5614a87a2845f) (w 0x1e8a0a6c14d0f45 0x54c3d1415182a2 0x55611b815482a7 0x1e8a0acc23702b1)) (q (w 0x24d43d142ab8556 0x137646887a2894b 0x1e8a053c0a70f45 0x20d43d144e99392) (w 0x13ee34387a289f3 0x1e8a27fcb0b0f45 0x8dc5c84501970a 0x142655b87a28a0f))) (q (q (w 0x1e8a28ccba10f45 0x21e43d1401b8036 0x14be37587a28a57 0x1e8a299c2370a65) (w 0x3ac3d1453590c6 0x46e08d87a281d7 0x1e8a2b3c9cd0f45 0x272c3d144ad895a)) (q (w 0xcbe19787a28adb 0x1e8a2bec2370ced 0x1c243d145518aa2 0x26e04d87a28aff) (w 0x1e8a0f1c1e30f45 0x1be43d145898c66 0x8e11b80228b2b 0x1e8a2b4c5690f45))))) (q (q (q (q (w 0x1e9c3d1402b8056 0x8de11b83668b3f 0x1e8a1b3c3730f45 0x4449943739406) (w 0x1043ef45a38026 0x133c08545a98fc2 0x133c298857d0217 0x1d8c121453192d6)) (q (w 0x2c409940b7816e 0x16a400087ea8267 0x16fe20a8a568afb 0xa5611782950495) (w 0x20822e5cb2b1055 0x2a822ecc3c70822 0x11844f845dd8762 0x484610445188a2))) (q (q (w 0x7060e087b48bc7 0xfd42f3c00f0a7d 0x157c62b45e98f8a 0x1bfc3b442f785ee) (w 0x7922afc55b0512 0xd7c2ac45ed9806 0xa043168ae10ab3 0x18064f088708bf7)) (q (w 0x15262a4814d09e9 0xd0e1a18acd18d9 0x10ba30ac5430e7d 0xf645db442f8cf6) (w 0xf66221810f0502 0x156230bc64b0fd1 0x6843818ca1026a 0x1e141cb8bc28ab3)))) (q (q (q (w 0x16962a7884f0b4a 0x864012821f02a9 0x8662a1853d0572 0x19400e82371679) (w 0x19bc10c401d85f6 0x1845b0834e8433 0xf24283800b05ee 0xfa4181812b0b9e)) (q (w 0x8de2a182fb0bca 0x141c00583a10715 0x150c17d83cb069e 0xd3c1d082e48607) (w 0xc0c4158b3c85cb 0x8dc234845705ca 0x18521c5c2fb0a86 0x8dc22b838b003a))) (q (q (w 0x2a00ec54305f6 0x8d42e782e50afe 0x179406288af167a 0xbec00e85950a86) (w 0xb941d48162803b 0x4dc63d878c846f 0x12e408a8785069e 0x3142b442e58822)) (q (w 0x1d5a1c5c2fb069e 0x320c15e84c30e0e 0x2f6c3c680a90c12 0x10941e48445026e) (w 0x1e241a7878b02e2 0xe2c25581150f0a 0xb943c884110872 0xe5c1da83a90742)))))))) (q (q (q (q (q (q (q (w 0x11dc3c64507803a 0x4dc2898a9b0f0a 0xf245ed80a9096e 0xed417285070872) (w 0x10441cb83a90742 0xe841d4834f003a 0x45451b8bda85cb 0x1e142e7805908aa)) (q (w 0x3c2788797069e 0xbec2f282e50aba 0xed400e84110a86 0x552172c3a10752) (w 0x10e45ed838b004a 0x1f1428b85c51226 0x1f1c2a9855d0b1e 0x194c3558959106e))) (q (q (w 0xbec2f282e5099e 0xca41d083a90a86 0xba43db4025803a 0x18246398ae104ee) (w 0xb9623b87ba82ab 0x1f140aa8111096e 0x163c2cb851b030a 0x1f1c2a9855d0b32)) (q (w 0x46c32986ab12b2 0x10442a182fb0bca 0x9400e8329072e 0x169466587068237) (w 0x2a412085b305ca 0x10e4222843d17b6 0x74208891318e6 0x154c012814d025a)))) (q (q (q (w 0x5562cb858f0b32 0x2a43c484c309a9 0x10e425b8c2d022a 0xb9663d847717a6) (w 0x1e1408a89f90ccd 0xd3c2e4870305ca 0x150c2f2815509e2 0xea41da83970822)) (q (w 0x7408d82fb0742 0x46e012814d025a 0xd3a0aac483096d 0x2a426342e5826e) (w 0xea417242e98f66 0x46e08d87c70742 0x199a174c2e90485 0x17241a7815508de))) (q (q (w 0xe5c2a1811b116e 0x46e1d083a9076a 0x7bc00781150f09 0x152406c84f082ab) (w 0xbec2f2855d0df6 0x4dc40740d98a86 0x3643f7834f08ee 0xe5c25c84b70872)) (q (w 0x55401283a10752 0x7420883b50236 0x3661e4834e804b 0xe8406c80250f79) (w 0x9600e841b0752 0x46e00e841b0f79 0x55610f866f0571 0x6b20f7c28105d1))))) (q (q (q (q (w 0x128c1ca861f00fe 0x54427a407f8b02 0x170c50a42b98ac2 0xf2418142e98946) (w 0xca641684f48607 0x16842b78bd30f75 0x1f1410f89130aa6 0x7420885430f8e)) (q (w 0x1c9a1c5c11b004a 0xe2c3378155170e 0x55610f84390a86 0x150c0aa855d0331) (w 0x7bc3db4155804a 0x13d409681998f8a 0x11ac17d83e30a86 0x1eda0f7c01d02aa))) (q (q (w 0x7bc2a987c51336 0x55621c815508d6 0x21241a785810cbd 0x244c3e38457108a) (w 0x154c2b084390f8a 0x1bec45b84f50b92 0x150c17d88750a7a 0x18241fe870683df)) (q (w 0x39c3e382e308ee 0x9dc07e866f06e2 0x1ecc08f87af069e 0x1f140cc846908ae) (w 0x8c3dd8a6f001e 0x10440aa81ef025a 0xf8c21c811b083e 0x1f12011c01d07ca)))) (q (q (q (w 0x1f1c007847704d6 0x10e408d84110f76 0x982073c023003a 0x9dc1258249029a) (w 0x11d423885350c62 0x212425a84b908de 0x159a07ec7b7022e 0x150c15c815581ba)) (q (w 0x21120ccc66f05f6 0x1f1407e819908d2 0xf9420887bb0052 0x7420f811b0872) (w 0x150c01182b90bca 0x2f4a011c0e705f6 0x13c3e3817d0922 0x1f0419c807f0a4e))) (q (q (w 0x53438683170f22 0xf2c06c800b025a 0xbdc2bf85c50772 0x3146168bdb116e) (w 0x150c17d85e50572 0x3c3e28023004a 0x46c00e84110f76 0x1f1c42483888053)) (q (w 0xce4183838f1186 0x3641818561003e 0x13c417b85c50772 0x17946168bdb116e) (w 0x8c012854305f6 0x46c00e84110f76 0x864422401f8052 0x20e40228435021a)))))) (q (q (q (q (q (w 0x32c02781490672 0x2a6c06f80e50f22 0x47c213877f022a 0x2f4307800b0f6e) (w 0xa400f80a90186 0xbec3dd800f0f8a 0x7420d84110a86 0x1f0a00fc11b004a)) (q (w 0x7600e801f083e 0x7e31b89d909b9 0xf42011c5850b41 0x1c414340258502) (w 0x19f41a740298516 0x3f63368b3281cf 0x92a03dc35d00f5 0x1b84300410d82a2))) (q (q (w 0xb6c222843d036a 0x22cc5708117045a 0x20aa08dc6090502 0xf545908a0710b6) (w 0xee01d8c3c8293 0x2ca20a8c279024d 0xdaa0ccc679091e 0x24ca0c4c0b50312)) (q (w 0x13c427982eb025a 0x218416b41b5816a 0x28c40e98caa83df 0x8662b989b083a7) (w 0x145213cc5ad1779 0x92a145c3e106a6 0x27ec5db42e38d2e 0xbee22182811336)))) (q (q (q (w 0x158c444846d0531 0x15e436443038752 0xc5e38c876d060f 0x1274331829914c1) (w 0x66214cc8db1716 0x6f4276419988ca 0xd7631383e086a7 0x20321c4c461110d)) (q (w 0x43f2800f0172 0x9421c5cb1d0fe2 0xf1414d42518be6 0x15c423e83848537) (w 0x1d1c22441c98392 0xe3e2218922870b 0x1f1a1cacab50f71 0x1eea1d4c7c51226))) (q (q (w 0x1ef41dcc7b9001a 0xf461e680f28793 0x16a1f1cc030535 0x1e42001c0d10006) (w 0xa74123419d833a 0x87e10f879087cb 0x21da0a6c14d0f21 0x2bdc2b3436d86da)) (q (w 0x1e42213c96f0a32 0x9c11b44358a9a 0x22a43c8402788aa 0x8e45bb834e846f) (w 0x195c30c808312ca 0x19bc2bd85f10582 0x2144b240838a6e 0x4d412d40858cae))))) (q (q (q (q (w 0x115613284ae84b7 0x118630985f311d9 0xb6c15881fb0dbd 0xb6e2fe8c6505ae) (w 0x1e1a1bfc37f0d59 0x2ec07f4469822e 0x10b423f40ef81de 0xe2633c838881ff)) (q (w 0x121a23ec5e70f75 0x9dc171447f8132 0x1e42241c443176e 0x8cc07b44918a9e) (w 0x8ce24f8b5681ef 0x11a2251c15b0af9 0x19b461144698226 0xa3e1478876895f))) (q (q (w 0x21da1b9c2a706e5 0xab40e744c7955e 0x22e332808a839f 0x2a9a156c5df0a61) (w 0x10c43b44ed8bba 0x74e0eb81d28087 0x2962278c1bd0abd 0x182411645078a46)) (q (w 0xebe08f83ae845b 0x72200fc639003d 0xa4443b41c98612 0x144e05985a28523) (w 0x119a287c4cb0a1d 0x8543c8425584aa 0x51e0a38790842b 0x1e42082c1050f21)))) (q (q (q (w 0x8743c84207840e 0x14562a28790843b 0x1e4228bc5390f21 0x8843c8425384a6) (w 0x82610487908443 0x1e42033c0670f21 0x52c3c8406180c2 0x5960b287908297)) (q (w 0x1e420b3c1670f21 0x1943c8416982d2 0x6160c2879080cb 0x1e420c3c1870f21) (w 0x95c3c8418f831e 0x6560ca879084af 0x1e420cdc19b0f21 0x5bc0b54197832e))) (q (q (w 0x55e0b7815682d7 0x25fa130c16f04c1 0x53427b416f82de 0x20e41d744f78926) (w 0x12440338a96875f 0x14d62b988568a63 0x31fa0b5c1e902d5 0x2d40c484e306ba)) (q (w 0x16c431384e683d3 0x1a821aec2410486 0x5f60c0817d0d52 0x44e0898183076d) (w 0x8f416185b310b9 0x60e26182b48303 0xa6a11ec5eb17a1 0x1564226429b80e2))))))) (q (q (q (q (q (q (w 0x2ac0f2868b1296 0x1c41e287690eae 0xbc2014c2810052 0x1b8c2268203088a) (w 0x2ac398868b0d2a 0xa0423f82cd0162 0xbc613a81d5022e 0x12e41ba809907cd)) (q (w 0x1b3c48986048133 0x1ccc345844c876f 0x16cc02443e78a1e 0xf7c1ac82f28093) (w 0x11fe1d885be889b 0x110421d8a790e71 0x14e6265811705ce 0x7922a2c2a70495))) (q (q (w 0x101a2a4c7050cc2 0xb82192c40d064a 0x8540ce42e184a6 0x85410481ac880f) (w 0x153e221899a8a9b 0x5fa2afc67f1625 0x3141f2417f882e 0x8fc00a814087cb)) (q (w 0x1a4413e82270e06 0x1b9452740158d7e 0xe407045698a52 0x220459540338066) (w 0x2b7422b80f48073 0x135a07ac5d90072 0x5a428d44578a52 0x2d6c0b6431d863a)))) (q (q (q (w 0x23c0e3815882db 0x884022804b032e 0x2600483b5157a 0x49a022c52911c9) (w 0x10d4458404b84fa 0x49e21a823c811f 0x19720e3c2b30431 0x193c41d8abf195e)) (q (w 0x86630484cb12f2 0x4ee2ab813b09cd 0x18d226bc47702e1 0xb0417044e7803a) (w 0xd8c236451b843e 0x158c5e6863b09ba 0xd3a127c24f0c26 0x127430988db0606))) (q (q (w 0xc0e3fc84d30be6 0xbe20a3c147032d 0x15ec18e42f994ba 0x4140ce431d8922) (w 0xfe0b2803f035a 0x14b42ae82110f69 0x59c1a8419d8b22 0x154c5d942118a2e)) (q (w 0xd461f084e50872 0x37c06584990819 0xbac298878d022a 0xf3405a840906a2) (w 0x158410a85a686a3 0x53427a43cd8a2a 0x160410744098a2a 0x118c229834f13e2))))) (q (q (q (q (w 0xd92107c48d1652 0xb1428343658b6e 0x1ca162c9a31076 0x15ec3bc807391fa) (w 0x11b630c834e88c7 0x65226ec0fd0cb2 0x25945a9403f807e 0x5ec28b821f0472)) (q (w 0x74466641958af6 0x8e620d8b1083a3 0x74642c81d10989 0x1eea262c5770f91) (w 0x1d92272c7b9000a 0x67a283c1410d82 0xd3a0cfc6630a2a 0xf9c109424f849e))) (q (q (w 0x321c63680ad0166 0x21242c68a288a63 0x102415c85c904a2 0x102628a84a109ee) (w 0xf82214c429198d 0x2d41b5838f07de 0x198c18143ef8886 0x5e440343038ff2)) (q (w 0x15943a1864082f3 0x226a2b0c66d093a 0x160c1a781ad04e6 0xecc24e83890ac2) (w 0x141c2fd4389897a 0x12f614687c48767 0xd3a283c1fd069d 0x18641e8407d80fa)))) (q (q (q (w 0x12740528b9487a3 0x30c41ec87c5093b 0x158629087b70f7a 0x14e42b1c92712d9) (w 0xf7c2208299100e 0x275c11483bf0cc2 0x39412f8513005e 0x2d45c08259102a)) (q (w 0xefe3db83f5022e 0x90c0f481b90425 0xa0401280b718fe 0xefc3e685330606) (w 0x110400c856283d3 0x7a21dfc3dd07be 0x22840a041e98ac2 0x111c0dc84e305e6))) (q (q (w 0x9405b82431382 0x50605a828111d6 0x83a0dcc3b112b9 0x7a60f4820f8cda) (w 0x14ce025891b0049 0x69430683b30e05 0x80c1cd85330162 0xb5c0ea80150dc6)) (q (w 0xa0408b81b117d6 0x7a60f487b8802b 0x319438e8775060d 0x132c3998a7913da) (w 0x80c39982cc8407 0x1f14017819f0fd2 0x2d45c0881501ca 0x143f387eb022e)))))) (q (q (q (q (q (w 0x110c04c419f8c8e 0x235204cc877098e 0xdb42a7881106b6 0x80e43b83bb0086) (w 0xa0443b86170f89 0x80c3dd42cd84ee 0x1fe2101c2cd016e 0x80a183c4d30282)) (q (w 0xf643fe42038a46 0x80c251880705f6 0x7a4248819f060e 0x22c0a087c4833f) (w 0x3427285230fd2 0x22e0f4819f090a 0x148402e83ef0f89 0x27c26280470f9a))) (q (q (w 0x1ee40f485f70116 0x8fc07c81a4808f 0xc3c5d7408b8096 0x12f207cc4cb0a1e) (w 0x14c43024141808e 0xdd40268b0f0516 0xe541678117155e 0x13631080050f7a)) (q (w 0x5020cfc105080d 0x1edc3e08647009a 0x2c06a8324809b 0x174c11884f70afe) (w 0x26920a0c5150ba2 0x167c03f40138026 0x292c19585cf069e 0x5c1a1407f881a)))) (q (q (q (w 0xdd4302828b190e 0x20bc557877b161e 0x1a9c06a807e802f 0xbfc05388550016) (w 0x14f4250807f8812 0x7a624885f3029a 0x10240a082eb0905 0x5062f9814d0926)) (q (w 0xb8a026c04d09c9 0x13d427982eb0ba2 0xb3e2a982038926 0x159c1a7858111f9) (w 0x125406e85e3057e 0x13433683b10922 0x29fc03f404d808e 0x191c40c814d0a7a))) (q (q (w 0x5a03fc5f30a42 0x7a431a81170886 0x321a00bc3f50c8e 0xdd430283b709be) (w 0x45c22184b5105e 0x5c268881b0c6a 0xa341fa864700fe 0x50200bc047009a)) (q (w 0x1f5402e86470d5e 0x11c14680170f9a 0xca200bc20f009a 0x1fa203fc92b05d6) (w 0x40ad85010a46 0x2abc1ba88428003 0x45c41783bb0086 0x13443de87bb0886))))) (q (q (q (q (w 0x11c00087c51862 0x63db8017009a 0xf3429e856b02a9 0x1fa41d8866d029a) (w 0x400684850a46 0x1ee4023804d002e 0x5e13b82ce8003 0xb0412881fd0615)) (q (w 0x12442f9866f170e 0xf22023c001043e 0x1ee402387bb0976 0xa74337851a808f) (w 0xefa000c001008e 0x198c230404789c2 0x2514000857b0f8a 0x21dc3dd404d8f6e))) (q (q (w 0x3745c0830681bb 0x12ec3e54141809a 0x13602681410f9a 0x1724231831f0785) (w 0x5ec336848d1332 0x23f442486568283 0x15ec2f883b108c6 0x428b804d0cda)) (q (w 0x55605a838e809b 0x13602680830001 0x15b20adc6710329 0x92a0cac2490696) (w 0x8940ca818509fe 0x2a8c0b385bb0ba2 0x42bd831d06f6 0x19400541e9809a)))) (q (q (q (w 0x17c454a41fd80c2 0x8240b3819a857f 0x15443e2419b8a2e 0x2a167c001009a) (w 0x84459781ad052e 0x53424981bf0216 0x145c2f884cf06ce 0x317c374410b863a)) (q (w 0x11bc13d851d0c0e 0x2641ba881b14fa 0x10c08b8a0b155e 0x1eec1dd810b0f7e) (w 0x7a4026800109ca 0x1ef43db82cf0886 0x93a021c0010106 0x40204cc66d020e))) (q (q (w 0x17dc04f80850222 0x73413982710cda 0x16742a683330e96 0xeb44b288fd08c6) (w 0x264085831b069e 0x145c0bd866d0282 0x13400085f10af6 0x4021815b0086)) (q (w 0x15341c340018f72 0x125430f89b5057e 0x5ec28b857b0be2 0xe7c1f040438cda) (w 0x1834288404d8482 0x244086408584fa 0x5d43e240918926 0x6940ec8045059a))))))))) (q (q (q (q (q (q (q (q (w 0x2d408b8beb04be 0xabc323830304b2 0x192c3e240998002 0x21dc0038beb04ee) (w 0xa343fc409f8002 0x21dc04c809f0fce 0x1edc4f987c48133 0x26643b80990f76)) (q (w 0x26204fcbcb0f7d 0x1f02080c7bd1702 0x1b1c0a14107813e 0xdd40d2837903b2) (w 0x2abc26882830ef6 0x2fac08b8a691416 0x191c2218a750316 0x26408083f50002))) (q (q (w 0x149c29481068133 0xd3a04cc0010132 0x252418a810785ee 0x15ec35584cf0926) (w 0x14a43e087bf0be2 0x42e00084e50a4e 0x1ef408082af0132 0x1edc4fe82688133)) (q (w 0x264080c5f30c8e 0x1eec25d810a821b 0x1f9a085c2af021a 0x1fd429380050f3a) (w 0x26408587cd0106 0xd6c48d40838002 0x110c3a98bb68133 0x110c1f5838e8217)))) (q (q (q (w 0x18642f1834e821b 0x19b42f9848d0cb2 0xabc041814381fa 0x20e041800d0f76) (w 0x1d2c219853700e5 0x1ce1d8866d0af6 0x16e42e48619020d 0x12340a08659175a)) (q (w 0x3f433680010be6 0x1cc24240fd8a42 0x1ce000852701fa 0xb6407ec1170f79) (w 0x56e08081078106 0x5ae3be829302d5 0x1eea0bac2c10fa1 0x1f120adc00502b6))) (q (q (w 0x20c16a82770712 0x56c25383c902b6 0x17cc33684dc82f7 0x22140a241bf891a) (w 0x173430d834104c2 0x12bc32a83650872 0xf441a783a50b02 0x44413b8c21037e)) (q (w 0x19b42fb82d905aa 0x12342f982c90002 0x20c0ad817b18c6 0x5160ad84a70792) (w 0x56c00281430f75 0x279c0a287b68287 0x20a1c1430c8e 0xe3423641098212))))) (q (q (q (q (w 0x21a451686ab0e96 0x5163db87bf0cde 0x14a40a2816b0f7d 0x41c0a2c1090002) (w 0xb640ba41078286 0x20c2428b650222 0x1cc000866d0a4e 0x1fa2041c1070286)) (q (w 0x1cc041814102d6 0x14842948107001a 0x2eda039c0010286 0xa04042854f0132) (w 0x13443de849d0f8a 0x403981f503f6 0x191c29787c48107 0x1d42041c08309a2))) (q (q (w 0x1d8408582d10ef6 0x29d436e868f0e6a 0x20c3de80858886 0x410081f503f6) (w 0x20e08084d100e6 0x62a04cc2990f89 0x404c87bd000a 0x20e27281010106)) (q (w 0x7d404240998212 0x21622181f70402 0x1eec0008529013d 0x266041809910ee) (w 0x1cc04185290109 0x20c0a280990002 0xee410780018f7a 0xa2000c7b90002)))) (q (q (q (w 0x45c5f5842b03ea 0x1ce09a81808053 0x27c2041c0d50641 0xe407a8855111a) (w 0x104420185d90822 0x21600083c70be6 0x2660d0859b1941 0x2b5a042c4a10109)) (q (w 0x172c196409f8a2e 0xcec19a803d06c6 0xbd4208831910a2 0x25403e8092807b) (w 0x19ec244407d823a 0x2540c6807c8127 0x1a7c32240d58442 0x63c0e7883881eb))) (q (q (w 0x236c217809301aa 0x11541374093843a 0x13bc63c891a8203 0x8fc54c8240820f) (w 0x42e02581828213 0x1f0a06ac11d01a9 0x17341cc41418eee 0x5160eb86ac8287)) (q (w 0x5262088b5f0291 0x3ea0adc4351189 0xf1c20c85ef017a 0x10641e38aad1646) (w 0x1f0c21c84430f72 0xfa207dc1410f8a 0x15740da41418966 0x20f20b5c4cf0a5a)))))) (q (q (q (q (q (w 0x19fc22d41758a6e 0xd3c1d6833682f7 0x5ee0bf867f02f6 0x1ef20bfc419087d) (w 0x10e40bd418181f6 0x6e20bdc181082e 0x1fdc0c0c4390242 0xd3a07dc17b01f6)) (q (w 0x19e422c83f10756 0x47c41c864882f7 0x17bc0bf41838546 0x17841e3814882ff) (w 0x3c403680c88293 0xb7c0d580f70252 0x1b608f82a50246 0xa8c15283af0305))) (q (q (w 0x3c603281468193 0x3de13e82850db1 0xbf41a6831304c5 0x52201cc03900ca) (w 0x4cc109406588d6 0xf741f086290b66 0x48e05a8917016a 0xfc453b89f109d9)) (q (w 0x782094c4150cf2 0x8cc005413388a2 0x1fec45a87c4828f 0x1ee44a287c48293) (w 0x56c5ac81488307 0x52621a84130bb6 0x56e3e180b90f6d 0x152c2f7816f1161)))) (q (q (q (w 0x1ddc3e2418b8172 0x2204556418d821e 0x17bc55d818d0152 0xbe20c6c3c70832) (w 0x39400589f1009e 0x243442d80d3080a 0x37c25a80cb08de 0x152c2f787e3016a)) (q (w 0x63e3bb81170832 0x63c5c088b50fc9 0x23ac3dc418d831a 0x1ddc0c687c50292) (w 0x63e47587da8293 0x62c0c7816f12f5 0x56c0a4818d0f8a 0x1f0c05c877701f6))) (q (q (w 0x2c10a80f081f7 0x17fc069816d02de 0x10412884a10816 0x19a430180b90bde) (w 0x2d1c2de85b90a96 0x34e3e180fb0832 0x11ec40b81df0569 0x3ee1d883da81e3)) (q (w 0x1a0c1d8841b03a1 0x5b608a83808293 0x44a0c5c1350a65 0x636140805503ca) (w 0x63e16b8ad91949 0xb740908827097d 0x220410641a18762 0x7c20d5ca130d66))))) (q (q (q (q (w 0xbbc1a741bf887a 0x7460f587e4839f 0x111425581dd0ba9 0x78611d89bc83af) (w 0x1fa20f2c0d30f75 0x17ac39e41e9803a 0x10841d8835483d7 0x5640cb41f58242)) (q (w 0x2c0d3820902ca 0xc9c21182bb03fa 0x107c39e85c1003a 0x1ee43e287c3086a) (w 0x5760ae818c82b3 0x24054877f01ca 0x7f400583ed005a 0x1cf4595812b0b8a))) (q (q (w 0x23bc21c841f003a 0x176c08b81e5086a 0x1f1a0b2c15b0f86 0x1ee40ac816503d6) (w 0x39a0acc7c30f7a 0x117c09080f31386 0x10d442385c10b8a 0x5643dc87c3083a)) (q (w 0x56c4a2887681cf 0x22b443540f383ca 0x1f0c47584390242 0x56c0f288771702) (w 0x2452073c0e701e6 0xdc406c415982ba 0x2a414383ed068e 0xb4004877f02b2)))) (q (q (q (w 0x4ac0fe800b117a 0x111420f801d1656 0x11dc47784870872 0x10d43dc87bd0bb6) (w 0x19cc33f87c501e6 0x56c3e181e501ce 0x39c33f815b01fa 0x39c33487c70f86)) (q (w 0x1043e040098f86 0x82c1f140d98f86 0x1efc09a852501cf 0x11dc26387b9003a) (w 0x56c06c81e5022e 0x25ec3de40d98012 0x56c164816f01b2 0x8f206cc7c30012))) (q (q (w 0x3642ed87c70a96 0x243e180b902de 0x34c29f818281b3 0x5bc4bd80d902b6) (w 0x2600487c30172 0x12c2069c22d0ead 0xc8a06cc4b51122 0x1f02079c33502c6)) (q (w 0x23e412140fd8bea 0xec286412b8c8a 0x277411f403b8a16 0x205c1bf89b082b3) (w 0xe4c3b3415b856a 0x576650855906be 0x58e40480850fd5 0x1eec0b2c0850f8d))))))) (q (q (q (q (q (q (w 0x5ae2ef816a82df 0x60e40780850fdd 0x1b9a0bcc1790fe9 0x155c639418d8e42) (w 0x2aac0814197850a 0x1a0c3d741038ede 0x130c025815a834f 0x7ae08d87bc83cb)) (q (w 0x7de3eb80850f95 0x7ee3f380850ff5 0x2440480fb0909 0x1edc33787ae841b) (w 0x83e00485f715de 0x5ea10ac06b0f89 0x2620bdc40f08ba 0x32840f8843d031a))) (q (q (w 0x3fa04cc2270e06 0x26c440b87450ae2 0x317207fc2b50dba 0xd3a0c6c1d30566) (w 0x11f43e2421d8722 0xa1424b81588477 0x67633d819c82b3 0x2451889b30089)) (q (w 0x297c3df40458c12 0x37a11ec7c10f76 0x11ac1ea424f8746 0x2141c587fa84a3) (w 0x7f212cc1830f76 0x123c201833d079e 0x145c2fa84150762 0x93c00142638632)))) (q (q (q (w 0x1fa2001c0df01ca 0x1eda134c803010a 0x2940644215842a 0x9c610f867b018e) (w 0x1f143e082150f92 0x110439488c6842b 0x404057861104ca 0x144c3aa89d704de)) (q (w 0x37c072824f13be 0x1e6c1544101816a 0x2d413782b5047e 0xf8417687be84cb) (w 0x1ca423984ab118e 0x184407a81090c9e 0x2d40808265044e 0xce454f8be881eb))) (q (q (w 0x110414482eb0dfa 0x284057823f07be 0x13c28989d70452 0x2d406f80e5049e) (w 0x1edc049877e8203 0x35603380d48127 0x40408881150125 0x68c3dd83190a2e)) (q (w 0x8543e2816b01ea 0x2c743fa40f58f82 0x2d7c50341018fa2 0x98c3de4109945e) (w 0x3d43dd87c10347 0xd445fa834e81eb 0x9a418c806b0fca 0x87c12c819d018e))))) (q (q (q (q (w 0x60c0fb85f5010a 0x3d40b187bb13fe 0x2a7c4f1406b8012 0x10e41ea40c790e2) (w 0x11bc06f84b50152 0x3d64288a2f0196 0x5d419c86f70819 0xf7c21c827705d6)) (q (w 0x8a405080af047e 0x13c28980cb13ae 0x2d407280df049e 0xc6428b80f50f72) (w 0x1f043dd80fd0f8a 0x11fc3de40af822e 0x2d428b80e5009e 0x1ef44a78b18809f))) (q (q (w 0x4243dc804f0222 0x2bc0bc87bb0f8a 0x5bc004404f80d6 0xe42118a2480d7) (w 0xe646d8b5f0822 0x8a410580a1008d 0x394017851313ae 0x1eda023c0b5102a)) (q (w 0xf41a740af84e2 0xf6517849f0932 0x32e3e080af0f89 0x11e3dc8117008d) (w 0x13c29080cb007a 0x236c06a404f8f82 0x1f0402781a28197 0x13e00485e90f76)))) (q (q (q (w 0x58e597858705d1 0x1f020bac5170079 0x1c443a040af815e 0xd64179842d0896) (w 0xaa44e0856f0c9a 0x1ee411e85ad0272 0x4c411f8243022e 0x4c613f83f504be)) (q (w 0x4c409cc0b50f71 0x13c3e08175015e 0x1f1400483f502de 0x1b2027c0090476) (w 0xbac156406d80de 0xdac1f087bf025a 0x1b2037c0b5189a 0x1bc21c88db0322))) (q (q (w 0x2d454d877f13b6 0x17dc57787b70f72 0xfcc3de406d8012 0x1b6084806d0f6e) (w 0x17743de811701e9 0x3d631787be815f 0x2d4220855b02d6 0xb6c3b487b900de)) (q (w 0x1b40578009022e 0x492037c7c1009e 0xec4507877f129e 0x1ef43dc8415016a) (w 0x1f04036806f015e 0xfd4004816f009e 0x90c0de80f480db 0x4243dc80b502d6)))))) (q (q (q (q (q (w 0x13c3e0812f0012 0x2411d87c500da 0x45c0ee829a809f 0x454173406d88ee) (w 0x47c06480930872 0x1aec3da87bf0cf6 0x9dc5cc406f816a 0x172405a823f009a)) (q (w 0x2da049c5df036a 0x10ec46a864304ee 0xf7c1ee83590872 0x24c2d685b31906) (w 0x177c2ae81b50b92 0x3e2057c0b50f7e 0x2ff437786d30e32 0x277c53c84d90882))) (q (q (w 0x236c03e40c98996 0x454065878080fb 0x2406480ae8197 0x9dc0c940f5816a) (w 0x157411f804d036a 0x148c02e80490bbe 0x394289802f01ea 0x2d403780cb102a)) (q (w 0xe427e87b90922 0x240b78009009e 0x3c3dc40398f76 0xe6004803910ee) (w 0x31140e982271489 0x29442b48c611536 0x82c4c9835b0586 0x4d446f84cb1806)))) (q (q (q (w 0xf4c293801d0f7e 0x5bc004804f0072 0x1efa007c009001e 0x13c2026c0af0a86) (w 0x1c2c12182ed044e 0x13409a88df188a 0x2429387b9016a 0x5bc0278039001e)) (q (w 0x2411d800907ea 0x132c53c80f8801f 0x154114896d0073 0x1b04366800301a2) (w 0x1b6434e86930e3a 0x37c072824f0dba 0x45c004815104be 0xc05482508007))) (q (q (w 0x1efa026c3f5031a 0x148c037c46b1602 0x13c0078009009a 0x63409c8002809b) (w 0x13c007804d07ea 0x3c1fa804d008e 0xe00483f502de 0xc023c23b0011)) (q (w 0x1bc23581408007 0x1361e385e10822 0x1be004852701cd 0x157412780490125) (w 0x1ee43df80b50a86 0xf140378135009a 0xc007804f022e 0x24c05a889e809b))))) (q (q (q (q (w 0x150c2ae87d905d6 0x4d404e801d0df6 0x45c036806f025a 0x3c027804d0012) (w 0x59400440038006 0x24da001c003008e 0x3e05a804900d2 0x1c542a480a10899)) (q (w 0x3c35e86c50d0a 0x15c4187400f816a 0x1b7438e803b175e 0x268a023c6910d96) (w 0x2a9401980e10062 0xbc0074031808e 0x2d406f80e50a26 0x8ec0cc87bc801f))) (q (q (w 0xe3e280030012 0xbe28b803d0f75 0x6410940338f82 0x5540c483e1021a) (w 0x130c01987b90886 0xbc3dc40198006 0x6600c80b50f82 0x11dc0e18af3012d)) (q (w 0x231c0df807a805f 0x205c1fe810b005e 0x6423b82bd17a6 0xc08d80030c12) (w 0xce004816f0033 0x4dc0b18a2d069d 0x145c3e387b70582 0x1f9201ec0190f82)))) (q (q (q (w 0x12ec01e80478002 0xf600480190066 0x354067816d0f11 0x202409b801505e2) (w 0xa045f584bb008e 0x12600481170362 0x11bc25b8397013d 0x11c17a83610dd2)) (q (w 0x9d415781170976 0x241408beb03e6 0x1340b182e4809b 0x154c02485170f8e) (w 0x7c465080a90872 0xabc0ea81a50096 0x45c13a8beb0362 0x12ec023803d0502))) (q (q (w 0x2400180190066 0xce1da82228033 0xc201ec5151685 0x30c43df84cb0a6a) (w 0x130c025801d09fa 0xc00c86090012 0xd1c2aa81e08063 0xad436f84d51132)) (q (w 0x1efc26585350076 0x2464184fd1862 0x111404c403b8c12 0x1efc0cb803b03e2) (w 0x320c01880ab003a 0xf4c00180190c12 0xef414f859a8063 0x5540c4810d07c2)))))))) (q (q (q (q (q (q (q (w 0x130c3dc8bdd0886 0xc3048c830272 0x240b780190062 0x132c53c80988063) (w 0x154c01e82690a46 0x32840558445025a 0x11c02581f10e06 0x148c01c403b8012)) (q (w 0x1a4438e86cb002a 0x75408d803b0dba 0x2e0413a8beb0362 0xc0188281022e) (w 0x22ca00ac0090032 0x1a2c1a380f7087a 0xff408580b1050e 0x11dc08d81dd102e))) (q (q (w 0x182426b8c83057a 0xe622285028063 0x182c21881dd01d1 0x100201dc4710782) (w 0xf60f684ab03ae 0x12623a8305096d 0x9041fc85b1175d 0x1cb41ce8011096e)) (q (w 0x1bb43698a49193e 0x394222843d0072 0x13602480df019e 0x441ab89250481) (w 0x10dc34c401180aa 0xfe41628011193e 0x13425a84b908e2 0x39402580310092)))) (q (q (q (w 0x2406f80cd019e 0x13600e87be8023 0x11c008804f8a46 0x4600484bb0062) (w 0x1a54026813d06b9 0x15d434840558072 0x2042d786cb0a16 0x77402a83091022)) (q (w 0xc402384ab02e2 0x564008804b0976 0x4f400940558012 0x8a407680a28027) (w 0x384009869900b6 0xc3423883f907ee 0xec35a872e8027 0x12c45358a39073a))) (q (q (w 0x12c01882c50026 0xcc2009c00902b2 0x132c009803b95a6 0xc40238055009a) (w 0x56400881150976 0xc4023804f0012 0x5b2008c0090976 0x4e0588287193e)) (q (w 0xe6c00980390e99 0x16bc46780e28027 0x17541438cbf193e 0x2c4222843d0072) (w 0x132027c0490156 0x12e42388a3914d6 0x124009804f096a 0x2425d8031008e))))) (q (q (q (q (w 0x13402340138022 0x4c29184bb0062 0x15542ea40138012 0x2c402682c503c2) (w 0x12600481f10156 0x122027c2791775 0x13429184cb0076 0x35c0f6803d009e)) (q (w 0x11c00880b10026 0xc00484bb0062 0x1f2a008c019002a 0x4043f540139826) (w 0x540d187ba802b 0x2c743e440158022 0x1eda00cc7bd0bba 0x4443de8b130d06))) (q (q (w 0x7642378bf7001e 0x3fc2b989b1157e 0x1eec0ac804b0032 0x2c743fd400f8012) (w 0x1eec007808503ee 0x643dd400f8012 0xc00a800f016a 0x26ac11c400f8022)) (q (w 0x343db86830f72 0x7940ef846f0f7a 0x26ac0a440158012 0x1f4402187d68033) (w 0x1ef400680470032 0x1ee200ac009002a 0x2a405a87bd0342 0x4400180150077)))) (q (q (q (w 0x8643e74015801e 0x13f400e801900ba 0xa7c2aa8a82807b 0x6401e805d0f9e) (w 0x3c43de83c9003a 0x241fa81590096 0xf601d860909fa 0x1f5a021c0fb0f8d)) (q (w 0xf2400c804981f6 0xf41fa80090f7a 0x44001800f002a 0x5640f87c6801f) (w 0xdf41fd80cf0621 0x661a2847b0782 0x1ee401ec0a90341 0x1122027c009001a))) (q (q (w 0x1b7c38f87470032 0x34027815102b2 0x22cc639835f045a 0x13e0f580090502) (w 0x7f400589a70419 0x106c0d080c3017a 0x241fa800d008e 0x16e06a846880ab)) (q (w 0x3c02780550f79 0x1e0a027c0030022 0xe4c212811301aa 0xd7c0e4803d0706) (w 0x3414088b318e6 0x5c43aa403d8012 0x246c09e887108f6 0x71c0a881590486)))))) (q (q (q (q (q (w 0x22cc639835f0392 0x3543c340558502 0xe0c1c984250226 0xd7c02a80b5007a) (w 0xa044598c730392 0x340218046807b 0xd7c1c240438012 0x89c65082870852)) (q (w 0x11a43a783e70a1e 0x2c4055813701aa 0x132c09d83d30502 0x4273801d0fe6) (w 0xf402184fd0ff6 0xc0078011009e 0x4dc02d40558012 0x4ec02a808b05ae))) (q (q (w 0x7427387f30996 0xf402187fb0002 0x44004804f09fa 0xf6001800f0502) (w 0x73a01dc0110075 0x7f424883b1117a 0x68409080bd05a6 0x4aa021c41b08be)) (q (w 0x270412184e3045a 0xa0405b8159004a 0x9402187b8804b 0x1ef4001800f0076) (w 0xc6c22740258022 0x1254248801d058e 0x177407d87f08087 0x1fc40c0810e809f)))) (q (q (q (w 0x940fd804f0002 0x44007803d0076 0x7a2007c0030012 0x106c2ee800908ae) (w 0x1774001800f0026 0x90c116818a8023 0x2d4087844702b2 0x1eda009c7b90502)) (q (w 0x242fb8aef034e 0x3c0088013001e 0x14c34540118006 0x82c0be80f700ae) (w 0x4d4294804508ce 0x10443de8a9b0f7e 0x12c0f5801d0f76 0x17b40ad40138012))) (q (q (w 0x1140cb87030dba 0x243f481350a52 0x1b742aa8aa8804b 0x11412a8703056a) (w 0x65c3df403b826a 0x182401d87be807b 0xf400487130822 0x7ac00e80250f7a)) (q (w 0x4e00980ab0162 0x237c4c988990ee1 0x1c0c0ad82b51906 0x182409a8045032e) (w 0x110c0ac8122804b 0x46c01287b9016a 0xc00780130f7a 0x155410c40118022))))) (q (q (q (q (w 0x954381815b01e2 0x14a422b8045032e 0x34a009c009026a 0x4c02640258502) (w 0x56401240138836 0x332c1c140259966 0x41c06b85b306fa 0xee4004403b82ee)) (q (w 0xea009c01307ea 0x8b40ae835f0726 0x182414088b315c2 0x3c00980108077) (w 0xc40f240138006 0x9601287bd057a 0x56c36c8c8f0d15 0x4d402281970e06))) (q (q (w 0xec3ed801d0fe6 0x2ac05880b50012 0x231c38d80188077 0xc401783fd0206) (w 0x182415e8bd308ee 0x4400980250076 0x1ac008c00f0006 0x11c00a80488027)) (q (w 0x106c22b8009001a 0x56004800d008e 0x5400e80fb1005 0x36004800d008e) (w 0x96c39b835f00e5 0x440068012802b 0x52006c003001e 0x5614080090a52)))) (q (q (q (w 0x7414080290fe5 0x4c0078003002a 0x1f1a001c3d3001a 0xc008800f041e) (w 0x2400081d08007 0x44009800d0006 0x260f3858a8007 0x85a006c25307c9)) (q (w 0x32007c231017e 0xc007400d8006 0x29c0a38880801f 0x4600183c706e6) (w 0xc2498b990405 0x1fc00b89128027 0x174404840158006 0x4a00bc0030b3e))) (q (q (w 0x157449882ab0b92 0x4e0018515029a 0x6600e87b9072a 0x6400a80130f89) (w 0x53400e87b902de 0x1d2009c0030a2a 0x1ee43e380159312 0x26fc64a40198002)) (q (w 0x6544f080a9005a 0x190c0a186070b12 0x1104155855d10da 0x124c2688439072a) (w 0xc00e87b913be 0x1dec109851e804b 0x17f43e283a90856 0x12d423c89df14d2))))))) (q (q (q (w 0x20c0524029822e 0x54c2e981430016 0xaac12384ad0492 0x2a405380290aba) (w 0x12e423784790516 0x1eec5348025096a 0x4c13087b902de 0xb24000849309a2)) (q (w 0xc00e8019022e 0x12e423986a28027 0xca00cc9e1096a 0x4543dd877f014e) (w 0x244c0de80190522 0x1f141ca86091166 0x1edc00087c709a2 0xc00e87b90026))) (w 0xc00987b70382 0x27 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,53),(2,66527433515093),(3,1026874047126208553),(4,1144045712428351665),(6,117110941712424),(7,1098995419416133779),(8,118761685950596),(9,136354810765409),(10,572010484829167681),(11,127558718169236),(13,8117526774614909304884),(14,1876181),(15,76473118375285377283366964),(16,1044953874766020741),(17,8707908152267560583343),(19,626467785988650779481845440647),(21,7231862344207974834228),(25,12953206929),(26,14508290530588405591506951),(27,564564738657337358001124933777),(28,1837537373954220110),(31,574460400068223070638363279400),(32,2040039),(33,1148556458545815592),(35,116556689252436),(48,9195020328),(50,16980304085),(51,9731907624),(56,47831507533831),(59,1216014784571498502),(60,4706088545150464891001834642219144),(62,9335020889577939411080),(70,77380661402830224840327313),(71,1121531561441165352),(74,923334691372802184),(75,572010484829118496),(77,9445872497402972569652),(79,9408902454111483854888),(82,16980353230),(83,14429610036),(92,2040001),(93,10000425012),(96,10000310324),(98,14295408692),(99,67294743392818601084370509488426582033),(100,172883549078898631248794484060254541971476),(106,14630920232),(108,101553347939368098071150657),(109,314473645979557527896218501152),(110,14362312789),(117,1148557008100360244),(119,990895282853142580),(121,70126184012817579743232196),(126,16577650790),(130,95118829191208),(140,436884902009708561),(147,1148554810553204776),(148,1139538264174813360),(153,5132024102819174781987519360303312),(155,17114554581),(159,722988418740655753939327975428),(162,4095636594410358448172),(165,90718635196456),(167,101166680678452),(169,125905155432500),(171,1026915284114505769),(175,563017030409134125),(179,127005338427432),(180,127004801294376),(182,53327790481415),(183,8456708182),(185,38388006873149258003284014),(189,1139534415682789589),(191,140754200338647),(193,1134976383652405334),(194,101716034101288),(195,91820295004200),(199,14905541204448148455441),(204,16980386007),(205,1040432680737505320),(207,8560118007649551155240),(208,15101239444),(210,567488191557648428),(213,9408798850427991097492),(220,123709823836320),(226,1153058408905310304),(229,1135037413527748797),(230,138554371768461),(237,136905574064343),(238,6308945939),(239,69827377741871),(241,1153060607593242676),(247,35738289020960),(250,17181909217),(253,1008875593884500054),(254,9799016488),(258,3099287204209620992004),(259,106114751782952),(260,11879702568),(264,1108012517094187048),(267,9002839868169239298100),(270,9335065932174101938336),(271,12953460776),(272,11879456808),(274,12685000756),(277,77380550686333686760734917),(279,12550823988),(280,12013690932),(281,118761685901447),(282,1098998720098902164),(283,869295894293446696),(290,103916265185332),(291,846777896022474804),(292,9002857885867223187508),(293,9002857882567748780084),(294,846764700742025268),(297,106115287646248),(299,136901613223976),(302,53330676531260),(304,136352328261673),(309,4686035998008270356532),(310,1103503968993730758),(327,572010484829167648),(330,1098981124422664244),(332,17114833111),(334,12953559092),(336,17114800341),(339,16443416628),(341,16980090932),(347,4686036001857030864941),(348,1044961020786090036),(350,572025878663061551),(368,77378373754336014173110312),(371,3726679202636423757844),(379,134155788370125),(384,42540448221148541441108033903078834380),(395,970583075800442688314964295726),(398,140203235794984),(407,139102516609076),(409,1135037413527888044),(419,224306412503116),(425,468429891147636781),(439,140204444524760),(441,990910679573217332),(443,9445777926760881823889),(458,138552692973661),(461,563003284902903825),(467,1013431976446238880),(484,117661972242528),(510,563017030140936269),(511,139103053717710),(531,9408776314285026508852),(533,562985690569449504),(538,16712015912),(554,69826370838587),(576,468400752277233669),(584,1908776),(585,16443547700),(594,9002839868169843277876),(608,14363033724),(611,436900846740611104),(614,3320796782122099712006),(618,314474553005990655443782287404),(621,31435797989182994966487072),(626,117661972242536),(628,140204712501300),(629,554002134573023268),(634,1062977070777794724),(636,972894631594336308),(637,959367887646474292),(642,140203236311206),(643,9445881518898026217662),(644,118211795263540),(647,544992186538917895),(651,15638257704),(652,140199611998260),(654,27203819665191654117556273),(661,140754468692020),(669,999917878962077875),(671,16980295892),(674,7859159749997756579892),(675,136904567349432),(678,12483698728),(680,140204712976436),(687,1121520017173307552),(691,140199410892852),(703,1044961022799028276),(719,1044961022799355956),(724,116556286443604),(725,35738154770449),(747,139104933036245),(750,15101255893),(756,8322490455),(764,140204712829133),(767,1153061709118619823),(785,224855832305670),(836,216055242866692),(838,38386973868998526354579500),(842,224851335888900),(850,3350799),(856,140754602811564),(873,3350823),(879,224854020571180),(887,216060075294796),(889,222657145061452),(890,15503843494),(898,222656809050118),(902,135255434215631),(916,572024229395554366),(921,3837386693622905561120),(922,3318097),(929,139103322218702),(955,16980582615),(967,1153049061714428077),(972,139104932765880),(978,140204444647639),(1023,314473646016437503046470606892),(1035,69827377741886),(1037,68726255427661),(1041,563003286044123168),(1047,563003285440168001),(1052,12953575596),(1055,17114800353),(1060,17114325164),(1062,14295408774),(1065,1139547059529613432),(1069,122060287959175),(1083,8322211925),(1088,14832804046),(1092,140754468577468),(1093,1108004270019068039),(1111,118761551667348),(1113,69827377725500),(1123,4095636601008770613294),(1133,16980336855),(1143,572010485164728352),(1154,16712114228),(1167,53329065590801),(1180,15101305038),(1240,69827377872958),(1243,9445881518899099713708),(1263,572010485097603104),(1265,436900846203306001),(1271,4575067281746565644332),(1272,119861197504711),(1282,122609976590540),(1284,936845490254913669),(1308,405368501919383568),(1326,1786065),(1340,3837386691975785865248),(1357,53329065574417),(1367,563003286044188704),(1369,436895898266763281),(1375,69827377872990),(1380,70126110225840185393381574),(1391,55531511914501),(1409,9187586568371679453368),(1412,1153051262550024368),(1414,563003285842878496),(1422,15101255873),(1428,1153045214564942039),(1432,1071984270166999255),(1446,436884902143926289),(1457,15101255815),(1469,1013431976446263501),(1491,906210194384828244073138995238),(1513,572025879535558743),(1525,53330676514864),(1531,544996034964398118),(1543,3099395315890183536646),(1560,126459139006569),(1582,53330676531248),(1584,468429893160902701),(1609,3837377684774584492037),(1618,1819524072808636460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x66001811d084d 0x2812009c0130f85 0x15fc005885b0466 0x96001849305ee) (w 0x167c42486b10a0d 0xa6001849305ee 0x743e287770a7d 0x17242ff402d8026)) (q (w 0xa600180290ace 0x151c3e388ef0f75 0x4c2498257024e 0xc00e8621072a) (w 0xcfc031877e805f 0x13d413b85970b56 0x54c06082ff0496 0x17442e7888b0016))) (q (q (w 0x150424980a7004a 0x4c20c817f0bde 0x1edc08b802f0006 0x9600980b9005a) (w 0x3941bb80590efd 0xae400b832b0152 0x17ac1b786690052 0x943dd80150f8e)) (q (w 0x1ee43db8117005e 0x4c2a0801d0172 0x2a009c003005a 0x85a00bc05f00c6) (w 0xc0a740258006 0xb600182488053 0x932017c003048d 0xc06240318006)))) (q (q (q (w 0xf600182448077 0x2412022c0030461 0xc15340498006 0x136001822e8097) (w 0x892027c0030555 0xc25240538006 0x15e00180a680ab 0x27ba02dc00309d1)) (q (w 0xc27c405d8006 0x18e001829c80bf 0x1a034c0030409 0xc27d40078006) (w 0x1b6001850880d7 0x6a037c0030a31 0xc295401b8006 0x1d600180ea80e7))) (q (q (w 0x78a03dc0030135 0xc015407f8006 0x206001813e8057 0x5ca041c00304d5) (w 0xc1b940858006 0x246001832e8117 0x1542049c0030175 0xc06040998006)) (q (w 0x27600182948137 0x95a00fc003003d 0xc12940a18006 0x29e001814a8147) (w 0x412054c00301dd 0xc17040ab8006 0x2c6001819e815f 0x151201fc003007d))))) (q (q (q (q (w 0x26c00540038006 0x114c4f880208137 0x2d8c0dc83a70016 0x123c2a183b1082a) (w 0x4c3de812100ae 0x48433f81c48043 0x841e487c30f7a 0x6b2009c013003a)) (q (w 0x11c3f0401d809a 0x11e0fd87f68043 0xed402b801700f9 0x1b4208801080fb) (w 0x26c439481448023 0x443dc406d8c12 0x1b1404040118f76 0x16d4059870507ae))) (q (q (w 0x1c265850f0192 0x110426d40818026 0x1ca404088c68167 0x174308826708aa) (w 0x1f1403e877f03f2 0x9743df80b313be 0x31740f9811703de 0x1ca428e40818026)) (q (w 0x204304882f04f6 0x2cc4ef8c5d04ba 0x20600981170f7e 0x143c0648a790999) (w 0x2cc4ef80070996 0x31c0c740b58026 0xacc08b82cb03fe 0x29403d40b78562)))) (q (q (q (w 0x84438683390b26 0xd4c26482eb1662 0x2fac02e81af18c2 0x236c06a877f016e) (w 0x7f424887bf0f8a 0xc6415882b300ae 0x57c346407b8026 0x1ec30484430106)) (q (w 0x20405a87c101fa 0x1efc08b89df0166 0x231a03dc013000e 0x184422a87291566) (w 0x1f43bf81f900ba 0x6cc0f989df0f8a 0x1f413d806c80fb 0x45c62e82d70366))) (q (q (w 0x21c028807680db 0xbac27540778112 0xe5c25483390c9a 0x231c1a386a500ee) (w 0x1f623c89e280ef 0x188c028803502d9 0x1f41a3807705ce 0x1740de81b70376)) (q (w 0x1dfc55980b717d6 0x277c3e288db01aa 0x15c0fe8491022e 0x1b415882b30f7e) (w 0x206c34640358026 0xd43048aaf02be 0x30c4291831900da 0x1c3df811700f6)))))) (q (q (q (q (q (w 0x1f0c00887bd0026 0xb7a008c7bb0f6e 0xd6031811f1072 0xb402681ad040e) (w 0xec00680630156 0x8da006c04b0146 0x124401f404d8146 0x6a405580290016)) (q (w 0x87c0518057006a 0x5a402640118022 0x24c04d402980c2 0x1ef40098006807f) (w 0x2c0a008c7bb0022 0x10d405080490bde 0x25401b40118022 0x443dd403780f2))) (q (q (w 0x463de8013000e 0x66c058801d00d5 0x1cd406c401d8a2e 0xadc1fe8ca509aa) (w 0x205c55f82b10ae2 0x182423b85230996 0x1462f487c2809b 0x57c06d40578022)) (q (w 0x1edc3df8117009a 0x44009860908ee 0x1f12026c7c300ae 0x1ee402680a10122) (w 0x17600883f501ba 0x220419983a10045 0x1ac04580550412 0x17142e380130076)))) (q (q (q (w 0x284024841f011e 0x174310804d086a 0x17600a87b88047 0x5600980150fb9) (w 0xda02ec05d0021 0x1e0411083b500ce 0x1f241478111022a 0x441fa843500ba)) (q (w 0x13401180130082 0xde2b281568047 0x324a01cc0390969 0x2a6c34a84cb181e) (w 0x28e41a388c700b2 0x77403884b7012e 0x1540ab405988ee 0xf4013863e80ab))) (q (q (w 0x18f401b8002804f 0xfb41ff83a1003e 0x213200fc01300be 0x17142e3801f004e) (w 0x19cc2eb87990b82 0x107c024854b0f8a 0x7e02680230026 0x205c15886df0071)) (q (w 0x8d40af834f06e2 0x18243df803b115e 0x4c23b811703be 0x1340088049083e) (w 0x130200fc7b7003e 0x10f43ff402387ea 0x57c14785a9096a 0x11dc08b80151046))))) (q (q (q (q (w 0x8c30485f70022 0x1edc00f804d0022 0x1dfa006c00d002b 0x16405481150066) (w 0x1efc2948063023e 0x21421c843d0026 0x2f4c15e881707fa 0x18241e982c908ee)) (q (w 0x4400a8057001a 0x2ac017400d8f86 0x28c031803f006a 0x30c410f8029003f) (w 0xfd427287bf0a52 0x4400687c30026 0x1ef400a80b9002a 0x12440998b28801b))) (q (q (w 0x5ec33c84150762 0x1d0c03f40118026 0x4a4008854d0916 0x2b2418989388023) (w 0x10540908b7b0372 0x68200ac0130762 0x124400a40238076 0x56006848f0bba)) (q (w 0x9e00681990f89 0xb2008c6790021 0x27c413b826d0a76 0x6e421c84531166) (w 0x2d8c090803f16f6 0xb242fb8261091e 0x5400683b1082a 0x3200ac7b7004e)))) (q (q (q (w 0x87200ac015163a 0x13c03988890242 0x1eea013c67908ca 0x12440084015802a) (w 0x1f0c090855e8023 0xa600a800d091e 0x543f6867f03e9 0x3200ac00d0052)) (q (w 0x9c3e240298046 0xa41e44027801a 0x541fa800d094e 0x154012402d8f86) (w 0x2458440258026 0xd2407983690456 0x152c01386210602 0xfd432384210762))) (q (q (w 0xb433f8041002a 0x260098029001a 0x2fda006c0130f7d 0x203200ac009174e) (w 0x126c03a40278532 0x16c35883ff069e 0x1fc4014c5f90cc6 0x240c1800900ca)) (q (w 0x2418b402d80a2 0x2b7c0568688805f 0xbc377843b05ce 0x2cc399850f14f2) (w 0x148c2658047022e 0x3740088009001a 0x4407802110ee 0x202a008c009005a))))))) (q (q (q (q (q (w 0x2400887ed004e 0x214c014880c804f 0x202c013800907ea 0x240b740118022) (w 0x58400a40278f86 0xd1c37986d30ee6 0x3543bf839b161a 0x143c2658a79022e)) (q (w 0x4dc29181170e66 0x1ef200ac0090f8e 0x843e380150086 0x443108523000a) (w 0x1f0c0048027001a 0x4600487c6801b 0x141437a88810035 0x59c0298002802b))) (q (q (w 0x1141e58015030a 0x27a001c31d0076 0x274015854d039a 0x2c05382fd14ba) (w 0x12c18e800303fa 0x52001c0130076 0x7f41e5800f030e 0xc025801d063a)) (q (w 0x1f0400081370132 0xe3e18011001a 0x28402481270021 0x18405840038006) (w 0x28c248801f006a 0x2400187d7043e 0xe00187b68017 0x19bc03182c1015d)))) (q (q (q (w 0xe0058003043e 0x282400b80450049 0x1bc1da811d0032 0xec08f81aa8017) (w 0x5c00c400d80c6 0x1204034400f876a 0xc54d891f0402 0x54005877e802b)) (q (w 0x9843db811700e2 0xec3df8529001a 0xc00385f70096 0x2e3de80110026) (w 0x2c00882a10f85 0x1a005c7b90046 0xf4c005400787ea 0x14a4002816e801b))) (q (q (w 0x2c004880d1006 0x131a002c0130006 0x43e1401588de 0x692000c00d000a) (w 0x4645a6827b0e66 0x1600480030856 0x1e00980070005 0x12400381db0ff5)) (q (w 0x1e92003c0010012 0x1e00380010092 0x3608e8031001d 0xe00185250009) (w 0x1e3c0e681cb0019 0x4c1da821b0b4e 0x160c00a89b6800b 0x1dfc1da808d000a))))) (q (w 0x1eec3e081170006 0x1042a587bf0f7a 0x17ac00380dd0c42 0x2c00080110cd2) (w 0x2001c7b70026 0x243e38003107e 0xc05c80008007 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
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
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4146,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3102⟩,⟨Z369,Z1513,(R Z2406 u15 15),(R u120 Z3308 120)⟩,⟨(R u78 Z721 78),Z1755,Z2600,Z3608⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1973 37),(R u120 Z2840 120),Z3903⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1227 120),(R u100 Z2266 100),Z3158⟩,⟨(R u1 Z421 1),(R u78 Z1540 78),(R u79 Z2427 79),Z3372⟩,⟨(R u79 (R u78 Z807 78) 79),Z1809,Z2647,Z3661⟩,⟨(R u21 Z1046 21),(R u120 (R u100 Z2043 100) 120),(R u120 Z2908 120),Z4033⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,Z3208⟩,⟨(R u78 Z502 78),(R u79 Z1589 79),Z2484,Z3491⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R u120 Z2684 120),Z3745⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z2935 121),(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1445 u76 76) u91 91),Z2369,Z3291⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1654,Z2557,Z3545⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1932 101),(R u120 Z2792 120),Z3810⟩,⟨(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2978 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u120 Z1215 120),Z2220,(R u57 Z3106 57)⟩,⟨(R Z379 u136 136),(R Z1524 u14 14),(R u79 Z2412 79),Z3319⟩,⟨(R u79 Z772 79),Z1782,Z2613,Z3612⟩,⟨Z1020,(R u101 Z1986 101),Z2850,Z3911⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z459,Z1544,Z2437,Z3413⟩,⟨(R u78 Z817 78),(R u100 Z1849 100),Z2662,Z3668⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2049 100) 120),(R u57 Z2923 57),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1336,(R Z2351 u14 14),Z3226⟩,⟨(R Z509 u76 76),Z1606,Z2488,Z3498⟩,⟨Z922,(R u101 Z1889 101),(R u100 Z2689 100),Z3750⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z2939 121),Z4068⟩⟩,⟨⟨Z247,(R u21 Z1456 21),(R u78 Z2373 78),(R u120 Z3295 120)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1658,(R (R Z2565 u58 58) u178 178),Z3551⟩,⟨Z972,(R u101 Z1937 101),Z2796,Z3817⟩,⟨(R u85 Z1166 85),Z2164,(R u121 Z2982 121),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R u100 Z2251 100),(R u57 Z3118 57)⟩,⟨Z403,(R u78 Z1529 78),Z2416,Z3325⟩,⟨Z777,(R (R Z1788 u33 33) u36 36),Z2630,Z3635⟩,⟨Z1030,(R u101 Z1997 101),(R u120 Z2889 120),(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3428⟩,⟨Z896,(R u100 Z1859 100),(R u100 Z2676 100),Z3691⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z2927 57),Z4047⟩⟩,⟨⟨(R u12 Z146 12),Z1340,Z2358,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),Z1620,Z2541,Z3505⟩,⟨Z927,Z1905,(R u100 Z2693 100),Z3756⟩,⟨Z1129,(R u121 Z2109 121),(R u121 Z2943 121),Z4072⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1475 85),Z2383,Z3300⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1734 u33 33) u36 36),Z2588,Z3560⟩,⟨Z990,Z1958,Z2823,Z3823⟩,⟨(R u85 Z1170 85),Z2168,(R u121 Z3036 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1223 120),(R u100 Z2257 100),(R u121 Z3143 121)⟩,⟨(R u1 Z414 1),(R u78 Z1536 78),(R u79 Z2421 79),Z3351⟩,⟨Z797,(R u100 Z1799 100),Z2642,Z3644⟩,⟨Z1039,Z2020,(R u120 Z2901 120),Z4025⟩⟩,⟨⟨(R u1 Z103 1),Z1296,Z2329,Z3204⟩,⟨(R Z484 u14 14),(R u79 Z1582 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z900,(R u100 Z1867 100),(R u120 Z2680 120),Z3697⟩,⟨(R u21 Z1083 21),Z2064,(R u121 Z2931 121),(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z158 12),Z1438,(R u78 Z2365 78),Z3260⟩,⟨(R u12 Z567 12),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3521⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),(R (R Z2776 u53 53) u56 56),Z3793⟩,⟨(R u21 Z1140 21),Z2135,(R u121 Z2974 121),Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1501,Z2390,(R u120 Z3304 120)⟩,⟨(R u79 Z660 79),(R u100 Z1751 100),Z2592,Z3601⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1969 37),(R (R Z2830 u53 53) u56 56),Z3866⟩,⟨Z1190,Z2188,Z3096,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1205 u56 56),Z2217,Z3103⟩,⟨(R Z374 u136 136),Z1515,(R Z2408 u15 15),(R u120 Z3310 120)⟩,⟨(R u78 Z723 78),Z1758,Z2606,Z3609⟩,⟨Z1016,(R u37 Z1974 37),(R u120 Z2841 120),Z3907⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1228 120),(R Z2272 u76 76),Z3166⟩,⟨(R Z429 u137 137),Z1541,(R u79 Z2428 79),Z3376⟩,⟨(R u79 Z811 79),(R Z1817 u97 97),Z2649,Z3663⟩,⟨(R u21 Z1050 21),(R u100 Z2044 100),(R u120 Z2909 120),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2341,Z3209⟩,⟨(R u78 Z503 78),(R u79 Z1595 79),Z2485,Z3493⟩,⟨(R Z908 u17 17),(R u37 Z1875 37),(R u120 (R u100 Z2685 100) 120),Z3746⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z2936 121),(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z180 100),Z1447,(R u78 Z2370 78),(R u120 Z3292 120)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1655,Z2560,Z3546⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1933 101),(R u120 Z2793 120),Z3811⟩,⟨(R u85 Z1157 85),Z2144,(R u121 Z2979 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4165,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1216,Z2221,(R u57 Z3111 57)⟩,⟨Z400,(R Z1525 u14 14),Z2413,Z3321⟩,⟨(R u79 Z773 79),Z1783,(R (R Z2615 u59 59) u179 179),Z3613⟩,⟨Z1023,(R u101 Z1987 101),(R Z2858 u117 117),Z3916⟩⟩,⟨⟨Z87,(R u57 Z1254 57),(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z462 12),(R u78 Z1545 78),Z2439,Z3415⟩,⟨(R u78 Z819 78),(R u100 Z1855 100),(R (R Z2670 u36 36) u56 56),Z3670⟩,⟨(R u85 Z1066 85),(R u100 Z2050 100),(R u57 Z2924 57),Z4041⟩⟩,⟨⟨(R u65 Z130 65),Z1337,(R Z2353 u14 14),Z3227⟩,⟨Z512,Z1608,(R u57 Z2490 57),Z3500⟩,⟨Z923,(R u101 Z1891 101),(R u120 (R u100 Z2690 100) 120),Z3752⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z2940 121),Z4069⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u21 Z1458 21),(R u78 Z2374 78),Z3297⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1712,(R (R Z2566 u58 58) u178 178),Z3553⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1939 101),Z2797,Z3818⟩,⟨(R u85 Z1167 85),Z2165,(R u121 Z3026 121),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1220,Z2252,(R u121 Z3132 121)⟩,⟨Z404,Z1530,(R u79 Z2417 79),Z3326⟩,⟨(R u12 Z794 12),(R u100 Z1796 100),Z2636,Z3637⟩,⟨Z1032,(R u101 Z1998 101),(R u120 Z2893 120),Z4019⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1280 121),(R u101 Z2304 101),Z3188⟩,⟨(R u12 Z474 12),Z1562,(R (R Z2457 u44 44) u176 176),Z3441⟩,⟨Z897,(R u100 Z1862 100),Z2677,Z3692⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),(R u57 Z2928 57),Z4048⟩⟩,⟨⟨(R u12 Z149 12),Z1431,(R u78 Z2359 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R (R Z1627 u28 28) u160 160),Z2542,Z3506⟩,⟨Z929,(R u37 Z1906 37),Z2753,Z3757⟩,⟨(R u21 Z1130 21),Z2117,(R u121 Z2944 121),Z4076⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1487 85),Z2385,(R u120 Z3301 120)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1735 u33 33) u36 36),Z2589,Z3561⟩,⟨Z992,(R u37 Z1959 37),Z2824,Z3824⟩,⟨Z1182,Z2169,(R u121 Z3037 121),Z4133⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u120 Z1224 120),(R u100 Z2260 100),(R u121 Z3144 121)⟩,⟨(R u1 Z415 1),Z1537,(R u79 Z2424 79),Z3352⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1800 100),Z2643,Z3645⟩,⟨Z1040,Z2026,(R u120 Z2903 120),Z4026⟩⟩,⟨⟨(R u1 Z104 1),Z1305,Z2330,Z3205⟩,⟨(R u78 Z491 78),Z1583,Z2470,Z3475⟩,⟨Z901,(R u100 Z1868 100),(R u100 Z2681 100),Z3703⟩,⟨(R u21 Z1084 21),(R u57 Z2067 57),(R u121 Z2932 121),(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1441 u76 76) u91 91),Z2366,Z3261⟩,⟨(R u12 Z570 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z3522⟩,⟨Z936,(R u37 Z1911 37),(R (R Z2777 u53 53) u56 56),Z3794⟩,⟨(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2975 121),Z4115⟩⟩,⟨⟨(R u79 Z334 79),Z1504,Z2394,(R u120 Z3305 120)⟩,⟨(R u78 Z702 78),(R u100 Z1752 100),Z2593,Z3602⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),(R u120 Z2837 120),Z3868⟩,⟨Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3099,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1206 u56 56),Z2218,Z3104⟩,⟨(R Z375 u136 136),Z1518,Z2409,Z3317⟩,⟨(R u79 Z764 79),(R Z1763 u97 97),Z2607,Z3610⟩,⟨Z1017,(R Z1983 u167 167),(R u120 Z2842 120),Z3908⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2276,Z3168⟩,⟨(R u65 Z449 65),(R u78 Z1542 78),Z2429,Z3390⟩,⟨(R u79 Z812 79),(R u100 Z1846 100),Z2651,Z3665⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2045 120),(R u120 Z2910 120),Z4035⟩⟩,⟨⟨(R u65 Z127 65),Z1326,Z2343,Z3210⟩,⟨(R u78 Z504 78),(R u79 Z1599 79),Z2486,Z3495⟩,⟨Z920,(R u37 Z1879 37),(R u120 Z2686 120),Z3747⟩,⟨(R u85 Z1107 85),(R Z2086 u33 33),(R u121 Z2937 121),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1449 21),(R u78 Z2371 78),Z3293⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1656,(R (R Z2562 u58 58) u178 178),Z3548⟩,⟨Z968,(R u101 Z1934 101),(R u120 Z2794 120),Z3813⟩,⟨(R u85 Z1158 85),Z2156,(R u121 Z2980 121),Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4166,Z35,Z35⟩,(R u120 Z1217 120),Z2222,(R u57 Z3112 57)⟩,⟨Z401,(R Z1526 u14 14),Z2414,Z3322⟩,⟨(R u79 Z775 79),Z1785,(R (R Z2616 u59 59) u179 179),Z3632⟩,⟨Z1026,(R u101 Z1995 101),(R u120 Z2887 120),Z3917⟩⟩,⟨⟨Z88,(R (R Z1256 u17 17) u27 27),(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z463 12),(R u78 Z1546 78),Z2444,Z3417⟩,⟨Z883,(R u100 Z1857 100),(R u120 Z2674 120),Z3689⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2051 120),(R u57 Z2925 57),Z4042⟩⟩,⟨⟨Z139,Z1338,(R Z2354 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),Z1609,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3501⟩,⟨Z924,(R u101 Z1895 101),(R u120 Z2691 120),Z3754⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u121 Z2941 121),Z4070⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1464 21),(R u78 Z2375 78),(R u120 Z3298 120)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1729,(R (R Z2567 u58 58) u178 178),Z3557⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1941 101),(R Z2804 u117 117),Z3820⟩,⟨(R u85 Z1168 85),Z2166,(R u121 Z3027 121),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1221 120),(R u100 Z2254 100),(R u121 Z3137 121)⟩,⟨Z405,(R u78 Z1532 78),(R u79 Z2418 79),Z3327⟩,⟨(R u12 Z795 12),(R u100 Z1797 100),Z2639,Z3639⟩,⟨Z1037,Z2009,(R u120 Z2898 120),Z4023⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1282 u81 81) u91 91),(R u101 Z2317 101),Z3192⟩,⟨(R u12 Z475 12),(R (R Z1574 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3443⟩,⟨Z898,(R u100 Z1865 100),(R u120 Z2678 120),Z3694⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2056 100) 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4049⟩⟩,⟨⟨(R u12 Z152 12),Z1433,Z2361,Z3258⟩,⟨(R u79 Z556 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2544,Z3517⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),Z2770,Z3769⟩,⟨(R u21 Z1131 21),Z2124,(R u121 Z2945 121),Z4077⟩⟩,⟨⟨(R Z296 u69 69),Z1496,Z2387,Z3302⟩,⟨(R u78 Z651 78),(R u100 Z1749 100),Z2590,Z3598⟩,⟨Z995,(R u37 Z1960 37),Z2825,Z3825⟩,⟨Z1187,Z2170,(R u121 Z3039 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1225,Z2261,(R u121 Z3150 121)⟩,⟨(R u1 Z417 1),(R u78 Z1538 78),Z2425,Z3357⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1801 100),Z2644,Z3649⟩,⟨Z1041,(R (R Z2034 u36 36) u56 56),(R u120 Z2906 120),Z4027⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2332,Z3206⟩,⟨(R u78 Z492 78),(R u79 Z1587 79),Z2482,Z3488⟩,⟨Z903,(R u100 Z1869 100),Z2682,Z3742⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R u121 Z2933 121),(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z173,(R (R Z1443 u76 76) u91 91),Z2367,Z3262⟩,⟨(R u12 Z576 12),Z1637,Z2551,Z3524⟩,⟨Z943,(R u37 Z1912 37),(R u120 Z2790 120),Z3795⟩,⟨(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2976 121),Z4116⟩⟩,⟨⟨(R u79 Z335 79),Z1507,Z2399,Z3306⟩,⟨(R u78 Z718 78),(R u100 Z1753 100),Z2594,Z3603⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1971 37),(R u120 Z2838 120),Z3901⟩,⟨Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3100,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4152,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1213,Z2219,Z3105⟩,⟨(R Z377 u136 136),(R Z1521 u14 14),Z2411,Z3318⟩,⟨(R u79 Z771 79),Z1765,Z2610,Z3611⟩,⟨Z1018,(R u101 Z1985 101),Z2849,Z3909⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1242 57),(R u37 Z2278 37),Z3178⟩,⟨Z455,(R u78 Z1543 78),Z2435,Z3412⟩,⟨(R u79 Z813 79),(R u100 Z1848 100),Z2656,Z3666⟩,⟨(R u85 Z1060 85),(R u100 Z2048 100),(R u120 Z2911 120),Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1335,Z2346,Z3211⟩,⟨Z505,(R Z1601 u91 91),Z2487,Z3496⟩,⟨Z921,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u100 Z2687 100),Z3749⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z2938 121),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1452 21),Z2372,Z3294⟩,⟨Z618,Z1657,(R (R Z2563 u58 58) u178 178),Z3550⟩,⟨Z969,(R u101 Z1936 101),(R u120 Z2795 120),Z3816⟩,⟨(R u85 Z1159 85),Z2161,(R u121 Z2981 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4167,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u120 Z1218 120),Z2250,(R u57 Z3117 57)⟩,⟨Z402,Z1527,(R u79 Z2415 79),Z3323⟩,⟨(R u79 Z776 79),(R (R Z1787 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3633⟩,⟨Z1029,(R u101 Z1996 101),(R u120 Z2888 120),Z4017⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z469,Z1553,Z2450,Z3427⟩,⟨Z894,(R u100 Z1858 100),Z2675,Z3690⟩,⟨Z1076,(R u120 Z2053 120),(R u57 Z2926 57),Z4043⟩⟩,⟨⟨Z141,Z1339,Z2356,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),Z1614,(R u121 Z2516 121),Z3503⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 (R u100 Z2692 100) 120),Z3755⟩,⟨Z1128,(R u121 Z2106 121),(R u121 Z2942 121),Z4071⟩⟩,⟨⟨(R u78 Z287 78),(R Z1470 u157 157),Z2382,(R u120 Z3299 120)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1732,Z2586,Z3559⟩,⟨Z989,Z1957,Z2806,Z3821⟩,⟨(R u85 Z1169 85),Z2167,(R u121 Z3028 121),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1222,Z2255,(R u121 Z3138 121)⟩,⟨(R u1 Z408 1),Z1533,Z2420,Z3328⟩,⟨(R u12 Z796 12),(R u100 Z1798 100),Z2641,Z3641⟩,⟨Z1038,Z2011,(R u120 Z2899 120),Z4024⟩⟩,⟨⟨(R u1 Z102 1),Z1288,Z2325,Z3200⟩,⟨Z479,(R (R Z1579 u15 15) u27 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩,⟨Z899,(R u100 Z1866 100),(R u120 (R u100 Z2679 100) 120),Z3696⟩,⟨(R u21 Z1081 21),(R u120 Z2057 120),(R u121 Z2930 121),(R (R Z4050 u27 27) u91 91)⟩⟩,⟨⟨(R u12 Z155 12),Z1435,(R u78 Z2362 78),Z3259⟩,⟨(R u12 Z566 12),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2545,Z3519⟩,⟨(R Z932 u81 81),(R u37 Z1908 37),Z2771,Z3773⟩,⟨(R u21 Z1133 21),Z2126,(R u121 Z2973 121),Z4078⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1500,Z2388,Z3303⟩,⟨(R u79 Z656 79),(R u100 Z1750 100),Z2591,Z3599⟩,⟨Z1001,(R u37 Z1961 37),(R (R Z2829 u53 53) u56 56),Z3854⟩,⟨Z1188,Z2181,Z3052,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1226 120),(R u100 Z2263 100),(R Z3155 u117 117)⟩,⟨(R u1 Z420 1),Z1539,(R u79 Z2426 79),Z3359⟩,⟨(R u79 (R u78 Z806 78) 79),Z1808,Z2645,Z3651⟩,⟨(R u21 Z1044 21),(R u100 Z2042 100),(R u120 Z2907 120),Z4032⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2335,Z3207⟩,⟨Z495,Z1588,Z2483,Z3489⟩,⟨(R Z904 u17 17),(R u100 Z1870 100),(R u100 Z2683 100),Z3743⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R u121 Z2934 121),(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1444 u76 76) u91 91),(R u78 Z2368 78),Z3263⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1653,Z2553,Z3525⟩,⟨Z946,(R u37 Z1913 37),(R u120 Z2791 120),Z3800⟩,⟨(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121),Z4117⟩⟩,⟨⟨(R u79 Z346 79),Z1511,(R Z2404 u15 15),(R u120 Z3307 120)⟩,⟨(R u78 Z720 78),(R u100 Z1754 100),Z2597,Z3604⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1972 37),(R u120 Z2839 120),(R (R Z3902 u27 27) u91 91)⟩,⟨Z1196,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3101,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
