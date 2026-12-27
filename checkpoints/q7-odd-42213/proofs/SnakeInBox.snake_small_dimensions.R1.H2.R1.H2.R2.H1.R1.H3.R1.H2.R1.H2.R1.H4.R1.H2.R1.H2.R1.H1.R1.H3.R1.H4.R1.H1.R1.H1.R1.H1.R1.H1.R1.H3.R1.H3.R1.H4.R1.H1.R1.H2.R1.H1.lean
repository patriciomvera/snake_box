import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2728679 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (lf 7449468943) (lf 1712209) (lf 3195139)) (node (node (lf 9961593105863934074886) (lf 136354877866086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12886393012) (lf 8255135771) (lf 3473719)) (node (lf 102815008792731) (lf 11806208975238779502624) (lf 131407143297191) (lf 3244397)) (node (lf 125906229502117) (lf 12101532526851584983048) (lf 2023651) (lf 100066161770526))) (node (node (node (lf 11074084997) (lf 16643981379) (lf 11074084997) (lf 11074084997)) (lf 11215908654132681342992) (lf 5704933395) (lf 3293455)) (node (lf 7674638256168252833928) (lf 1548349) (lf 138553096569036) (lf 3375433)) (node (lf 52231030448159) (lf 55530505183301) (lf 909419) (lf 3473785)) (node (lf 127005875298439) (lf 630851) (lf 16980549813) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (lf 12282405043) (lf 22817710148) (lf 3490077)) (node (lf 810733704834072708) (lf 106115557138605) (lf 122609976598687) (lf 3424597)) (node (lf 1318945) (lf 125908377182341) (lf 139104127590605) (lf 86871082516496)) (node (lf 483373) (lf 1925339) (lf 8523849851) (lf 125356405981236))) (node (node (node (lf 4899086345) (lf 14362329174) (lf 4899086345) (lf 4899086345)) (lf 1499191) (lf 135804250415255) (lf 3326251)) (node (lf 118208171532435) (lf 69823216705591) (lf 13134550210374361710628) (lf 3408225)) (node (lf 106113677910173) (lf 127007486189767) (lf 15973843120) (lf 10469269532)) (node (lf 7315234829) (lf 1695823) (lf 8523604031) (lf 12214689846)))) (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 53331750395921) (lf 3293443)) (node (node (lf 113809185431687) (lf 16644923512) (lf 113809185431687) (lf 113809185431687)) (lf 4228358203) (lf 1794203) (lf 3277119)) (node (lf 1286173) (lf 12953559201) (lf 1108012517094375590) (lf 3211631)) (node (lf 125356406571173) (lf 119310502125765) (lf 2056403) (lf 117658348077086))) (node (node (node (lf 13221601413) (lf 1032259) (lf 13221601413) (lf 13221601413)) (lf 106114751766673) (lf 14430150867) (lf 3277079)) (node (lf 10109185075051814371347) (lf 35738221977629) (lf 53332690034775) (lf 3539273)) (node (lf 86441664369572614550798358) (lf 55531042086981) (lf 1958123) (lf 3219847)) (node (lf 2617548809) (lf 745551) (lf 16712130791) (lf 1925155))) (node (node (node (lf 11208351879) (lf 14227955796) (lf 11208351879) (lf 11208351879)) (lf 837769598330101906) (lf 14295802005) (lf 3211553)) (node (lf 3691175955) (lf 139101174472877) (lf 6510338081) (lf 3359063)) (node (lf 4362346527) (lf 1630279) (lf 69826438291535) (lf 13087408144)) (node (lf 10994736881380318609442) (lf 7315529805) (lf 16980599003) (lf 136351522422836))) (node (node (node (lf 79174032212100) (lf 1925216) (lf 79174032212100) (lf 79174032212100)) (lf 1396146124410372118) (lf 9076798002144061571222) (lf 3244337)) (node (lf 118209782145159) (lf 69823216607263) (lf 130307497435301) (lf 3539297)) (node (lf 303139) (lf 127007083520135) (lf 1007715) (lf 10469531676)) (node (lf 15906250925) (lf 7449731143) (lf 8523849849) (lf 12214845494)))) (node (node (node (node (lf 106662426886276) (lf 786499) (lf 106662426886276) (lf 106662426886276)) (lf 16040583343) (lf 14027448465) (lf 3457285)) (node (node (lf 927837190414786694) (lf 1925246) (lf 927837190414786694) (lf 927837190414786694)) (lf 8254873627) (lf 16846119067) (lf 3178821)) (node (lf 1279055281669775372) (lf 680003) (lf 7047274597) (lf 3359091)) (node (lf 3691372583) (lf 119310502109321) (lf 1728691) (lf 136350046027806))) (node (node (node (lf 7231862348606289805445) (lf 13422559304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 864788446912544912) (lf 14430134419) (lf 3473689)) (node (lf 14161240211) (lf 68723570810909) (lf 53332690001951) (lf 3293515)) (node (lf 87421577519247) (lf 97926681079912863791333380) (lf 13429720636300764741676) (lf 3539325)) (node (lf 3288637449) (lf 12175328519692063703106) (lf 16577781943) (lf 100067638165556))) (node (node (node (lf 7305658333200028598407) (lf 14228111444) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3457321)) (node (lf 5838725143) (lf 139100905971869) (lf 106993846205060452603936802) (lf 3539287)) (node (lf 4362346525) (lf 47833655336967) (lf 16040911055) (lf 9664462864)) (node (lf 1532079) (lf 7315496973) (lf 2072701) (lf 12214362166))) (node (node (node (lf 86321394720901) (lf 126459138850916) (lf 86321394720901) (lf 86321394720901)) (lf 12819292327) (lf 119311441764553) (lf 3375413)) (node (lf 18790662152) (lf 106115691372719) (lf 1099004218327990436) (lf 3539301)) (node (lf 1351717) (lf 8486430125394151096454) (lf 811059) (lf 117658213859356)) (node (lf 15906349229) (lf 14966989007) (lf 8523817025) (lf 116561118134336)))) (node (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 4362477615) (lf 941365585509941392) (lf 3383707)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 16980287693) (lf 3342661)) (node (lf 10805813389) (lf 1728707) (lf 8121032805) (lf 3252619)) (node (lf 6912532487) (lf 972888033719779464) (lf 16712114389) (lf 12214255651))) (node (node (node (lf 4764803079) (lf 15772221512) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 186922681647172) (lf 3277083)) (node (lf 117110136283283) (lf 139101174472891) (lf 69825364418639) (lf 3244369)) (node (lf 8191210140627843104918) (lf 117111478853765) (lf 15906676909) (lf 3506559)) (node (lf 1333122667527847972) (lf 1695939) (lf 16712130777) (lf 109963242962996))) (node (node (node (lf 73733) (lf 14362173526) (lf 73733) (lf 73733)) (lf 12148170917) (lf 12617996332616565440534) (lf 3195179)) (node (lf 47832446984211) (lf 1564735) (lf 57731139018789) (lf 3277151)) (node (lf 6509830161) (lf 98530627489893313900199942) (lf 1076488969238724782) (lf 136349106503696)) (node (lf 4094042157) (lf 1679557) (lf 16980484285) (lf 117659958689846))) (node (node (node (lf 112711552868493) (lf 138553766936676) (lf 112711552868493) (lf 112711552868493)) (lf 12953510069) (lf 119311374647496) (lf 3506485)) (node (lf 50029859676187) (lf 105015642808479) (lf 13208364209916567371846) (lf 3506535)) (node (lf 6778429477) (lf 40136939708425) (lf 2007267) (lf 136349911810076)) (node (lf 4228259887) (lf 13893165199) (lf 8120967233) (lf 126456722931776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885934144) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122137102) (lf 53331750412361) (lf 3227907)) (node (node (lf 9961593105864873598982) (lf 138553901154406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16644489396) (lf 1827035) (lf 3506487)) (node (lf 120407194837147) (lf 12953575613) (lf 1108016365720846534) (lf 3309933)) (node (lf 125905692565637) (lf 12101532530700077023240) (lf 2023635) (lf 105563719991326))) (node (node (node (lf 13221568645) (lf 16644595832) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 6107619411) (lf 3457297)) (node (lf 1204243) (lf 33539064504349) (lf 119860996178076) (lf 3408201)) (node (lf 34636696870935) (lf 55531042054213) (lf 876643) (lf 3506553)) (node (lf 100067236438150) (lf 745549) (lf 16443547861) (lf 786467))) (node (node (node (lf 11208302727) (lf 14227865684) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 14564368595) (lf 3522845)) (node (lf 954862087519248530) (lf 106115557138589) (lf 122610177982670) (lf 3473749)) (node (lf 2214846493) (lf 7822338331541218279556) (lf 139104127590573) (lf 98965710602256)) (node (lf 876589) (lf 1053962173398220994) (lf 8389615707) (lf 126455917625396))) (node (node (node (lf 598025) (lf 15301640288) (lf 598025) (lf 598025)) (lf 34638307680295) (lf 118211661586583) (lf 3408175)) (node (lf 118209782145171) (lf 34638307647519) (lf 13134568224772871192612) (lf 3440993)) (node (lf 106113677910161) (lf 113812943986823) (lf 130857723101360) (lf 98966515908636)) (node (lf 11879686309) (lf 5436465223) (lf 69827243532351) (lf 15772074038)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 53331750363153) (lf 3326211)) (node (node (lf 96217938927759) (lf 16912449643) (lf 96217938927759) (lf 96217938927759)) (lf 4094124083) (lf 14967070931) (lf 3350935)) (node (lf 1279039888305635340) (lf 869299194305052832) (lf 1108016365720617126) (lf 3285391)) (node (lf 125355869642884) (lf 119311039013063) (lf 2056371) (lf 10603986974))) (node (node (node (lf 11074183301) (lf 1597566) (lf 11074183301) (lf 11074183301)) (lf 12953460909) (lf 14698586323) (lf 3375385)) (node (lf 10134659219) (lf 68723839311925) (lf 69825498701915) (lf 3162443)) (node (lf 86441664369572614550765582) (lf 55530505150469) (lf 1925347) (lf 3391869)) (node (lf 7046750245) (lf 876623) (lf 16712130775) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 15772319828) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 9002984002601856041108) (lf 3227943)) (node (lf 5838659603) (lf 139101174472861) (lf 1585320401457250336) (lf 3408215)) (node (lf 6509830175) (lf 47834058006599) (lf 69826438291503) (lf 109960827043856)) (node (lf 1433773) (lf 5436448781) (lf 16980598971) (lf 138550545711156))) (node (node (node (lf 109960357789828) (lf 16643981408) (lf 109960357789828) (lf 109960357789828)) (lf 1396149973036613654) (lf 9076770979996205891734) (lf 3260721)) (node (lf 819742003734659206) (lf 96114251527134608856825886) (lf 1099008066820260036) (lf 3342691)) (node (lf 319523) (lf 127008023109831) (lf 1007699) (lf 13087506460)) (node (lf 12684992677) (lf 5302181903) (lf 8523849825) (lf 12885450816)))) (node (node (node (node (lf 872488965) (lf 1597536) (lf 872488965) (lf 872488965)) (lf 16040452239) (lf 14027432137) (lf 3482023)) (node (node (lf 82208726765350394861289480) (lf 138555109113976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12819341499) (lf 16980336853) (lf 3195205)) (node (lf 10805813403) (lf 811075) (lf 66527500755017) (lf 3391859)) (node (lf 6912598055) (lf 972891882211819716) (lf 9224480056518695862450) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 125357748158536) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 14698569875) (lf 3490073)) (node (lf 7748434236364146507923) (lf 95509714830349899919622172) (lf 69825498701903) (lf 3342667)) (node (lf 122606218076303) (lf 117111747322053) (lf 13429788191944845393964) (lf 3359103)) (node (lf 7046733833) (lf 1695949) (lf 16577650871) (lf 105565196386356))) (node (node (node (lf 1122313) (lf 14362083414) (lf 1122313) (lf 1122313)) (lf 169328817643570) (lf 1540282755446358038) (lf 3506473)) (node (lf 3691175943) (lf 139100905906333) (lf 15504023779) (lf 3162463)) (node (lf 6509830173) (lf 56629748359175) (lf 16040911023) (lf 125353990062096)) (node (lf 1925295) (lf 14027432133) (lf 1711436586065690684) (lf 13087719478))) (node (node (node (lf 95117487743109) (lf 15301697636) (lf 95117487743109) (lf 95117487743109)) (lf 12819292311) (lf 136903762043093) (lf 3391797)) (node (lf 153933775552520) (lf 106115691372703) (lf 9003074083391570215076) (lf 3359079)) (node (lf 3557138469) (lf 8486466157489704943750) (lf 679987) (lf 10469769244)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 8523620417) (lf 117660629778496)))) (node (node (node (node (lf 9592613182895642705925) (lf 15436636262) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 3288719377) (lf 1728595) (lf 3178765)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 14295867549) (lf 3211591)) (node (lf 10537312397) (lf 1859779) (lf 7047258185) (lf 3375481)) (node (lf 56628540137479) (lf 972891882211819656) (lf 16712114357) (lf 12885426211))) (node (node (node (lf 2617368583) (lf 136352864600136) (lf 2617368583) (lf 2617368583)) (lf 3959873587) (lf 22817710162) (lf 3293467)) (node (lf 99516339626117) (lf 103916399665309) (lf 69825364418591) (lf 3342673)) (node (lf 8191210140627843104910) (lf 125907571875973) (lf 16980484301) (lf 3539327)) (node (lf 1333122666856742920) (lf 1794255) (lf 16712114393) (lf 116560312827956))) (node (node (node (lf 4899020805) (lf 15772336214) (lf 4899020805) (lf 4899020805)) (lf 12685058213) (lf 119311441748167) (lf 3244331)) (node (lf 47832447049751) (lf 35738356211743) (lf 59930162274341) (lf 3318163)) (node (lf 6510092321) (lf 98531217785703672605851654) (lf 16040960209) (lf 138548129792016)) (node (lf 7315267629) (lf 15906480325) (lf 1139548161054703804) (lf 12214599734))) (node (node (node (lf 918820095555379332) (lf 15301853284) (lf 918820095555379332) (lf 918820095555379332)) (lf 16711606453) (lf 136354006221012) (lf 3522869)) (node (lf 10404369013426501156891) (lf 864796144299327662) (lf 13208364209916567371814) (lf 3539303)) (node (lf 6778298373) (lf 44535120453641) (lf 2007251) (lf 138548935098396)) (node (lf 7449485359) (lf 16040845519) (lf 1729451534465302592) (lf 12885778496))))) (node (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 53331750412305) (lf 3252619)) (node (node (lf 87420906365063) (lf 15436071014) (lf 87420906365063) (lf 87420906365063)) (lf 16644571316) (lf 1794259) (lf 3522871)) (node (lf 120409073901723) (lf 12953575601) (lf 1108016365720846502) (lf 3342701)) (node (lf 125906229436549) (lf 12101532530700077006856) (lf 2023603) (lf 109961766567966))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (lf 12953460911) (lf 5839151123) (lf 3358995)) (node (lf 1812127763) (lf 68723570860085) (lf 138553096503452) (lf 3457353)) (node (lf 52231030431771) (lf 46734143692805) (lf 1007723) (lf 3539321)) (node (lf 126455515504774) (lf 876621) (lf 16443547829) (lf 15301640227))) (node (node (node (lf 13355786375) (lf 125358553464916) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 14564368581) (lf 3359007)) (node (lf 1237015) (lf 139101174472885) (lf 122610177917086) (lf 3490133)) (node (lf 53328528793629) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 100065222246416)) (node (lf 385059) (lf 1679437) (lf 8389615675) (lf 12080472116))) (node (node (node (lf 110510650499207) (lf 15435874400) (lf 110510650499207) (lf 110510650499207)) (lf 1396149973036711974) (lf 9076798002144061571270) (lf 3178801)) (node (lf 118208171532423) (lf 69823216672815) (lf 13134568226422339960868) (lf 3490145)) (node (lf 106113677893777) (lf 127008023060679) (lf 15973613744) (lf 100066027552796)) (node (lf 12685025453) (lf 7449747535) (lf 69826438225983) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 12396576851988690042896) (lf 3350935)) (node (node (lf 113810124972175) (lf 16913358972) (lf 113810124972175) (lf 113810124972175)) (lf 4228341787) (lf 14967070875) (lf 3522881)) (node (lf 1279055281669775386) (lf 565315) (lf 66527500755045) (lf 3309935)) (node (lf 125356406513796) (lf 119310502125705) (lf 1859795) (lf 125354929586206))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 11879686289) (lf 14295916691) (lf 3408153)) (node (lf 10403111059) (lf 33538661785629) (lf 53332690001999) (lf 3195211)) (node (lf 122606352326811) (lf 55531042021381) (lf 2056427) (lf 3416479)) (node (lf 3288653833) (lf 745539) (lf 16712130743) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 1761367) (lf 3375401)) (node (lf 2080563207) (lf 103915996946589) (lf 1859683) (lf 3473751)) (node (lf 53328528793617) (lf 56630151028807) (lf 13503516619794991923246) (lf 116557896908816)) (node (lf 1532077) (lf 7315497029) (lf 16846119099) (lf 12080627764))) (node (node (node (lf 24740152582149) (lf 16912449632) (lf 24740152582149) (lf 24740152582149)) (lf 12282388647) (lf 9076798002144061472918) (lf 3309873)) (node (lf 2214780937) (lf 106115691405495) (lf 1099008066820260004) (lf 3391845)) (node (lf 417827) (lf 127008023044231) (lf 1007667) (lf 109961632350236)) (node (lf 11611185293) (lf 7449862223) (lf 8523849793) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715618958) (lf 14027432081) (lf 3514795)) (node (node (lf 97317584773261) (lf 16644030584) (lf 97317584773261) (lf 97317584773261)) (lf 16845873339) (lf 14698586269) (lf 3227973)) (node (lf 103914386186381) (lf 1614019) (lf 8121032807) (lf 3506547)) (node (lf 3691307015) (lf 7969930299079227113608) (lf 16980582645) (lf 10604232734))) (node (node (node (lf 1543577607) (lf 126457259802696) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 8043744303020015894674) (lf 3522841)) (node (lf 99516339626131) (lf 106115557187765) (lf 69825498701855) (lf 3178833)) (node (lf 7010483411371519295630) (lf 125907840344261) (lf 16980484325) (lf 3383707)) (node (lf 7046832137) (lf 1679555) (lf 2039929) (lf 12080144436))) (node (node (node (lf 73735) (lf 125358687682646) (lf 73735) (lf 73735)) (lf 169328347856932) (lf 1540278906820018198) (lf 3522857)) (node (lf 5838659591) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 3211615)) (node (lf 53328528777233) (lf 56630687948871) (lf 16040714415) (lf 126453501706256)) (node (lf 128655344124076) (lf 1712333) (lf 16980599021) (lf 109963377180726))) (node (node (node (lf 95118293082253) (lf 15772450916) (lf 95118293082253) (lf 95118293082253)) (lf 12282290327) (lf 136903762043081) (lf 3424565)) (node (lf 18790744072) (lf 106115691307167) (lf 1099008066820014244) (lf 3408231)) (node (lf 6778363941) (lf 1646665) (lf 1666398938913718322) (lf 125354795368476)) (node (lf 1433647) (lf 14966972615) (lf 8389599329) (lf 12885688384)))) (node (node (node (node (lf 9463472261) (lf 876611) (lf 9463472261) (lf 9463472261)) (lf 4362477613) (lf 5839167571) (lf 3244301)) (node (lf 7674638256168252850316) (lf 16845856923) (lf 16980287645) (lf 3227975)) (node (lf 6936696433977169445004) (lf 1613893) (lf 8121032777) (lf 3408249)) (node (lf 88859811120685952352403462) (lf 972891882211803272) (lf 16980549861) (lf 13422362659))) (node (node (node (lf 2617434119) (lf 138551887888456) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 186922681647172) (lf 3391773)) (node (lf 117110136348821) (lf 139100906021045) (lf 105785658223678075989245982) (lf 3375445)) (node (lf 8191210140627843072142) (lf 125908377247941) (lf 16980484269) (lf 3244417)) (node (lf 1333122667527847944) (lf 1925327) (lf 136905708437720) (lf 117659824472116))) (node (node (node (lf 139273) (lf 136353804124246) (lf 139273) (lf 139273)) (lf 12148056213) (lf 122610110881991) (lf 3260715)) (node (lf 47832446984199) (lf 69823350956087) (lf 13134568226422340206660) (lf 3342687)) (node (lf 87046201075363972919820304) (lf 98531217821735768159698950) (lf 16040960177) (lf 9664708624)) (node (lf 4094009381) (lf 13758931085) (lf 8523735135) (lf 125356540198966))) (node (node (node (lf 918828892453707908) (lf 15435915366) (lf 918828892453707908) (lf 918828892453707908)) (lf 16711688375) (lf 136354006204616) (lf 3359031)) (node (lf 10404369013426501148690) (lf 1581121) (lf 13208337187768711561254) (lf 3178861)) (node (lf 55528894275589) (lf 44535120437257) (lf 2007219) (lf 10470015004)) (node (lf 4228243495) (lf 14966972559) (lf 3162371) (lf 15772155968))))) (node (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 53331750395977) (lf 3260675)) (node (node (lf 96216999387271) (lf 16643981419) (lf 96216999387271) (lf 96216999387271)) (lf 1531963) (lf 2056411) (lf 3244349)) (node (lf 981871590655615122) (lf 12953559217) (lf 1071983720075411622) (lf 3162479)) (node (lf 98967590576260) (lf 114912455614661) (lf 2056419) (lf 116558836432926))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 11879702673) (lf 6107586579) (lf 3162391)) (node (lf 5570224147) (lf 35738221977645) (lf 1826911) (lf 3490121)) (node (lf 52231030431767) (lf 55530236715013) (lf 1941739) (lf 3187075)) (node (lf 3288653861) (lf 647235) (lf 16443416757) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 126458065109076) (lf 10134610055) (lf 10134610055)) (lf 12550856883) (lf 14564368533) (lf 3490079)) (node (lf 2080563219) (lf 106115557073053) (lf 6510338129) (lf 3539285)) (node (lf 2214846481) (lf 8412670172895966150788) (lf 1957999) (lf 105562780467216)) (node (lf 876591) (lf 5436448837) (lf 8255135803) (lf 15772057652))) (node (node (node (lf 110510650499205) (lf 876640) (lf 110510650499205) (lf 110510650499205)) (lf 1396149973036711958) (lf 8191327264458147414166) (lf 3211569)) (node (lf 118209782210711) (lf 69823216672799) (lf 125909316706469) (lf 3514795)) (node (lf 88521290514576) (lf 118210990497927) (lf 15839396016) (lf 105563585773596)) (node (lf 11879686285) (lf 6375989319) (lf 14093884496544365527102) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 12819226767) (lf 14027448521) (lf 3416479)) (node (node (lf 927828394321764486) (lf 1032299) (lf 927828394321764486) (lf 927828394321764486)) (lf 8254906427) (lf 14698569883) (lf 3547567)) (node (lf 10478020867438799962124) (lf 581699) (lf 57731273498697) (lf 3482023)) (node (lf 1368103) (lf 119311039013061) (lf 1859763) (lf 126454441230366))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 12953460881) (lf 14698602707) (lf 3424537)) (node (lf 12013756563) (lf 68723570810925) (lf 69825498701911) (lf 3244363)) (node (lf 88521357582479) (lf 97926090784102505085681668) (lf 1941613) (lf 3441021)) (node (lf 7046750217) (lf 876635) (lf 16577781975) (lf 1032227))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 1387141674136125476) (lf 52232641372183) (lf 3408169)) (node (lf 3691241495) (lf 139100905971885) (lf 6913040483) (lf 3490135)) (node (lf 2214830097) (lf 56630687899719) (lf 13503584176538449985582) (lf 117657408552976)) (node (lf 1925293) (lf 5167947789) (lf 1135045110511911098) (lf 105565330604086))) (node (node (node (lf 9887797121270329483268) (lf 1032288) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282388631) (lf 9076798001593970114710) (lf 3326257)) (node (lf 18790744086) (lf 106115691405471) (lf 1062975421309026468) (lf 3457381)) (node (lf 811043) (lf 7896134315035445444742) (lf 811091) (lf 116558702215196)) (node (lf 15906218149) (lf 14027448519) (lf 8523817057) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 14027399313) (lf 3547567)) (node (node (lf 6493974569610265067656) (lf 16912466044) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 16980336797) (lf 3293509)) (node (lf 10537361549) (lf 1630403) (lf 7047274569) (lf 3539315)) (node (lf 6912663591) (lf 936859236700815496) (lf 16712114405) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 13422649416) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 1744981) (lf 3244315)) (node (lf 117108525670547) (lf 106115557187741) (lf 69825364451415) (lf 3211601)) (node (lf 8191075032088930599054) (lf 125908377215173) (lf 15906676941) (lf 3408255)) (node (lf 1333091880531165192) (lf 1925325) (lf 25233924200) (lf 13087703092))) (node (node (node (lf 1140924421) (lf 126458199326806) (lf 1140924421) (lf 1140924421)) (lf 169328817643556) (lf 1540282755446259734) (lf 3162411)) (node (lf 5838921751) (lf 9298023808194401632412) (lf 1876069) (lf 3244383)) (node (lf 4362346513) (lf 56630687883271) (lf 131407143362735) (lf 15771762704)) (node (lf 3288703013) (lf 15906513101) (lf 16980598973) (lf 116560447045686))) (node (node (node (lf 112710479126669) (lf 136354743648356) (lf 112710479126669) (lf 112710479126669)) (lf 9076653868811560468630) (lf 136903762026697) (lf 3473717)) (node (lf 32437673631771) (lf 105015911309471) (lf 1892455) (lf 3457383)) (node (lf 3557072901) (lf 44535120453701) (lf 2023669) (lf 126454307012636)) (node (lf 3288719399) (lf 16040714439) (lf 8389402689) (lf 125357211287616)))) (node (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 3288702993) (lf 6107603027) (lf 3211535)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 16980222109) (lf 3342663)) (node (lf 1302559) (lf 46734412161093) (lf 893035) (lf 3449251)) (node (lf 127005875364007) (lf 647245) (lf 16980549845) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 13422805064) (lf 4764917767) (lf 4764917767)) (lf 3959840787) (lf 186922681647172) (lf 3440925)) (node (lf 117110136283269) (lf 139100906021021) (lf 122610245099679) (lf 3391829)) (node (lf 8191210140077751713934) (lf 125907840311429) (lf 15906480301) (lf 85771570872336)) (node (lf 1333122667527831560) (lf 1794243) (lf 2056315) (lf 12080382004))) (node (node (node (lf 4899086345) (lf 138552827412566) (lf 4899086345) (lf 4899086345)) (lf 9002857884217955877012) (lf 119311441649815) (lf 3309867)) (node (lf 84023517546408279781031942) (lf 69823350956079) (lf 13134568226422340206628) (lf 3375457)) (node (lf 88521357631633) (lf 118211393167559) (lf 15973843152) (lf 86871887822876)) (node (lf 7315365933) (lf 1679501) (lf 8523735103) (lf 126456051843126))) (node (node (node (lf 43433863667727) (lf 15772467302) (lf 43433863667727) (lf 43433863667727)) (lf 16711688373) (lf 6376087579) (lf 3408183)) (node (lf 87421711769747) (lf 4362592305) (lf 127008828350631) (lf 3195245)) (node (lf 99517413499013) (lf 12101424440460528091144) (lf 2056439) (lf 98966650126366)) (node (lf 7449600047) (lf 8781650092566125265038) (lf 3187075) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114244cc34f08a1 0x114a1aac355095a 0x7b408e489b883a 0x1cb4376489d83d6) (w 0x18643648456913f 0x12c4450c0f30c56 0x229625884569147 0x1b22453c23504a5)) (q (w 0x15c413448a98e6a 0x185437b868309fa 0x115c36686cf0c26 0x184e1a78517032e) (w 0x18ac455c7350cf9 0x8d40778267115b 0x1cae396872a915f 0x13be277857909e9))) (q (q (w 0x724172819104c9 0xc30186050cb6 0x22c606b80ee89eb 0xf0c03e80890135) (w 0x22ce454862a8113 0x15cc22948b588a6 0x36c11a8266916f 0x22ee20e843a9173)) (q (w 0x11b2399c7350e65 0x112a233c4670b06 0x94a236c0bf0672 0x229245ec5730552) (w 0x14d43e048a581a2 0x14d442248bf8f96 0xb142ed48c1909e 0x166c2d088929187)))) (q (q (q (w 0xbbc17a81d4918b 0x1fbc23b87f085df 0x1cb431e48c78ffe 0x1b2439a86bc8c7b) (w 0x19d438f863e9193 0x93e12781111197 0x15d2466c7290d59 0x16f2388c6190e22)) (q (w 0x16a42de48cf8b32 0x19d638f867491a3 0x1b32028c36700a1 0x1afa469c6f70e1e) (w 0x14d427548d58e5a 0x1b9637386e491af 0xa46240829101f9 0x1b02240c36508d5))) (q (q (w 0x10fc31f86c18e3e 0xd9c23348d98222 0x237623f84ca91b7 0x95246fc67d04c9) (w 0x16ac43048e1846a 0x166c2ca87ca91c7 0x15f42c585da91cb 0x190630a864091cf)) (q (w 0x23a62ca859f1099 0xec432f86db0d61 0x16543e448eb8392 0x2e400848ed8b42) (w 0x724306866091df 0x23c62b884e08cc3 0x23ce24a849b0785 0x23d61cc83d30735))))) (q (q (q (q (w 0x4247bc72d0ce5 0x1b9c33c48239046 0x23ee12a88f98d8a 0x1c3c36148fd887a) (w 0x138421e88ff8dde 0x240e2b9843e9203 0x1c72482c6e70d89 0x1cd4379490791aa)) (q (w 0x242e24b83c29213 0x92232fc65f0391 0x243613f81a303a2 0x1cba487c2dd04d5) (w 0x2fc477472f8cea 0xe74010825e91df 0xccc24c83d505ae 0x10ac21683c30022))) (q (q (w 0x121c2c942d78b22 0xccc00883c3048a 0x23bc16b844b0672 0x121e16e826485af) (w 0x130a2c8c72d0c9d 0xcdc278448d891a 0x24462e6859291df 0xb5a489c217036d)) (q (w 0x68c0e581d111e6 0x166423b827f04f6 0x23ce2b9825285af 0x180a48ac4770b79) (w 0xc32d89178e32 0xaf416781d49233 0xc48b86ae857b 0x8d412842cf8762)))) (q (q (q (w 0x246e2578450922f 0x247635f872d0d45 0x75248fc23504c9 0x242a15fc2bf05a6) (w 0x5e4270490b893e 0x4dc14b82fa9243 0x18343054297827a 0x182e12280b285f7)) (q (w 0xec430d87270d55 0x10e42b784dc8c1b 0x248e30786bf0dda 0x173a492c2470b25) (w 0x118c48685930922 0x13c09d813d015a 0x118e37386ce8277 0x9b414044918d06))) (q (q (w 0x5e40dc46cf84b2 0x122c2e48592924f 0x14bc2b0448b8986 0x24a620085648987) (w 0x24ae2e4853b0785 0x1fba496c38b0ac9 0x16f2497c7f70646 0x14dc27549318b2e)) (q (w 0x24d6150830a9267 0x7a42af49378282 0x11cc2de41e98aca 0x8140d149398b32) (w 0x24f62f588609277 0x115c49fc49104d1 0x250625780d7046a 0xdbc4a1c3ef0ac9)))))) (q (q (q (q (q (w 0x68c102892d925a 0x2516027831704fa 0x8144a3c3171259 0x228a4a4c04f0346) (w 0x1b9c35348a381a2 0x25361c186531297 0x17ac4a7c5f71005 0x16f4280894512a3)) (q (w 0x185c31a49458b52 0x21424a9c0f50c6b 0x251449c89558bd6 0x16644aa49458b52) (w 0x25340dd4945928a 0xc8c21c494d8a36 0x1814301800292af 0x181630c88de8c07))) (q (q (w 0xdfa46fc59709d5 0x3d21bfc441123a 0x183c0a089598c5a 0x9540108673012e) (w 0x13c40b88187004e 0x20fc031837f063a 0x10041c583ef0832 0x8142b085650a6e)) (q (w 0x9f40d181cb0416 0x13c1a485970b7a 0xd94430495b8496 0x10ec191841d107e) (w 0x19e430a86c50882 0x256c43d817904aa 0x1b1627f85010b52 0x8d44adc27d0fd1)))) (q (q (q (w 0x25142fb88030d8a 0x10ec464891a8d8b 0x164435f48c9883a 0xc8c28d84410376) (w 0x10ea2c8c7f70fde 0x257612a89458ae6 0xc2a4afc6730d7e 0x1b124b0c209040a)) (q (w 0xf5c2a246c58bd6 0xe021ebc5610aca 0x130c26e45458a36 0x10e40de856f042e) (w 0x185435f86ed0ca6 0x130e35186a70c1e 0x17ac3e6827f129d 0x1a9e08081388c2b))) (q (q (w 0x3ca30ac6c50c29 0xf4c1a146c580ba 0x10bc48846ed805e 0x1516031854492c7) (w 0x25963dc83230f81 0x259e3ee83230fa9 0x25a618e84f112c9 0x1a1232ac6170ca9)) (q (w 0x185c33d46858c2e 0x72233dc8e10c2f 0xc7427849199232 0x1afc4af844102e2) (w 0x196e32d81c892d7 0x752357c6af0761 0xaec0ea42b5856a 0x172c49242bb859a))))) (q (q (q (q (w 0x7a410281d50346 0x18c1bf42cd8aca 0x116c19182cd0802 0x16542de889110f6) (w 0x140402785a90692 0xd9441f889709fe 0x25be29a84ec92db 0x1cb431649718b2e)) (q (w 0x237a4bac67312e7 0x25c416685350dda 0x225c2de845b1122 0x16a418b896d0b2e) (w 0x10dc27f8501009e 0xf641a146ed86ca 0x1a8a4b6c8df005e 0x25de2728971913e))) (q (q (w 0x6224bcc3d50abd 0x25e24bdc25b03d6 0x172429683c30a76 0xc5c17e86cf0b26) (w 0x18c2c8497d8b2a 0x25fe0e581a28b23 0x260613f827d0312 0x10dc0c7896d0b22)) (q (w 0x25dc1c0459182e2 0x1fdc49780630a36 0x24324bbc1711302 0x9643678187000e) (w 0x17242c986cf84da 0x7bc4bb85410786 0x25f42c885270a5e 0x16540278349062e)))) (q (q (q (w 0x1b3c49585928a83 0x16542d4883903de 0x242c4bc84a28b23 0x25b44bd85db0b92) (w 0x116c2a088390b22 0x13c2d483170b7a 0xd9421b84ff0a02 0x9522a0c59506d6)) (q (w 0x164633986bf1206 0x193a367c15f0141 0xb9c4574903913e 0x17cc3d948af819e) (w 0x1a9638786a4921b 0x2bc124492b8c62 0x92648e843c815f 0x11024b6c14b115d))) (q (q (w 0x1e124bbc60f0d7e 0x25e60a0814b027a 0x9aa2a1c54309d9 0x4fc3c2497b819e) (w 0x9fc3dc80af115e 0x17242c985f30fde 0x25e42b0853b0786 0x7441058209040a)) (q (w 0x20e42ca81a30faa 0x17241ea83c292f3 0xb344bc826d0b26 0x16f422e845f08b6) (w 0x13c2d483171072 0xdac1b284ff0a02 0xf5416649798b2a 0x25f62e483c3009e))))))) (q (q (q (q (q (q (w 0xc5c13685930a5a 0x13fc28085a90b2a 0x116c2de498186d6 0x16a44c085951307) (w 0x25a4457878c9303 0x18c1bf89670646 0x4fc2ec89610282 0x16541a4827f015e)) (q (w 0x68c104820b03a2 0x24bc1bf4967809e 0x1d9a1bfc0630be6 0xdfa4b4c15b02a6) (w 0xf0c2e4859312ce 0x1584200853b0a6a 0xc5c22e845f059a 0xd9428085a90692))) (q (q (w 0x8140e9859506d6 0x25e44c0804f0346 0x13fc30a86ed0a82 0x150645680f286ff) (w 0x16542d4837f0b79 0xdfe2d485951306 0xa4b3c8d50c59 0x1bb22fec5ff0bfa)) (q (w 0x25cc2c845ff8be6 0x21e4191817901ea 0x1646031859711ca 0x17fc4b9c27d1001) (w 0x8bc4bf83d692f3 0x164444681590eb6 0x4ea2c8c83d0b2e 0x25b43c9413b82c6)))) (q (q (q (w 0xf5c29b84190276 0x82410285610aca 0x1f2c0e581d10416 0x16f422e827f0346) (w 0x16a44bc87e70b22 0xd9427f8501009e 0x200444686ed06d6 0xb9c4bd413b8bfe)) (q (w 0x82e0bc88788413 0x4ea1ebc59711ca 0x10ea09dc61506fe 0x20021bfc60f0d7e) (w 0x56c077441984fe 0x1864315827f1002 0x1f9c06b84550d92 0x217c13d841d0692))) (q (q (w 0x22a433845918276 0x194638786508bff 0x246c44b46ed8c62 0x183c4af49798692) (w 0x25e620e89790d96 0x11e41c484f10415 0x10dc27f85a90b7a 0x5c42c887cb0276)) (q (w 0x22c445984548417 0x25e24bfc41d01ae 0x217c2c887cb0416 0x24fc22a420b8276) (w 0x260606b82350b23 0x25e24c1c5f31001 0x217c10588e507ae 0x185c12a420b8276))))) (q (q (q (q (w 0x10ec4b380ee87af 0x26164b3843a92f3 0x261e0b4816d04a9 0x82a4c4c0d301e5) (w 0x5e442a420b8c2a 0x257e4b5895f1317 0xa7a317c71f0c5d 0x10744bc471f848e)) (q (w 0x263649d856492d7 0x11e41c58501009e 0x16a410585950b7a 0x246a4c7c4370276) (w 0x22943ca4991883a 0x25409c85f310c2 0x10cc00880c30062 0xb341e18189091e))) (q (q (w 0x149c29d85351216 0x15940f4855f0462 0x9ec138826d0916 0xc5c062898f033e) (w 0x13fc280804f0692 0xd841c4838d0716 0x82c2ca85bd08f2 0xbf421b813b0b52)) (q (w 0x1cb44af40318d92 0x9ec3de80ef0c5a 0x243c3ec40958b2a 0x63c1a48991012a) (w 0x115204ac15b09fe 0xc404a8861083a 0x82c1a4867d0d92 0x22ec43040318276)))) (q (q (q (w 0x186435e813b0be6 0x9844c640318062 0x30e13f8802812b 0x218420e89810f9a) (w 0x9f43ec4389831e 0x256c401438d8fe6 0x3443c043898712 0x186435e843a8917)) (q (w 0x23241c648a58d92 0x25821c4c3490712 0xe22485c2cb02c2 0x11e41c58031012a) (w 0x4ec10585950b7a 0x140402785a9086e 0x1fc423989488063 0x4ee23b836e812b))) (q (q (w 0x2142105c3171082 0x82c49c83898be6 0xc4280804f1286 0xe2e2d485950b7a) (w 0x2541c5844d1259 0x13c18b8205033e 0x16a42de80310a02 0x110c2c940958b2a)) (q (w 0x243e4a385bc8717 0x3d4496c97504a9 0xfbc22182cc928f 0x11e41b783bd0887) (w 0x2526027844d062e 0x13fc4a484770711 0x14042ca85bd0062 0x16241c549498b52)))))) (q (q (q (q (q (w 0x11dc1b783ef059a 0x9b44a487f10ffa 0x140402783170346 0x16a42de803109fe) (w 0xe2e22680950b2a 0x25261b284771081 0x164a4afc3890fe1 0x11e41b5845b12fa)) (q (w 0x13fc28083171096 0x258602781a304da 0x11cc105885b0885 0x2541c5894912c2) (w 0xc427f8501009e 0x2562ca85a90b7a 0x16f42398595121d 0x5e44a6420b8b2a))) (q (q (w 0xb342b084011182 0x2104416845b00c6 0x1eec42889411292 0x68c0e9820b0fae) (w 0x25413f827d1276 0x63c2d483490b7a 0xc427f8501009e 0xb5a04ac5950ba2)) (q (w 0x13c2d4831706c2 0x15cc134420b89fe 0xb5e1a084f0859b 0x250a1c5c5a91271) (w 0x13c18b836f0a02 0x74c105838b040a 0x82e03180f283a7 0x13c0e9827b0345)))) (q (q (q (w 0x110e30a884e83a7 0x74e04a803103a6 0x116e0bc851b0375 0x13fe30c867d04d1) (w 0xc604a80310885 0x110e42f89410fcd 0x246a33ec92b01e5 0x183c3648673117a)) (q (w 0x183e315862d0c32 0x225a30cc06308b5 0x3d2221c18f0886 0x4f40af877b0c1e) (w 0x7a445182310f26 0x18c0ad88970aca 0x9f413882751002 0x217c41e8443033e))) (q (q (w 0xdac1b086150f96 0xd241fa83ef07f2 0x2560e980950a02 0xc5c2de89390275) (w 0x16a401880950b32 0x1cd43264031809e 0xa7414d8592812b 0xec446686d48277)) (q (w 0xb0415a41d3897a 0xa7645680ee8463 0x13b215ac03110dd 0x10a422542c187b6) (w 0x9542b884de87f3 0x33c2a0897a8887 0x3d230ac2dd0c1f 0xd8423c46738dda))))) (q (q (q (q (w 0x12ec22b46c986d6 0x22c04f48a3869e 0x16a42698508917b 0x243e48e8384919b) (w 0x226a48ec0e31045 0x1743a548a5914a 0x1074452492b80c6 0xadc16381d49283)) (q (w 0xb1e18e84f2856f 0x1bd2349c7290d25 0x25c41c049438e5a 0x253626985049293) (w 0x1afa37bc70f0ded 0x25437946bf9286 0x1bce2b685e6812b 0x1bba21fc8f9087d))) (q (q (w 0x22c10a46ef8e1e 0x63c1a485089287 0x25c61a484fc92c3 0x68a4bec101053d) (w 0x14d42ed498d8096 0x26460228508931f 0x142217dc2fb0005 0x1841c249938b5e)) (q (w 0x265e045813c932b 0x13ea4ccc085013d 0x9241c0499b899e 0x267614a85928493) (w 0x13f2346c68f0d19 0x26861a7899f899e 0x25a4d1c3370315 0x13aa04bc0430092)))) (q (q (q (w 0x7524d2c537066a 0x140a4d3c2c90572 0x161c27949a989a6 0x20f419188789357) (w 0x9c0f6818a935b 0x173e29685ce935f 0xdca2acc5290ab1 0xc5c1b84373862e)) (q (w 0x135618d84d486e3 0x10d21b7c31706dd 0xc541a344358632 0xd0e18a8342868f) (w 0x24e21a2c3150689 0xa6c05749398b56 0xa6e28f8532815f 0x672298c51f0a61))) (q (q (w 0xc34198419d82d6 0xd6618783588663 0xd6a1aec30f06b9 0x14842a7435b861e) (w 0xcbe186832e8a67 0x13422a6c5210a99 0x168c47744d18a46 0x150e2ce85428a9f)) (q (w 0x268216bc5a305ad 0x34445148ef8a1e 0x18560a486149147 0x13d2044c00d0111) (w 0x182400144f582d2 0x180630080028c13 0x6a001c6070005 0x1894054401b8c22)))))))) (q (q (q (q (q (q (q (w 0x181e32b81c88153 0x722308c6590391 0x198c10141c98cba 0x189635583b08407) (w 0xec232bc6ad0761 0x1acc1d846598d62 0x134637584d08763 0x15d232ec7130ae9)) (q (w 0x1c542ba46638e2e 0x191639a86448aeb 0x1972054c7350151 0x1c3c311465d8e5a) (w 0x6e387801a8c47 0x191a319c6e70c65 0x1a3c32146478dce 0x189e39386268c87))) (q (q (w 0x1c1a347c7270da5 0x1c9c30346ab8e4e 0x189639386248c0f 0x1802356c7290dfd) (w 0x1ca430846018e52 0x195e39486568c23 0x1a52325c7190c95 0x1c6434e46958e32)) (q (w 0x19ae385866a8d3b 0x722001c70b0005 0x1b6c31041c98e16 0x18ee36d863a8c43) (w 0x182234bc6db0d2d 0x1b6c32c46098db6 0x19be345866e8cb3 0x421dcc3b90021)))) (q (q (q (w 0xc5400843198632 0xc5e18b8010862b 0x4218dc31b0021 0xefc00843b5876a) (w 0x1a2e40b8010877f 0x42358c8070021 0x1fb400846b39016 0x1b6e41380108da7)) (q (w 0x42373c82b0021 0x1f4c00846eb901e 0x1c1e40d80108dff 0x42385c8130021) (w 0x1d24008470f8f6e 0x463b580108e27 0xf0a007c00f0785 0x341e140098012))) (q (q (w 0xf0e0b784d0801b 0x110a044c0050111 0x1464419444382f2 0x8dc48c44d18a3a) (w 0x95c12981770472 0x1c5e010818a8e2b 0x24006800f1045 0x227c26f47199112)) (q (w 0x1ca62d885088e4f 0x147c0ed83cd11d5 0x180a396c4df09c2 0x114c22b842506a2) (w 0x21ec191883e8e6b 0x19dc37784de8e93 0x1ede348832e8ed7 0x1f4e210841f059d))))) (q (q (q (q (w 0x11023f6c5eb1129 0x202e07a880792ce 0x88e114822303a9 0x26bc0df80530141) (w 0x324301422982e2 0x15c411d872c901f 0x205e0cb899a9027 0x88c2e5824312f9)) (q (w 0x8ec48c42238616 0x206e0dd826502f6 0x209e0b581690371 0x2ce21880e10165) (w 0x20ae05a80ff048a 0x18a606f80030c51 0xbea4b3c0c901dd 0x3d44d0c05900aa))) (q (q (w 0x32413349af92ce 0x64433082fb0476 0x6f40bd8175032a 0x8f413349b1837e) (w 0x26c24dac0c91367 0x1f924d0c9b51342 0xbcc3ca49b184f2 0x31c07749b78fd2)) (q (w 0x10ec2b98266818f 0x18b431588d51156 0xcba4dcc0cf01de 0x26ee26e84df02f6) (w 0x26f63a3815f0ecd 0x1c624dfc19709f9 0x12fc38c49c18926 0xd7c4e049c38982)))) (q (q (q (w 0x10a424c89c308ca 0x3400786d29383 0x69c40949c58012 0x9a407681ba9027) (w 0x1a140b5816d02d2 0xc8c1c240ed8caa 0x65413449c780c6 0x2400686e69393)) (q (w 0x19c05049cb9122 0x1944cc406780e2 0x164196801a9333 0x334079401b82f6) (w 0x137c3d240cd80aa 0x203a4e6c16902de 0x5843a0480f81a6 0x33c13349cf82ca))) (q (q (w 0x236e07288da93a3 0x1a224e0c4711381 0x72614482eb0392 0xbae03389991045) (w 0x11b2344c4950e31 0x394411446d8b4e 0x3a448e49d381c2 0xc441868438923b)) (q (w 0x3b413c879893ab 0x14403a809693af 0xbbc032808501ca 0x105c03382230dce) (w 0x20ac16888910eba 0x70c0e3822080a3 0x3cc01e81ba80cb 0x25e32a863500aa)))))) (q (q (q (q (q (w 0x88414d86ad0ccd 0xa6a0e1c1db0792 0xf240e3c6250dfa 0x6ea111c51f03b6) (w 0x88419781f700b2 0x1c14381866f0d2e 0x76c26d83cd0536 0x71e28f81c689b7)) (q (w 0x71a337c2ef0615 0x181c33249d983b6 0x189435a49db8442 0xc4c4dd4625881a) (w 0x103435b86930cae 0x15c40d382648d6b 0x1c9434284dd09ca 0x11924eec71d113e))) (q (q (w 0xa6a4efc5af06ca 0x12743be49e183b6 0x1ad429189ba93c7 0x1adc34986ad13c2) (w 0x11c423446b5881a 0xbe44a149e58852 0x3cc0d682689287 0x3d24f3c6350d0a)) (q (w 0x34c30089e980b2 0x15c44f5c9e70192 0x1ab44f089cd1376 0x1ad435b83ad0d26) (w 0x227c3928635081a 0xc342a246938e3a 0x19ac03246b5861e 0x19625e81d30db2)))) (q (q (q (w 0x9aa0e9c2790fd1 0x9924f6c1f903ee 0x16bc4f249ef83f2 0x200a4f8c83f110a) (w 0x13f24f9c7e904f2 0x7dc4cd403f807e 0x34c4f349f583f6 0x276c333823b0c02)) (q (w 0x58c02849f78442 0x225c41f875d0efa 0x7dc4a2826480a3 0x27544f489f703f2) (w 0x1a1431a88d512ce 0x27cc2db87250e3a 0x137c377872093ef 0x10ea4fcc4cf0b6e))) (q (q (w 0x235444f84df0ade 0x75c2db871d13f7 0x207403249fd83b6 0x27dc1d583a5075e) (w 0x1f4a1d2c9fd0f5e 0x275421d84410652 0x15cc1bf871c903b 0x33c2db872513ce)) (q (w 0x69c4fc49f793e6 0x14cc1d1899b13c2 0x1c6c48489f5097a 0xfb427c45338b6e) (w 0x1a3c355853307ce 0x88433386650d5a 0x16dc38d890913ea 0xcac27044f9899e))))) (q (q (q (q (w 0x1b5c032860302f6 0x27844ee4065897a 0x15c4032830d0742 0x26d4135826501a6) (w 0x19ac11081f903ee 0x12f436a86d90d5a 0x1c7444f87250d0a 0x199c11d89ea80cb)) (q (w 0xcae31a822113b6 0xe0c4dd4533875a 0x1a7c382835d13c2 0x6c40bd82fb0d32) (w 0x6ec03184da86bb 0xd74332c4df09c2 0x9ac13280d30ae2 0x1a140fc81f7136a))) (q (q (w 0x1c7444f87250caa 0xd762db87231296 0xe8c1ae83af0a65 0x1c9427c8065075a) (w 0x6c407a40658b6e 0x15c433287250c6a 0xcac0fc81f704ca 0x227c03283a70756)) (q (w 0x1c9438e86850caa 0x1963d789f30b6e 0x1a6407a8063065d 0x27a41d1832b85f6) (w 0x12f41cf832a86bb 0x27a417d86dd06ba 0x15c418989e70192 0x25c44f84df09ca)))) (q (q (q (w 0x16dc392871d0c6a 0x1940ed81d713e6 0x1dea032c7af074a 0x214204bc2c50586) (w 0x136c26f432b93e2 0x15c403181b109c2 0x19544f3889f01e6 0x16dc392871d0c6a)) (q (w 0x1944fb89f3019e 0x17d42f784c70992 0xf401f40658bf2 0x16dc4a98724807f) (w 0x16da1d2c05d06bb 0xe9403243ab8e3a 0x278c44b40658992 0x6b416643a590a2))) (q (q (w 0xe920d6c0f10876 0x27bc11042cd82a6 0x278426f81d7034e 0xca430186690e02) (w 0x11042b9856f065a 0x6b406980c90876 0x56407682cd13aa 0x137a076c6350d0a)) (q (w 0x27b40d885710386 0x18d434280f313ce 0xf1c4f084de834f 0x10ec22081b10ade) (w 0x27544d7870501ea 0x1c7444f88d50c6a 0xcba0d6c5b70e4a 0xf244f041d7878e))))))) (q (q (q (q (q (q (w 0x1c0434c81d709ca 0x1a4a166c60305f6 0x6c416683a70742 0x1c7444f806300b2) (w 0x17d444b41b18b6e 0x19ba1d0c5ef059b 0x22443ae879502c6 0x6b40d8835c874b)) (q (w 0x3b40d380c901a6 0x1c7444f85ef11aa 0x17e42fa85b70e4a 0x7140e189cc834f) (w 0x227c2fa85f9034e 0x264a0d3c5b70e3a 0x133441f888506ca 0x6c626784dc835b))) (q (q (w 0x69c0e1c05d01e9 0x227c37280ed0996 0x1c74391863511aa 0x17e44f985b70e4a) (w 0x6ea076c5ef0bea 0xe8c20641a780c6 0xf2c03741c58752 0x1c842db43a78222)) (q (w 0x9e43cd43ad8ca2 0x19603280ec875f 0x3b606980c90c01 0x1c1226dc53d05dd) (w 0x13e628f89e10cc2 0x8ec33380ed04d1 0x213a076c9db0442 0xd9428145338b4e)))) (q (q (q (w 0x199e267803e8ccb 0x1d741b28417072d 0x137a334c83f110a 0x18c1c1466b899a) (w 0x1a3e01783148cdf 0x62a349c06301e9 0x17bc43d46998a7a 0x1ab602a89888d57)) (q (w 0x1a2a053c0a70875 0x1b5e004800f001a 0x6fa032c0650d55 0x120236cc17b00b2) (w 0x9a2240c42908e2 0x168429946dd8352 0x1c8631980ee8a67 0x262607a86ed037d))) (q (q (w 0x1b6a4c9c94b0e45 0x90c12281d5010e 0x2143c94087911a 0x2d407786db019e) (w 0x28403a808704be 0x8bc0338229013e 0x1dec3ad8165082e 0x21e02e8053012e)) (q (w 0x9da04bc22503a9 0x1ff44e2422981ce 0xf1c1e48922938b 0x19a640b8668939b) (w 0x21424eec22f0e89 0x10416749e793c6 0x107c21089cd0806 0x6f421c89c70702))))) (q (q (q (q (w 0x1c8c32a88d51296 0xc8c03187250e3a 0x27ae117875c8703 0x248c4ea851f0701) (w 0xe06191871d11aa 0x200a4f7c0cf04d1 0x20f24f8c5ef0bf2 0x74c29989e7010e)) (q (w 0x9a4062832a810f 0x5d414d89bb0ae2 0xcae37e86910372 0x77c0f080fd021d) (w 0x6a4272829b0382 0x180c37e86370656 0x15402c89670bfa 0x190c32a86350d0a))) (q (q (w 0x16dc38e889f0e4a 0xea41f6832f102e 0x1c6c48484a7073e 0x18d44b385fd0d22) (w 0x16402a85b70e4a 0xcae4cf832a87db 0xa6c0ef81e1021d 0xcbc19581a909ca)) (q (w 0xd6425e83a308fe 0x1b5434886fd07da 0x259c30085fd0d36 0x227c48480871052) (w 0x1a1431a86550c86 0x16dc392871d0e36 0x16425387af03a6 0xa3407e410f80aa)))) (q (q (q (w 0x42e2b882650216 0x5d4037829b1376 0xe7c02e80590372 0x6b4270428d8752) (w 0x205c146818f0352 0x227c321868507ca 0x186c38d89090e3a 0x75c30186370dfa)) (q (w 0x18d44b385fd0d22 0x1c9432a882700aa 0x42a0d6c0590b6e 0xf2c27284dd0352) (w 0x6b420681c50792 0x1adc348863703ae 0x259c30085fd0c06 0x209c41484cb010e))) (q (q (w 0x1954321889f0dca 0x1c7439186850c6a 0x43c0e985b70e4a 0xd7402c805500ba) (w 0x21e2fa85ef13e2 0x3ba085c5810a15 0x43e2db87250c6a 0x27c40e981ad819e)) (q (w 0xd72043c5ef010e 0x19404381d780c6 0x151c18e8668810f 0x105c29e85630882) (w 0x1744f5875d074a 0x20fc44b82c500a6 0x2354392863501ea 0x16dc38d89090e3a)))))) (q (q (q (q (q (w 0xcae06780ee851b 0x27a44138381051a 0x16dc39286350caa 0x27c42fa85ef03a6) (w 0x142043c065010e 0x279c3ca89eb0702 0x19544eb86d9112e 0x1942fa85b70e4a)) (q (w 0x21c0ac814b02a6 0x45c04e405193e2 0x342608411026e 0xffa032c0e5010a) (w 0x234208855106d6 0x12743ad40878982 0x17bc02841178e7e 0xa36007831680a3))) (q (q (w 0xe0603a853d03e5 0x159a028c0510d55 0x1aaa1d1c30b09b6 0x14602883a58a32) (w 0xf2e2a9819f0a09 0x3c004800d0dd5 0x17bc43043ed90b6 0x2ec08e405180a2)) (q (w 0x136e0cc84fc897b 0x119c20d83490491 0x213423e832308d2 0x107c21c42499076) (w 0x127c24b871889cb 0x18de30f80808a67 0x19a63ff85f31129 0x270c23346b780a2)))) (q (q (q (w 0x14444a46d593a6 0x138448181ba8db3 0x1b623adc4cf032e 0x1a4c41d48278bd6) (w 0xc9c19082ce90b7 0x216c31886a5070a 0x221c3d580c901a6 0x18c43b851b1042)) (q (w 0x27b440942cf9076 0x22ac135881384ce 0x3cc316862b113e 0x20843d585e1059e) (w 0x12ac4d880630a36 0x1adc41d86d90966 0xe8a42dc05110ee 0x102c3ac83a382c6))) (q (q (w 0x222410b885b0802 0x209c44982c51076 0x1b6425a87910d6e 0xc841d8485b80a2) (w 0x194435289a1070a 0x3cc31586311156 0x221c3d585e1059e 0x18c43b851b1042)) (q (w 0x131c25584b31076 0x1adc36c89b110b6 0x65c0dd42cf80a2 0x132c4a986e890b7) (w 0x1c342a6496780c6 0x15b404085e70c42 0x99c01d81970322 0x22ac399812b0412))))) (q (q (q (q (w 0x33c079862b0c8a 0xe8c3c8403b85ce 0x100c3ac822f0076 0x1f944b384010816) (w 0x224c16282cf04f2 0x20ec03186d9104e 0xee35b80511112 0x1c62040c54104d5)) (q (w 0x14f403c85db0b92 0x224c462830b05de 0x1e60b1822f1112 0x22c04682310bd6) (w 0x105c0b180a1013e 0x14c02e8759045e 0xcb440542319112 0x34c4f28603109a))) (q (q (w 0x20843d580c50192 0x9ac40989a0859f 0x18c444f88ab0ca2 0xb3c4d7862d0c56) (w 0x221c3d586af0762 0xca440545419042 0x270442685410c43 0x26c425584b30bc2)) (q (w 0x150625384b50f22 0x177440b89530df5 0x8bc0b1830a8bc3 0x16bc2f088808c8b) (w 0x26c42f588930a82 0x1f4a2a0c89510ba 0x1334049865d00da 0x65413185090106)))) (q (q (q (w 0x87c0ba81b7031e 0xb842f182e50cbe 0x197c036801a8107 0x6440ca86030476) (w 0x20c13589b504ce 0xe8a00dc6510c46 0x6a036c22f082e 0x18b431586311156)) (q (w 0x1964167861f135e 0x1eac35786570762 0x16bc2538821110e 0x1b43ac862106ca) (w 0x224c16289c1109a 0x144444085af0bd6 0x12d43c882310a82 0x26c444a84b30956))) (q (q (w 0x14442e88771112 0x13f200dc03b0d6e 0x133c288881707d2 0xb8c48c4083832e) (w 0x27bc135823b047a 0x76c26f4093819e 0x227c04981750372 0x1bec37a86850caa)) (q (w 0x11c421489de8127 0x176c34c825e8463 0xe542bf85850892 0x124c38c835f08ca) (w 0x17ac44982c50932 0x169c214847108da 0x1743ac841700a6 0xb4017825e84c7))))))))) (q (q (q (q (q (q (q (q (w 0x14ec0ea83470486 0x159c1cb85530a7a 0xd62167c3650aca 0x26bc04184fd0d3e) (w 0x1ba436f86351212 0x13f2171c197099e 0x18941ac89cd0dea 0x1aec0e2869f099e)) (q (w 0x58c03c80a08747 0xf8404180930f22 0x8bc41088870f56 0x65c2678893058a) (w 0x18b446a881c80f3 0x132c03c83a3135e 0xb3c440819705c6 0x17ac44988c5058a))) (q (q (w 0x1eac1318079909a 0x21dc4108889110e 0x217400d89b106ea 0x15402c80530db2) (w 0x1d6420b86b7045e 0x24e01d805100ba 0x3ac050812f0135 0x1c002802908de)) (q (w 0xf6c38c8347085e 0xe5c2b285670aa2 0x22042d783650462 0x8bc20b80930a22) (w 0x21dc029805d0eb2 0x1adc01d89b104c2 0x822049c05110ba 0x1e44075c0f3115a)))) (q (q (q (w 0xd7c23386d5018a 0x224c24c84930e32 0x8c444081970bd6 0x98e214847108da) (w 0x1e42171c5510e31 0xa7c16c82ef1372 0x1c640ea84890486 0x14ec2ea85510aa6)) (q (w 0x22242b385650a7a 0x15742ed43a3858a 0x7540c785cb0a16 0x85c1158225037a) (w 0xe8c20084ca87d3 0x18bc32883e90dc6 0x16bc1b280f50c62 0x3aa1f4c2c51112))) (q (q (w 0x34c40d40eb819e 0x177c0ba89b504d6 0x194440b81bb0a96 0x18ac31888ab1212) (w 0x208444387ab01ea 0xfa444084a7832e 0x21342f58893118a 0x68a131c85d04c6)) (q (w 0x1c6428583ff0092 0x176c244853b0aba 0xc142e58243053e 0xe8c115822503aa) (w 0x18bc37184cb0802 0x224c46282c501ea 0xd94118884d0bd6 0x98c28888810b5e))))) (q (q (q (q (w 0x22244d882610126 0x1adc028885d10ee 0x12636c801b0076 0x1f2049c3650735) (w 0xff42b1809b0a7a 0x270c24984c507f6 0x17ac4498499093a 0x2174214847108da)) (q (w 0x1eac03c8417045e 0x21dc4108889110e 0x6c02489b106ea 0x16402986d910ba) (w 0x105c35b822f00aa 0xec028805d0eb2 0x231416282ce80f3 0x24c23885eb1126))) (q (q (w 0x105c03c85111102 0x14c02e8759045e 0xec36c88771112 0x1e6028885d0d6e) (w 0x142c2b685470bcd 0x22ac399818f04ce 0x1e4431582e701d6 0x11ac06289d301e6)) (q (w 0x16bc214847108da 0x104c38c409386ca 0x63c075409b881e 0x15744e1850b0f22) (w 0x7542e585db0a76 0x26c1d1822b044a 0x224c46282c50906 0xd94049884d0bd6)))) (q (q (q (w 0x224a049c8890b5e 0x144425342318bd6 0x21dc03c80931102 0xec00d80491362) (w 0x1b64028885d0d6e 0xee24d86888037 0x10441dc80710139 0x126c24a8065011a)) (q (w 0x8bc41588890076 0x12841ea809c8077 0x1c408e84890262 0x174412489d30176) (w 0x224a024c2c310ee 0x16bc04380490a66 0x25c203cc03b045e 0x274c35e84671212))) (q (q (w 0x161412f80bb0882 0x11f416180490aee 0x133c41d884d0646 0xe04177404990ee) (w 0x5c402488930616 0x1e444081970eb6 0x146c11782c31112 0x20ec01d884d0646)) (q (w 0x12f4035403b90ee 0x27405080850266 0xec4e18077082a 0x8bc161883b00c6) (w 0xec20b82ea8077 0x26c43ac882b045e 0x5643bc87ff0f22 0x5040a9815b0296)))))) (q (q (q (q (q (w 0x6e028885d0036 0x176a01dc5f3107d 0x18c01d40498b96 0x6f2028c0630fde) (w 0x1ae318865105fe 0x6ea03bc5f310f5 0x14f42ed40798dda 0x180a042c1d5057a)) (q (w 0x24e06680c713d2 0x200a066c5f30fd1 0x3434741318bd6 0x33606687ce8267) (w 0x1aba121c6850df5 0xe22124c4b30956 0x1932131c01b1272 0xc8c40542cf8c0a))) (q (q (w 0x224400789ca85d7 0x1dc175803a85ff 0xe8e24b89c48703 0xe061c0892f1015) (w 0x6c13189390fe1 0xb6e16d860e84c7 0xfa625f84c11389 0x146028838104c5)) (q (w 0x21e204bc22b012d 0x9fc02842638bd6 0xd2423740518036 0xfbc04c4381818a) (w 0x11940388023011a 0x12541f48345138a 0x11cc05e844b07b2 0x1d1c2d5859b0852)))) (q (q (q (w 0x50413f89690f06 0xd160ac814b02b6 0x6f440b81fb01d9 0x1a8434286551212) (w 0x56c40140ed8d52 0x3b60cb80ec894f 0x151c21c86bf102d 0xd241a983ff0fa6)) (q (w 0x3b44e38545080e 0x1fe43ad817b02ea 0xf840468411010e 0x125c24f83e9138a) (w 0x1e6c4b485eb1002 0x52c3c187fb0fd6 0x146c0ac815b0e8e 0x1f3c25380630646))) (q (q (w 0x1fdc3f787f104f6 0x14413f834502b6 0xd9c14640518036 0x2e418b40ed86be) (w 0xd16214846c851b 0xe621b3c1030239 0x68a1f4c8f5068e 0xffe2848503041a)) (q (w 0xe4a253c52b09a9 0x112a255c39b0046 0x166c2de44bd8172 0x14426ac4750b56) (w 0x22c04e40518036 0x63c03c450b844e 0x15062f9886080f3 0x97a028c0510fe6))))) (q (q (q (q (w 0x33c3c444498892 0x6c13f80508adb 0x1464ea88088037 0x2720cdc19b04d1) (w 0x11022c2c09f003a 0xad428245e1865a 0x27c00e807c856b 0x83c048401d813a)) (q (w 0x1f204ec139026e 0x79c01283df0236 0x112a012c099013e 0x15ac2e9407d8b32) (w 0x46e02189908133 0x268a09bc60d00dd 0x1a4419841e78672 0x1d4050420f8bfa))) (q (q (w 0x14e40c084ec80eb 0x140c01885048143 0x181626984ec8663 0x2332306c4d311bd) (w 0x10042b1460f8342 0x188619184408c3f 0x188e2d484d30661 0x992312c8d309f9)) (q (w 0x1152317c16b02da 0x22ac38d465781ae 0x1a2639086788cb3 0x54c405469984a6) (w 0x1ade40380ee8d43 0x1faa35fc5eb1021 0xc3c32b46d58be6 0x23e412946d98622)))) (q (q (q (w 0x17bc41446df8876 0x1bb61b085028dc7 0x263a21fc43f04a5 0x1c8640a870d8b3a) (w 0xeaa3adc9930b6d 0x7bc0c34807913e 0x1b8e37188109027 0x176a40dc3370895)) (q (w 0x12743b448278592 0xfbc1ea80088ed3 0x2482462c39d0732 0x1ada469c313061a) (w 0x1bc235bc0d702a2 0x24be12a89198c2e 0x11aa4b3c8b301dd 0x11621fac46907ea))) (q (q (w 0xc3c06b815312ce 0x8d44e844598622 0xc34188843e92cf 0x25c60ad87ea887f) (w 0x275435e88a90db1 0x252c2a2498f9012 0xb9c4b349918df2 0xc4411a857492cf)) (q (w 0x24ba2bac5c10626 0x234e469892f82f2 0x234a4c9c6470d05 0x20562cb88150a22) (w 0x234e2ca85ab0b79 0x324d0c4750b79 0x11ac23383f1085e 0x16ac23a839b11ea))))))) (q (q (q (q (q (q (w 0xfa247ac0430096 0x15e42cc85970236 0x16a400283690b7a 0xfa64c7880c8237) (w 0x25c6105827f12e1 0x15d441284590ed1 0x118c31a89710f6a 0x12bc48d80d70da2)) (q (w 0xc3c40283e91022 0x1b521f4c80d0622 0x13b222cc7b504fe 0x3ca3b4c5db04b6) (w 0x65c4c0497180be 0xc44187827f0f6a 0x206a36ac8290daa 0xac4129481b8b46))) (q (q (w 0x263e28e85b69303 0x4a6094899304cd 0x1224c9c5190b6d 0x1a1410440498a6a) (w 0x268e26984f08413 0x1422483c9070b6d 0xd942d583ff11ea 0x23d440a881891eb)) (q (w 0x16ac40f85bd0af2 0x13543da823508ea 0x16a440c44d58fa2 0x20443e885bd0daa) (w 0x1b562ca84d5101a 0x235436a847700a1 0x135440686d90d96 0x1afc41440518fa2)))) (q (q (q (w 0x1354028882489ab 0x11341f4882880a3 0x20921f4c0510fa2 0x15d42df86b50e42) (w 0x241415087110d4a 0x275421f86bd0d86 0x11641898311046a 0xfa440689391012)) (q (w 0x14440288110fa2 0x1b8c41040519052 0xcdc1c9405180a2 0x15821f4c35f081e) (w 0x10bc234443f8aaa 0x13c440984ea88b3 0x235a234c57b0b1a 0x16cc13b44d58b3a))) (q (q (w 0x1ad60f681868aeb 0xd1a35fc53909d9 0x12ae1c984ab07b6 0x1aca36ac8b704d1) (w 0x212c0068009001e 0x12062d784808db3 0x23aa371c5b11249 0xd0a390c2e105ca)) (q (w 0x13b401787d187b2 0x205629a84eb1013 0xbc0c3481989a6 0x20961688766903f) (w 0x22ac06b88b704cd 0x50c077484b9152 0x161c16585da91d7 0x3744e449258af2))))) (q (q (q (q (w 0x26be32f860901bb 0x1eba1f1c3e306b5 0x1eba4dac89b095e 0x118c44d49b98be6) (w 0x5ac0d349bb8d06 0x11c41a241a782d2 0x5a419184e0868b 0x17bc3d549c182de)) (q (w 0x27262f787ae938f 0x1eba4e5c5ef0f45 0x67c4a649cd8bd2 0x241e483843a929b) (w 0x9ec3d585f10f5d 0x121c3d743af875e 0x16dc32c8268890f 0x193445584868cb3))) (q (q (w 0x35c13449d78376 0x279e13f879a93bf 0x9a249fc93f08a5 0x5ac06b829d853a) (w 0x9fc3cd815b02da 0x27b61d787990f46 0x27b43d085ab1341 0x18c4eb49a18b42)) (q (w 0x1e9c4d0879d0a2e 0x1e6c0b4816d02d6 0x26861d7879904fe 0x18c341863301e9) (w 0x6042a149d78f3a 0x11d44eb84868a87 0x56c0b6816b0f42 0x1e643d1827f0f36)))) (q (q (q (w 0x26842d485bd075e 0x26d43cf44878b42 0x3cc031879d08ee 0x9a4341863308c6) (w 0x16a42de848701ae 0x9fc3cd815b1342 0xebc3cc816d02d6 0x1e8a1d7c7a30b42)) (q (w 0xebe1d787ab1392 0x1992243c2d90c5d 0xf6c1a1462f89a6 0x5b40b589de8ccb) (w 0xebc2fb87ac9343 0x11ba4dac9e70f46 0x27343d649c9818a 0xebe4da87ab075e))) (q (q (w 0x16da4dac14f01e9 0x9543cb49cd8a2a 0x23dc0b4816d075e 0x9f43cc89a10cfe) (w 0x2686222860c82db 0x5b43cd89b90f45 0xeae47b83aa82db 0x5b60b689cb0f55)) (q (w 0x1eba3d5c5b11299 0x146c4e0416d82da 0x1eb42f687ae929b 0x56c34947ad8b2a) (w 0x1e8423a87a30f3a 0x19e431985bd02da 0x1eb40b687a10b56 0x1a4e1d78797130e)))))) (q (q (q (q (q (w 0xc2a3cfc9390f3d 0x188c2a982b7090e 0x54c10b87a70ec2 0x3d40db85170282) (w 0x253403181a70f4a 0x5ac23a87a30f3a 0x22ac0b687a10f52 0x19dc37786510ce2)) (q (w 0x1e6447086790c66 0x1a4c3cd816904fa 0xe620d3c3af0f2e 0x13f418e80530692) (w 0x1e9c28884e10376 0x1e944a6879d11ea 0x69c2de85790b2e 0x19dc48486510dde))) (q (q (w 0x9f43cc88e10ce2 0x5bc0b487a902d6 0x1e6c0b687a10b56 0x1e7c1d787970d26) (w 0x15620b4c16d0f42 0x5ae2b0856707e6 0x13ac24f802f0685 0x271a0b6c59d09da)) (q (w 0x5a63d787a302d2 0x164a0b7c1eb09d9 0x4ec05781030b9e 0x69e18983c2815f) (w 0x199a0dbc50d133d 0x16a419843138a1a 0x1262ce80488663 0x27e21d7c47107d1)))) (q (q (q (w 0x168404243c38a1a 0x1960af8064810b 0x205a085c10b0a0d 0x146443843e98a22) (w 0x133c49044878a2a 0x4ce00781328a0f 0x173e28688070a0d 0x27d40ff82cf0371)) (q (w 0x7fe1f481970a22 0x193c167c8f704a9 0x198a333c179046a 0x182419785c30842) (w 0x5c1bc83cd13c2 0x1bc427084df0e5a 0x6ec0dc80390cf6 0x181c34b86fd0cce))) (q (q (w 0x20c13080510cbe 0x133c0cb851109fa 0x14840bc823503fe 0x198a0ffc16907d2) (w 0x198a213c5c7084e 0x1a542e2832f0fa6 0x5a41e686af038e 0x17f420f87b6838f)) (q (w 0x71c2e384270cc6 0xde41e681db03fe 0x19ec37884e109be 0x1484041826100a2) (w 0x6ec01c81b907d2 0x133c0cb851109fa 0x69c38841c782d2 0x109e0be825486f3))))) (q (q (q (q (w 0x170e0cc80550375 0x159a107c169041d 0x95a2e3c53d045a 0xa8433dc43b11f2) (w 0x200a34ac5db0d27 0x65c134472d895e 0x1e5e06b89408ec3 0x1fd43ccc72d0f9e)) (q (w 0x1fcc3cec27b0f37 0x16d41ba88c708ea 0x1e862a883308f3f 0x65c24b87f9138a) (w 0x127c119858f04d2 0xe5c0f487168f47 0x1c5e20786c90aa2 0x12743f8827b0f31))) (q (q (w 0x161c27647998fea 0x1e6400d85350e1a 0x1fd4168859504ba 0x161c23a816c8f33) (w 0x16ac29a870d0b7a 0xb442ca87f30036 0x157a3d2c7f5093a 0x237c0b68555071e)) (q (w 0x15fc2c381d50b7a 0x14d4024870d0302 0x1fe20b6c2d10b2a 0x157c38b854707d2) (w 0x16542bf85d50b7a 0x164a3d3c40f0fee 0x10d42dc8717094e 0x62c0038021118a)))) (q (q (q (w 0xc743d385db0a7a 0x1fdc4ab84390fde 0x1bdc3d1825f02da 0x1b2c366868511aa) (w 0x107406b889b0da2 0x1e643d2844d0e5a 0x1f3c16885950ffa 0x1fd424e87f104f6)) (q (w 0x5b624b849f138a 0x154424c84931389 0x22a436a818f0216 0x1fe41a4862b1156) (w 0x18c30988a101e6 0x1fd4396816d12d2 0x1f3c49c87f301ae 0x22a436a418b84f6))) (q (q (w 0x18ac07745b99156 0x16a43fc81970b72 0x16d40c588c70b7a 0x5b44b484370b2a) (w 0x1fcc06b87f50e5a 0x62e13d87cf1272 0xd3c07888b30cad 0x1fc236ac0d700c6)) (q (w 0x1c3238bc18b0f3a 0x237c277858704b6 0x14d403186a1063a 0x1fd43cf801b0fde) (w 0x1c5c3f985ab0b7a 0x1d9c2ca818b0fe2 0x2464270416d82da 0x22cc44d418b84aa)))))))) (q (q (q (q (q (q (q (w 0xa2c132471781de 0xfa443242898512 0x35c078428b8fb6 0x1aae35588628e5b) (w 0xa3236bc8750dad 0x8f4134428d817e 0x16e438d423d81b2 0x22423ccc0d71326)) (q (w 0x12c4430479d8bd2 0x12bc3ca479f896a 0x225a3cfc79f0f12 0x1fb444947a38bde) (w 0x1e9e2f4886e8f4b 0x1ea63a081550ebd 0x1ea40a2814d0e7d 0x240078712829b))) (q (q (w 0x110a389c757001a 0x36c1354757913e 0x5a438a47a985ce 0x17f60b485fc8e2b) (w 0x1802001c1690005 0x5a43e9460182d2 0xbee0b482fa8f5b 0x1822301c1690c05)) (q (w 0x5a432f460982d2 0x19860b486608cbf 0x181a32dc1690cb5 0x5a4308460782d2) (w 0x1cd60b487348c23 0x18a23d7c1691039 0x5a44ed462982d2 0x24e0b480928f6f)))) (q (q (q (w 0x72227cc16909f1 0x5a440741c982d2 0x1c860b487208fa7 0x1f7a0b4c169135d) (w 0x16a444248078b52 0x205e06b8716901f 0x3c004800d0e15 0xbec1d8481d90d2)) (q (w 0x23160b2830a9167 0x231e2ed85c90945 0x1d7a47cc17904a9 0x13720a3c147029e) (w 0x34438b49199292 0x74416a49218292 0xc7c45949498396 0x8d406b8266929b))) (q (q (w 0x241e20e8906930f 0x1c7430b88d512b9 0x16742ed495d8e4a 0x6fa296c5270a5a) (w 0x13c281499f82f2 0x14ac29489af8a0a 0x1abc34e835a9373 0x1a760cb891e86b7)) (q (w 0x25ea4e0c17912b9 0x9fc40f497b832e 0x73c2cb88df09da 0xb1a0e7c52b0a4e) (w 0x252c0df838502e2 0x263c39287230caa 0x184205852b0a4e 0xb1e19b88391112))))) (q (q (q (q (w 0x14b41e083b70941 0x14ac29384ea8943 0x14b416388688a5b 0x1c4c10b83070942) (w 0xedc1e083bd045e 0xb1e0e788890a2a 0xb1c2ce879d1119 0x3c20e7c1cf1112)) (q (w 0x73c43a42c78c6a 0x12860cb8798839f 0x2244296c5ef1039 0x1c4e1db83bd0782) (w 0x242434e85df07d1 0x6e42efc64d1156 0x6e23ccc19702f2 0x1f1c0cb81790cce))) (q (q (w 0x85c13e827f0fc6 0x1c4c44481cf0a22 0x26e413e893a8373 0x16a429585290a0a) (w 0x22220dcc1b910fe 0xef41e081b90a5a 0x16e20dcc891076e 0x35c22b41cf81ae)) (q (w 0xef60168342876f 0xf06276881f09d5 0x6de0db844f04d5 0x7760ee81df09bd) (w 0x1e62227c5f310d1 0x113c3fe452b8a22 0x180c12441b98372 0x199e17d869e889f)))) (q (q (q (w 0x12820dcc1b91121 0x14a42b041b7836e 0x22ea0dcc1b90a4e 0xe0a293c679120a) (w 0x1f4c32d45298eb6 0xede25783b68d3f 0x6fa389c23704a1 0x138210ec175043a)) (q (w 0xe120bdc17b065a 0x654301475b80c6 0x22dc12a47998cb6 0x32c06a82fa8f3b) (w 0x1f8e03083828f8f 0x1ff602a80d501e1 0x11521f1c66707c5 0xd5e3e382fb06ae))) (q (q (w 0x22ea21cc3290871 0xb14412466791aa 0x6fc0fb819c904b 0x154078419d8376) (w 0x95c0ef829a9073 0xc941a588b283bf 0x21a60d085088697 0x21d629285230e21)) (q (w 0x95a10dc21b0cb5 0x95a153c173054e 0x6fa0ecc17303b2 0x77c221487f83b6) (w 0x5cc27a41df82f2 0x87c10d44f5846a 0x87e29a84ee8437 0x1c42389c2a50e25)))))) (q (q (q (q (q (w 0x1f32132c265051e 0x1c140ef41d383a6 0xc7c1a8834a851f 0xd462fc886e8697) (w 0x1c42013c0270d69 0x14c0de424d849a 0x5cc15682568d6b 0x65c2f183788e23)) (q (w 0x14c21bcc26904ce 0x16042754531879a 0x36606c89b28bc7 0x1674444c4d309d5) (w 0x22363e087c3117e 0x2220eac1b903a9 0x6e417740898372 0xafe0dc82be85df))) (q (q (w 0xada15dc1b90575 0x6e44d342b78372 0xaf60dc82bc9123 0x32004c1b90011) (w 0x6e4007400d8372 0x1b60dc806c801f 0x192042c1b90109 0x6e404b40658372)) (q (w 0x3b60dc80ec812f 0x4ca459c1b911e9 0x8ec13241338372 0x8ee004870e8373) (w 0x1cfa132c00f0db5 0x1c3e4de816302c2 0x8ea47ac5470ac9 0x174a11dc00f001a)))) (q (q (q (w 0x133c26f498f8542 0x240068264934f 0x26ce06888ea84cb 0x26e60688143021d) (w 0xbde17c82f703a9 0x24007800d0021 0xbc417681d48023 0x271e2f787be937b)) (q (w 0x7524a6c3251299 0xc2a353c2f70d4e 0x154c28249cb812e 0x1896312865693af) (w 0x4f24edc6670cfd 0xb1c3684207840e 0x277e381829a858f 0x13c4276802d0cc9))) (q (q (w 0x1d8c16587b28ccb 0x106020826a93c3 0x128a393c7270c59 0x53c4bc49e78906) (w 0x27ce2f987cc93db 0xe41ad49f78f7e 0x3c444d84550972 0x115620e862d0d96)) (q (w 0x10f4480824d0d79 0x12e629388a6849b 0x15de2bb858109e1 0x95a4fcc5ed10dd) (w 0x7f40e449fd8d12 0x27fe15088a683fb 0x159a3f6c7ed10d5 0x17b43f74a018826))))) (q (q (q (q (w 0x22e425d89ba9407 0x3ba4ddc0d705ce 0x17b43f44a058292 0x254e4a986c6940f) (w 0x19fa504c9db130d 0x17cc4364a0b86fe 0x283e2f98896941b 0x2482508c08d013d)) (q (w 0x275c0ea49218976 0x9dc2c7824713af 0x25e2509c5b105ee 0xb6449a4a1582b6) (w 0x285e0a98978926b 0x69a50cc17104a9 0x34450241a785f6 0x281623c85bc85f7))) (q (q (w 0x25021d1c49f0745 0x24240e34a1b895e 0x9540c58671065a 0x8d40bc84cf0bbe) (w 0x13d60bb84f4943b 0x287e0bc832311f9 0x1c3247dc8fb0875 0x102c4ca4a218b0e)) (q (w 0x6e645581b8932b 0x1e5a511c16d0f65 0x192c10d4a25895e 0x9540ce81bf046e) (w 0x18b431888f70ca2 0x17438b80f501aa 0x52c4bc419d82b2 0x2244036878101a2)))) (q (q (q (w 0x277420b85650aa6 0x1f740bc819d0e8a 0x13dc257841d144a 0x86e0ac86c4833b) (w 0x1dfc16c86f313a1 0x154c448806d0616 0x8bc20b85650a8e 0x18d439c821b0e86)) (q (w 0x226c36884630d0a 0x192e25787b101ae 0x1b16068814b0e2d 0xe3c40f822b0acd) (w 0x14d426988df09da 0x67432546f38b2a 0x165413e85bd0de6 0x1bcc0ce464b84fe))) (q (q (w 0x50440b87b0833b 0x16f413e864b033a 0x2814257859504fe 0x6762ca844d086e) (w 0x1b0c30b86ef03bd 0x1f1c38288bb0d8e 0x5e44808329065a 0x77e50d841d099e)) (q (w 0x159a0e1c1590385 0x27742de8479082e 0x1b1c31a81c30e8a 0x192e3ee85350876) (w 0x1074226843703be 0x1c1602885950ba2 0x1f7a39cc2ef0615 0x9f40ce8a250e0a))))))) (q (q (q (q (q (q (w 0x8bc20b88f48e0b 0x1ee410d874309f6 0x24fc309862b0ae2 0x1bdc06b81970b72) (w 0x1ec406b889b0d9a 0x12bc20e827f0f86 0x674382827d0d9b 0x1c163cb87da833b)) (q (w 0x23d650f85711201 0x23dc482843908a9 0x5e421cc8e10cf2 0x1bcc3ed886301ae) (w 0x13dc125841d06ea 0x287c21c445580a2 0x8d406b841d02f2 0x12dc22a84788873))) (q (q (w 0x16f422684370e0a 0x6a407844558b2a 0x24fc36888e10c6a 0x35c11a889b0a4e) (w 0xb1c44d4705883a 0x3c41bc862a858f 0x23840b981a90cc2 0x149c17082e504d2)) (q (w 0x35c11a8a0913b6 0xc8c47a4379883a 0x9f422a466182f2 0xde61bc870488ab) (w 0x1c163ed8865143a 0x12ec163445588aa 0xc344a648f581a2 0x115613e8454927f)))) (q (q (q (w 0x11544a6c27f0f7d 0xb2440f419d833a 0x115638688df09da 0x77c4e8c7dd0a6a) (w 0x1442c0857f0ba2 0x16a451287df0496 0x77e0ce85ad0b2a 0x6742d685a90d99)) (q (w 0x50c38b41df83be 0x1c12366c0d10976 0x77c0ce85ad0b52 0x6740ef894c833b) (w 0x185c3778442833b 0x10ec0efc6c70d86 0x1b12221c6950a5e 0x5cc0e446c58962))) (q (q (w 0x99c25c88e10322 0x1b144ed852704d2 0x1c520e4c0d7046a 0x1b1c30b84b98e22) (w 0x7243f4470581aa 0x25360ce871784fa 0x6744a6827f0f99 0x9fc13e87b0929b)) (q (w 0x25340ce886e8f63 0x5e42938256833b 0x8d44ed8268929b 0x199c31649db81ae) (w 0x72651281c88ccf 0x5ec19487c7051d 0x95412b8571049a 0x1b1c36186170dde))))) (q (q (q (q (w 0x25040bc85d1083a 0x1fac2df88bb095e 0x16540bc841d0886 0x3fc44e417b833a) (w 0x1a3c0af808d004a 0x11e41c78391103e 0x16f427688c7138a 0x1654306860f07b2)) (q (w 0x962ea85c90b0e 0x231c0f681e30d9d 0xe3c1c883d9103e 0x1fbc2de88df09da) (w 0x1d1c01287f9069e 0xd2436386350386 0x10dc2ea88c90876 0x92c2ca841d089a))) (q (q (w 0x1c342c386c50f06 0x1fdc0e487cf004b 0x132a07fc19d02f6 0xafc4b48767074e) (w 0x70c38a861d03ea 0x185c32186e10c06 0x32c0b981770c6a 0x1a5436388d501aa)) (q (w 0x10742ec843b1282 0x175c15084af0fd6 0x6742ca80ff02f7 0x95a07fc19d1006) (w 0x3fc3fa41c98c2e 0x3fe0ce8a23033a 0x1f3c0cb89db1445 0x3fc2d485ad0ff2)))) (q (q (q (w 0x9f43f040ff833a 0x1b74470419d81ae 0x18ac338867f01e2 0x1f8411a88750cba) (w 0x1074291852504fa 0x1fec0ce827f0f8a 0x42a07fc0ff033b 0xd1c1cb41ed8aa2)) (q (w 0x952126c0050086 0x26140e1439189ea 0x1e0420e806d0e8a 0x1f740bc86930d8a) (w 0x11e413e841d0f2e 0x165422684370b7a 0x1bcc3ef43a7895e 0x11e413f83a70f2e))) (q (q (w 0x9f422684370b7a 0x192a1d3c595095e 0x10dc1d38a250a22 0x165413e841d089a) (w 0x35c45243a781fe 0x107425783a70f62 0xe9c3e68717074f 0x25f40ea43a784fe)) (q (w 0x9c410285d50887 0x157c2b281e904da 0x1b2420785510216 0x7a62ca85bd0746) (w 0x1b844f483e30995 0x232436388d50c6a 0x32c0f489690876 0x1fac20e8a1b01aa)))))) (q (q (q (w 0x11e41ba87f9095e 0x1e0c22684370b7a 0x165412582810d8a 0x7a61d3859502f6) (w 0x235447084d90879 0x226c36886cb0c2e 0x92136c41d01ae 0x1fdc125828102f6)) (q (w 0x165407f81e90a22 0x200c1d38a23074e 0x12dc21c4025874e 0x1443ed817b84da) (w 0x7a41bc87da83d3 0x9413e827f0f7e 0xde43df41e981fe 0x9fc0f485110fb6))) (q (q (w 0x7a607f802504fa 0x276c29381ab11c1 0x7a413e87e90357 0x7a413f87cd01fe) (w 0x1f0a012c0250fea 0x203c3ef827f02f6 0x16b402885a901fe 0x5ee07f8511004a)) (q (w 0x16042bf859513a1 0x11520f4c27f0b5a 0x7a40d587c1117e 0x16042bf85950ba2) (w 0x9407f817b04fe 0x67401285ad0f36 0x4b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(13,125356473065558),(14,515044718053547161499015979150),(18,1139547600761561152),(19,12080947341),(24,1121523314164293729),(29,109957672927297),(31,13208337187768711176199),(32,11437301115362016935943),(36,139103590383803),(40,1491011),(50,539806844418294389203784573063),(51,62871559003799854209179781),(53,10367538579524370612232),(54,9334957830937624436881),(58,62870636653085369849487496),(59,125351037247553),(60,1265603311491645448),(62,9187451443338951557268),(64,2287643984012358369288),(65,1612345298226110519),(66,1139548157161939118),(67,1040449725315408017),(68,4422080338314117699579800034803847),(73,1788082988123422751),(74,2941225),(75,12953534641),(76,1711436585125961788),(77,1117012568382709880),(78,549707643026093256057979797638),(80,1099004218327867565),(83,186922681163795),(84,15237379927543069720595),(87,41875671944170399535920279178701938843),(89,7932901679850289528979),(97,136901345394752),(99,153933775626259),(102,105565330874422),(108,1396163717401862163),(110,1396163716932059143),(117,4685720713594600153096),(118,8043748802220925706372),(133,130857387475110),(135,66527433064470),(139,959345893788844048),(141,1121523315305422983),(148,232751467765222564116929134614),(152,105561505669184),(153,981897982156251301),(155,2150158270771006118234128973406212),(157,9076897086833086128283),(163,86871887847441),(166,711654512695975969),(180,421967749017640905964235237204143015870468),(181,129757808558254),(182,1139547607808778304),(183,9003074083391570157741),(197,31435797993673398306619428),(205,11437445226701466550279),(211,30831298194880434066735108),(214,544992733207724063),(216,13134568226422474448964),(219,7261870197505461475076665401335846),(220,15237452002731508555814),(225,18791276561),(226,1513259508011958288),(227,7261835529744121302002566739296260),(228,238048294379556),(231,1860038328989442086),(233,106111328239668),(234,12483674284),(235,66527433400352),(236,169328347848749),(238,13134550210374361653293),(239,1535786853541388341),(243,959377234770362533),(246,127007486165158),(254,311992928795602618697113722910),(255,108202661339683947196882988),(257,125732343802867218601263118),(259,67101913924231918769062030),(260,1950128461331087391),(261,153936527097878),(263,247610980104290664207699984388),(269,153938137628689),(270,10920940921527000735752),(271,139103590449316),(273,37480722203630075017445425),(276,74356870862035935812698271),(280,1135043454063018081),(285,981897982156111924),(286,1396163716931960851),(289,2941239),(292,119688342092277903713206338),(294,564564738657337360201624641671),(295,18135842874291025558609932),(305,1135032458946576481),(306,1135026966690889852),(324,1396149423549374502),(325,13208904684753275101280),(326,959376134184804486),(327,1010266677818568859254495215669),(328,1270082716897075218),(331,549703412597448901392638066830),(333,1639378441399271468),(334,247725469846470678),(339,169329153187885),(346,75264709141078651300274302),(347,106115557081245),(349,103915996954781),(350,139100905971886),(351,139100905914525),(352,9003042556543501901988),(355,423386199433068552),(358,138546921807969),(359,229251731570724),(363,1031448573777313925),(365,2398324448454615752712),(369,9150661547879103561848),(373,454910296507809800),(375,106115691282591),(379,105015642783903),(381,153937466892319),(383,119860593524862),(393,13208413748962577801223),(394,108311694327940),(395,109411205955716),(396,116008275722372),(397,124804368744580),(405,153935319138335),(407,11953868503918762827780),(408,1121527164602957921),(417,954875284611965060),(418,968391031363379333),(419,1026937276964839556),(421,2150158273491421285300415744196626),(424,8456708161),(426,12618036870511105556559),(427,1012738319093439253098075930628),(428,12027664488512367419398),(429,2150187984958800258232302042628102),(430,66527433064456),(435,66195625320336024197562508),(439,963883583378350214),(440,1035941177416278150),(441,1035945575865442438),(447,27985092690),(448,9076798001593969074199),(452,116554742792257),(453,136904701567189),(454,1121513960731312182),(456,422001312835929896857198047927844512874502),(464,16912425057),(466,125352446599265),(469,20737630312),(470,19932323944),(471,1031442526463713481),(472,15053020595190753755202),(474,112709740839044),(475,12618144956902162350135),(476,113809252466820),(478,954875284611965077),(479,120406322233476),(480,9003074083391570084012),(481,544994935452770340),(485,1108012517094252719),(491,238047824592932),(500,1612349146651205687),(502,981902380337037398),(506,9076770979996205965462),(508,9002984003701568995476),(511,9076838540037124964486),(524,1135044007442743360),(531,1387164214124494853),(538,981902380739747986),(543,129756265054383),(545,619027450555899340452879655069),(548,73752334196780272759226532),(551,2576128492272046993798198600974340),(556,9076798003793396162710),(557,10920927395334150471688),(561,3514711),(563,999917878962077846),(564,1031440326299385988),(566,7969952822025367494789),(576,1040449725718405270),(579,126459139006569),(581,819741999438938135),(582,122609909481627),(584,2810167),(592,4464575992130976800823),(595,15436906723),(597,71637267500358471861739718),(604,762603103169254499858438660102),(606,73752444949314404689027219),(609,814636480773424968947277807624),(616,125357748330601),(618,139103590695108),(621,13208337187768711561223),(626,186923084324932),(631,129757741613220),(634,51510160965148391581760664216128339974),(636,37480722140567033904218156),(639,1860016886029533206),(643,13134550211474074665013),(645,7674633752569565028492),(660,4464580484184322654216),(661,4685936921012873895984),(662,981897982155677817),(664,1639370194458026028),(665,1139547058992291960),(672,117654254436417),(673,1139536614974202029),(674,1477236208014245956),(678,1648378493358686254),(679,1031448573777617060),(684,131407076245678),(694,963857187447693335),(698,7932955736241568268438),(699,135805055565988),(706,7674638256168252850309),(712,26297162157928486757777430),(732,15237433991081509568534),(737,1333122671218819079),(739,139102180974737),(743,544992186539212853),(751,10957937993567776989237),(752,186923755413509),(753,1112523264218669252),(766,1751936540138848260),(767,2810165),(768,1769950938648330244),(769,1787965337157812228),(770,1099008066954502308),(771,1751958533056086060),(772,1823994134176776196),(773,7748447747163028619411),(774,1121526065091354820),(776,1769972931565568044),(777,3800452665382795665430),(778,4685765758937125347336),(779,3547445),(780,1333121019938250790),(783,130857722839121),(784,186923755413577),(785,1121527164602982497),(786,257522661627167870579594682406),(787,3186967),(788,212945636025492529259076435972),(791,9076870067985376272585),(793,3514649),(794,3547417),(795,14462598659849064669190),(797,3318043),(798,3416349),(800,3514653),(802,869299194304913553),(803,3514655),(808,3481897),(810,3547433),(811,1540278906820018231),(812,4464580470438883541014),(813,1783483730447679532),(815,1819512527466643500),(816,3837377677628698861621),(817,1945622115810689074),(818,73752924623208216073109653),(819,18858303573),(820,136352327729249),(821,13135104156977221902372),(823,1477237857751474246),(825,19931594760),(826,3449141),(829,382851052330197028),(830,180871810433032),(834,3547447),(836,20736901142),(837,1026900988382969956),(838,3547457),(839,108312969494662),(842,626473226745202337639444160548),(843,3318085),(844,270245118056071190),(846,1396172513494884405),(847,262463237744594295481530769412),(848,436895897662758920),(850,3481929),(851,549700692219197856098387468438),(853,15301812324),(854,153935319138311),(855,14610298737421724516418),(856,900800198816596040),(857,954843394345042004),(858,1333140813227884582),(859,3210116312181546344477),(863,1099004218327802020),(864,3449173),(866,53332153114655),(868,1040450825162973383),(870,572004987136368669),(873,864771401797632064),(874,463918595878494263),(875,1026940575633997924),(876,981901280825409620),(877,1134987379439861884),(878,11437229051169701281801),(879,382851052330197042),(881,75566866777478066511241399),(882,3514721),(883,80273342496894),(885,963850593599782998),(886,9076870067985174880457),(887,3481957),(891,3481959),(895,819735405523927094),(898,6916564144430119932265323301150743),(899,1035908187637710950),(901,80273342496864),(902,139105000005820),(903,725166955476254736),(904,169328347815965),(905,1387177408666705956),(906,762603103169254499858438782982),(908,1117012568181407864),(911,9224227824150620070042),(912,2576128490155799620174094440783916),(915,10367556615365907464228),(916,1040455772025577638),(917,3416445),(918,153937466810376),(919,3121461),(921,3383679),(922,983027757818548728225922727940),(924,7121289985950399856799),(932,1026930674659663941),(939,15385971725539604209717),(941,1477237857751474244),(944,1396172513025081366),(948,76473782561670216896233653),(949,11400574283493642354724),(971,51682885673015),(972,2150098843603716468584701136879620),(974,103374521194786396806873110),(975,117658348167263),(976,1121523315976560737),(977,138546787590241),(978,138555109081185),(979,8389599328),(980,11437553330685045162015),(981,1071983720276615343),(982,262468981064678267941168398340),(983,102762605831897403118108676),(984,136902150111284),(987,32038895664264827462058000),(995,1842020080779714564),(1000,116561655931012),(1001,1787965339640979460),(1009,12101532530700077023249),(1014,16644022392),(1022,18791194631),(1027,1121532109115932726),(1028,73753182891143744275939525),(1029,46733807845384),(1031,136905774579814),(1033,130304208838788),(1034,9335151505515361239240),(1035,423386199433338912),(1036,9335151506615074193608),(1037,8449581680390569533588),(1038,119860593524832),(1039,108313976340645),(1041,1116972980930379896),(1042,1139514621720789020),(1043,9335178535360133603501),(1045,968373436358566035),(1052,18790662151),(1061,1860038328989499447),(1069,10920940922625841201160),(1076,9076838540037124972679),(1082,227056332455986),(1087,10920963441173062778888),(1092,1099008066954502340),(1094,76471790025018298937933876),(1096,139101174472878),(1100,12618036868861838114889),(1101,1540282755446382614),(1103,3416421),(1104,3468379737510031573000),(1105,12618144960200697258015),(1107,169328817659957),(1108,3383639),(1109,3383607),(1110,2547993),(1111,571987392802848799),(1112,153937466810400),(1113,9187519004480523280566),(1114,1265563178176757782),(1115,1540282755446104086),(1116,11437373172956055117855),(1117,22817726549),(1118,62870636662092569238446216),(1119,1067452076055625780),(1120,1067469668241670228),(1121,9335178535360133603509),(1122,7121298999746992775313),(1124,572010484829167686),(1125,2531613),(1126,1121523316177813670),(1127,136905708208341),(1128,136905574113496),(1129,139104932790487),(1130,3416405),(1131,1139544861513105604),(1132,25692699239116720486719500),(1133,8191327264457543114887),(1134,12986944727088527310875),(1135,1121526064957112516),(1136,169328482099236),(1137,136905774579798),(1138,136905640345652),(1139,139104060145843),(1140,139104663568468),(1141,153933708501014),(1142,139104663568436),(1143,13208332683068834390054),(1144,13134550210372348305444),(1145,169330361204789),(1146,572004987136368648),(1147,3416373),(1148,169331569106994),(1149,382851051860410404),(1150,3136315825087020679204),(1151,2924885),(1152,31435797993682746101760036),(1153,2924841),(1154,3514709),(1155,66527433515093),(1156,3383655),(1157,9334921792243591536797),(1158,864790093025255476),(1159,12581147876616525348872),(1160,74357940935341590908985522),(1161,1333162799031156744),(1162,1121531563521777865),(1163,1387141674270367780),(1164,267426484283635815526437519368),(1165,12618144956902162448454),(1166,9150553435095270719608),(1167,1396149973036736550),(1168,572004987136647199),(1169,15385071003414905397316),(1170,1139540463332106397),(1171,10920940921526195453990),(1172,15973351505),(1173,13422952457),(1174,154484940881956),(1175,196269603987506),(1176,136905708314840),(1177,1099004218328064196),(1178,869291495843684413),(1179,869299193498804257),(1180,16711868629),(1181,100067437764742),(1182,117656133574742),(1183,262470492295739760873408970758),(1184,51682885672982),(1185,71937838568131166416920721),(1186,22817710131),(1187,238718270457511944),(1188,864795044384989340),(1189,3514697),(1190,454911396824973365),(1191,105561573007457),(1192,12885925985),(1193,22884384776),(1194,116556621946964),(1195,1531279404348096585),(1196,27917549576),(1197,136902150701110),(1198,207263646523428),(1199,116561118240852),(1200,1108012517093335079),(1201,74357940935341591244529842),(1202,8412616116498780954676),(1203,1396185707164639263),(1204,105563586043937),(1205,47834460323862),(1206,572010482681421855),(1207,1139544861513105572),(1208,1261048029985816593),(1209,1135044007576961088),(1210,2531609),(1211,27985092676),(1212,46734747369494),(1213,1396172513494884383),(1215,391859901523484704),(1216,1387177408264028189),(1217,1135012667737473121),(1218,18858287186),(1219,1396163717401862197),(1220,468400751941779464),(1221,1026938368556441637),(1222,100067236438167),(1223,1711471770639220844),(1224,1616847796462731332),(1225,25233924197),(1226,12101532540045925842961),(1227,67102393539577835217404049),(1228,62871559003799854343397511),(1229,13208364209916567396390),(1230,74357940935336641697374386),(1231,10920940921526195453960),(1232,9187541525228378857685),(1233,1099005318040944804),(1234,1099004218328064201),(1235,13134568226422474448932),(1236,1108016365720871110),(1237,9261364533069014925476),(1238,9298185943824139460677),(1239,1108016365720846471),(1240,1116998822607650870),(1241,153937466613789),(1242,153933574184968),(1243,869299739899117598),(1244,544992735355199517),(1245,4685864854622742945823),(1246,106115691372716),(1247,13208337187768711561271),(1248,207264720527413),(1249,9150589481488032718968),(1250,981897982156210240),(1251,98964570316852),(1252,9076798001593970114583),(1253,869299194305134752),(1254,25233924199),(1255,869283249304879120),(1257,9150553421901131186296),(1258,22817710147),(1259,9076838540036319576230),(1260,37480722203628425615786033),(1261,391859900516835366),(1263,1819522426494091308),(1264,9334903780586948034588),(1265,139102516133916),(1266,9076798001594171465878),(1267,122609775247516),(1268,18790744069),(1269,106114751381520),(1270,382851050249568273),(1271,1396146124410372127),(1272,12885893217),(1273,98962556592180),(1274,13208337187768912715823),(1275,12080128052),(1276,8389394497),(1277,15385071003414905397284),(1278,270245117116547094),(1279,169337474703413),(1280,129756131041456),(1281,900825487114215496),(1282,9187586568370471469256),(1283,100063947268150),(1285,20871553106),(1286,138546988941377),(1287,138546787393601),(1288,62871780364728738858016904),(1289,8523220015354763010198),(1290,436895898602577942),(1291,436895898602283030),(1292,169335864074290),(1293,572010484829167638),(1296,139103590703292),(1297,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728679,get4 s2728679 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728679 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c07fc5510ac9 0x17242e587190136 0x6762a8855e82f7 0xcd440f817b104d) (w 0x167429a84eb09da 0x167440a41ab89a6 0x81408541e989a6 0xcec0c284f084db)) (q (w 0x12e025850886f3 0x159a1d1c40b0995 0x25c19a8133081e 0xe9e27684eb0b92) (w 0x218a1f1c1e909a1 0x158429a84398a32 0x13462a9889088ab 0xe9a26cc59d12dd))) (q (q (w 0x167438680490b0e 0x17bc43243a78a6a 0x149e28c887a8a4b 0x183e1f185bf874e) (w 0x14642b0853510f5 0xae404b88910aa6 0x121a307c60f0c3b 0x16fc41f4643874e)) (q (w 0x192e3e884ea8b7f 0x144432ec3a710ed 0x1d603a89bc8d27 0x40431989b50ef1) (w 0x23d40df87910ca6 0x91c3ac829f00ba 0xc1404b822f0b96 0x1b144354653842e)))) (q (q (q (w 0x1b3e17986c58f22 0x1c7a362c1610d89 0x2622368c1010b96 0x3d2379c05d029e) (w 0x4043bc814f130a 0xa7c02e88f50f22 0x8bc2e582470eb2 0xa0c20e8305012e)) (q (w 0x18d40e147178496 0x58c21d87590d8e 0x1de4366879110d6 0xc2a362c41d0d8a) (w 0x92c14187170d9e 0x9444a80250d8a 0xd8423d84aa8d9f 0x26c0bd87190bb6))) (q (q (w 0x1d620bdc497093e 0x1b343c8806d13da 0x113421b817b0ef2 0x9e43f280d7083a) (w 0x20ea0bdc02509ae 0x20ec0bd80250cba 0x1b3c3e488ed1102 0x5ee0128895004a)) (q (w 0x21dc23dc1790cf5 0x220441d81ab083a 0x5ec16287c90542 0x67c221417b804a) (w 0x21da0d5c5b104ee 0x25c329804902f2 0xbcc18582830f92 0x1744da44438f22))))) (q (q (q (q (w 0x250406884428957 0x194e01282830d8a 0xa0c32984bb0885 0x110e01286930d8a) (w 0x2252329c19713b5 0x13ea221c0250886 0x1a14484826b0bca 0x133c21d86c70d7a)) (q (w 0x19740cb80d7083a 0x26c401286930f2e 0x9444a8443004a 0x5ee0bd80251076) (w 0x107450b87050875 0x17960bc86948887 0x22440fa844310d5 0xb1416587790f92))) (q (q (w 0x5ec44388210542 0xe9c431417b804a 0x20d232ec8310887 0x19721f1c51507c6) (w 0xf8c321860f0bde 0xf8e4838519086e 0x149404b855308a9 0x115648385150bde)) (q (w 0x224422a860f1109 0x10dc28a83e30572 0x50418543e3920e 0x2400686b088ab) (w 0x35c3ed4525801e 0x21ec1d3883e8c1f 0x5ee1f1817a8c87 0x19821f1c97504ad)))) (q (q (q (w 0x232443546618a36 0x21dc0f48881069e 0xdd43e4841d0cc2 0x1986012843702f6) (w 0x241a268c4d10ac1 0x5ec330867b8a3a 0x35c03182c68cc3 0x1ac4257886a8d63)) (q (w 0x25a358c17b004a 0x1ac44d846c58092 0x5ec33d80250cc2 0x198401288948cc3) (w 0x27120bdc17b0cf6 0x1c342b085c90aa2 0x13ac0f581e307b2 0x14d426984ed0782))) (q (q (w 0x14543fb87f90b3a 0xd840f646618a32 0x1ffc330890683db 0x3fa330c17b004a) (w 0x14ec2b340ff881e 0x1ffc28c89068cf7 0x157a358c17b004a 0x7544e28553081e)) (q (w 0x14d438680490b92 0x15841c3826c8d9b 0x1b3415e85530abe 0x134c2a184eb066a) (w 0x147428a87ef0ff2 0x1ac43fb85350b42 0x940bd87ff120e 0x161c3d040258cc2)))))) (q (q (q (q (q (w 0x9b62f9802482f7 0xcc41c3c55303a9 0x198629e85870b96 0x6ac40e827503d9) (w 0x8cc1548773092e 0x1b1c30b825504ae 0xbdc29d85d50876 0x103c0ce46b18a7a)) (q (w 0xaa43b9849f103a 0x10ec363861704ae 0x1e2c35885db0b92 0x9b43df81791242) (w 0x9417e841d0502 0x1ac62a882fe833b 0x1df43ca82f70355 0x95412b82330552))) (q (q (w 0x1b1c06280d10c2e 0x10740bc843b12f2 0x19843e6802502b6 0x70c3ae41ab8a7a) (w 0x75420986350b8e 0x10ec2a986b10d8e 0x161c2e485cb0662 0x21bc20e81ab0bb6)) (q (w 0x225401282fd0502 0x10dc23c419d833a 0x6ae41d88d1089a 0x9b443d419d833a) (w 0xe5a0cec19d10c6 0x1e5420b8a130062 0x14c062831d0eba 0xbec07a80ef087a)))) (q (q (q (w 0x19e431989050386 0x56c20e817904ae 0x179217dc7cd004a 0x104c35887cd0b92) (w 0x14f40f285670ac2 0x79417d886e83cb 0x1efa0f2c2a1083a 0x10740f2826d08f6)) (q (w 0x9417e82810542 0xbee11388bc83cb 0xa840f2894d0f91 0x79403b886283cb) (w 0x1de0d58025033a 0x22520cec5510dd9 0x21ac2ca81ab84da 0x8142b041e58b2a))) (q (q (w 0x1de0f28076840b 0xec420684a90995 0x3bc1aa87c70d76 0x1b8419683290386) (w 0xdfc480862d0d96 0x56c0bc8511099e 0x223c414887b110a 0x1dc4378025083a)) (q (w 0xd5c14741e58f9a 0x1b0c11c86170dde 0xcb421d88fb0d8e 0x5e426789010652) (w 0xdfc3658511083a 0x107443188651022 0x79403b826d0ba2 0x942f987be80ef))))) (q (q (q (q (w 0x1a5203bc1e500ee 0x269a0f2c41d0bb2 0x83410242398a22 0x9417e8284840b) (w 0xe3c0f18566841b 0x1834136c3c109da 0x11e4442828f89a6 0x16f429a844d086e)) (q (w 0x20c21aac59d0b5a 0xd542f98865051e 0x16b42de8535004a 0x5bc1e0428f8b3a) (w 0x16742bf85810e1a 0x171c1e0416f8a6a 0x176c3ae8587082e 0x157a1aac5350b3a))) (q (q (w 0x13bc27d838f0a8e 0x5c40d481b30ae2 0xa842eb81e504a6 0x56c0e180f506aa) (w 0x185c31a80250a6a 0x10ec35e89090d8e 0x113421b8479083a 0x17cc0b7859d0b7a)) (q (w 0x9b446f41a9804a 0x7960a887728367 0x86416f82bf0602 0x1c34150871503ea) (w 0x204443381b30b0e 0x16740b785bd0a6a 0x1ff44378831054e 0x1a3431a86170352)))) (q (q (q (w 0xa3c20e843b0d8e 0xbf41408077004a 0x27dc0124077804a 0x78c276407780ee) (w 0x1dc10641a98782 0x8362d68a0480ef 0x752136c18f0215 0x161c2e5828f8796)) (q (w 0xb7e1f7855e854f 0x1c342c3880911bd 0x2212180c5350b2a 0x113410643558be6) (w 0xbf414084370b2a 0x1de03b8375004a 0x1dc0d5c1ab10d5 0xd5e31681c280ef))) (q (q (w 0xb521bfc49108a5 0x11fc07d42938526 0xb560b9825081f7 0xa7c058848f0869) (w 0x18ba058c2470dc6 0x165c468429f8b5e 0xec62888506871f 0xf2a1bcc5a506f1)) (q (w 0xc443d643cb8b62 0x11ee0ed84f8881b 0x2232107c30d041d 0xc3c1ad447f8ba2) (w 0xd2e187834a86b7 0x6ca0e3c179038d 0x9ec03b41b38b2e 0x35c50a886e891f))))))) (q (q (q (q (q (q (w 0x12463f48025083a 0x1cb2126c24d1275 0x123c24844f980c6 0x942f987da8923) (w 0x175e29a87688a0f 0xd840f6824d01fd 0x125c24f881d081e 0x22ac020835a849b)) (q (w 0xf9c194862b096e 0x25fc35b88b1102e 0x10606b82dd02a2 0x218c020824d0ee5) (w 0x17cc43384f7086e 0xcd40994041804a 0x67430686050b92 0x16a42ca85350bae))) (q (q (w 0x106283804109a6 0x21940cb8a0b04d5 0x35c2f982dd083a 0x1062838041004a) (w 0x10401285f31061 0x10603b8491091e 0x226413d88d10fbd 0x56c07a862b1152)) (q (w 0x1f6a099c41d095e 0x10dc23c813304f6 0xdd40128595089a 0x93618e880a8267) (w 0x21f2099c0630265 0xd241a58873119a 0x36432b818f087a 0x22ac454895704d6)))) (q (q (q (w 0x18b431584b711aa 0x35c27c86d5058e 0x1074031813305ba 0x1dc2488041004a) (w 0x103c2aa85648083 0x55c02f80f480ef 0x242432881c681b3 0x10602081aa8267)) (q (w 0x1a9a0d5c5f310d5 0x13f2163c2f7132e 0x13fc31542438486 0x7b449d80fe85ef) (w 0xd2e0028009066b 0x7b419a8043072d 0x103c1a583470d92 0x18942b885908087))) (q (q (w 0xdfc3d4434781ae 0xa5a1a5c4bb01b6 0xd440124207840e 0x145443242978082) (w 0x942f8829686a3 0x145444240258082 0x17240ce82fe852f 0x7ac1e0435b8afe)) (q (w 0xc6a1b0c4d30c0a 0xdfe006800f0012 0x1f021cbc20d1099 0x12743b943e78a36) (w 0x123e0bc8946887b 0x22d4077449180c6 0x1d5a065c4250196 0x14d40d944b791ee))))) (q (q (q (q (w 0x11e225dc4d311a2 0x13fe46885351342 0x1f5a283c49d12d1 0x245442145d784fa) (w 0x15922f2c5a911d2 0x1b411788910aa6 0x124c19e82e28c4b 0x14d427581a90ac2)) (q (w 0x22a43ce42e389a6 0x18be316862b11ee 0x18963ae84170c49 0x27a330c4d30a9d) (w 0x27e046813d07e2 0x1a3624984990e31 0x4624984990021 0x1a5615182ad0cbd))) (q (q (w 0x5f4213832711e1 0x109e00b84e0864f 0xe42123c24704ed 0x12bc1708453084a) (w 0x9a40ca826100a2 0x261c44a8391846a 0x18ac47b88ab1152 0x138644380d70c5a)) (q (w 0x2452353c5e51061 0x8bc2b246b78b52 0x3400783148d77 0x5a2365c341067a) (w 0x18ac079416982e6 0x14411a81688d9b 0x35c245416984c2 0xb940c8891e8917)))) (q (q (q (w 0x137e0bc84de85cb 0x1a32367c8f711f1 0xae404b889100ee 0x24240ff4077874e) (w 0x1b560cb85b883ff 0x35c11a81970539 0x9a415681fc853b 0x23dc45588a7130e)) (q (w 0x8d4077862d0c56 0x1b3c33f46e381ae 0x1962382c2350ddb 0x196611a8515032e) (w 0x187e2ec861f0995 0x1a6238ac07710ed 0x1a6611a80d702a6 0x98438bc24b0505))) (q (q (w 0x22a445b82528e5b 0x1d5e316862b11ee 0x10fa3b4c0d111d6 0x25c448868d0bb2) (w 0x23e438a47978572 0x22a445188b71076 0x23ac316862b11ee 0x1e4424e877901a2)) (q (w 0x1c564408895095e 0x12e23abc75701dd 0x18c07a862d11ee 0xd5c3ac479b82a6) (w 0x8dc4fa847a86af 0x5e425b88f90de6 0x20ec03b869310ee 0x1ba4265840b0812)))))) (q (q (q (q (q (w 0x18ac31a88f71212 0x54c2e881c30c5a 0x19143ac849d0ef2 0x1f9438a82f30f2e) (w 0x225425788810e5a 0x12bc3b4879080ef 0xb2c3bc82a1112a 0x1a4e31981c28813)) (q (w 0x95c4a186790eb2 0x21dc3f28179033e 0x92c2cf82e30d32 0x14d41b046f38aa6) (w 0x25c379840886c3 0xb2c15c88910ef2 0x5e431744098542 0xb8c06888771366))) (q (q (w 0x1842317c24b0b3e 0x8042a687090e22 0x114c1f5856b0bce 0x118c39d812b08ae) (w 0x1a1407b88f70c8e 0x22e4094867f0d06 0x3de11a82e701b6 0x1e4424e862f0ef1)) (q (w 0x3ba094c895095e 0x3fa100c0d709c2 0x9dc346818f1226 0x8cc45b883b018a) (w 0x194437488f90746 0x18c431a88f71152 0x1740e1862d0c56 0x16c417986450eb2)))) (q (q (q (w 0x21dc0bc82010fca 0x92c2cf82e302a6 0x1024094849d0ef2 0x1de44a84af00ee) (w 0x4a60a280d10ead 0x1e7c15082cb0efa 0x190a100c795089a 0x1e52171c50d0a26)) (q (w 0x8044f182e31372 0x102606d86d487d7 0x126430f855505fd 0xfac44244e18926) (w 0x17bc10043eb8bde 0x132c35889288403 0x16fa2a6c4930932 0x17bc2a645bf8a3a))) (q (q (w 0x249c0c781ec8a9b 0x1b1420586ab107e 0xbfc2a6821713d6 0x17bc24984990996) (w 0x15340a2877c8a9b 0x1c8c32a86e5093a 0x8042df85b70e4a 0x11343cf879507d6)) (q (w 0x35425c42018bde 0x1d74208856287d7 0x138417f81550aaa 0x224424984990bb2) (w 0xae404b82cb0efa 0x55639186e50bde 0x1d7441f834f0fc5 0x15542b18411081e))))) (q (q (q (q (w 0x124c24c85d905fe 0x185c1f5810e89c3 0x13821f5c5b70e4a 0x1c8c4a58155098e) (w 0x25c44282970b6e 0x13862f788910572 0x16dc0aa84c907d5 0x1df40fa84e10c3a)) (q (w 0x223c15082cb1122 0x1d720aac5ef1052 0x1b8c0e189b70c8a 0xfae08f888f05fa) (w 0x16dc392863502a6 0x54c2a64297852e 0x1c9439186550dca 0x1df414b85bf0b6e))) (q (q (w 0x17bc1008155093a 0x1c9431a83ea852f 0xa5c26485bf0b6e 0x8040aa849d0efa) (w 0x19a203bc0770bde 0x1de03b815593e2 0x3da100c1530539 0x1a3207bc4af028a)) (q (w 0x123409e429781fe 0x27e045809f026a 0xa764c984090e35 0x36c14e86130c85) (w 0xdec079429d858a 0x132c17f81ed107e 0x115c0c784930932 0x18d445485b90dca)))) (q (q (q (w 0x264c392871b0e46 0x15842a1838683db 0x14d426986c50092 0xa7444281ed10f6) (w 0x1df40a282c501b6 0x1e540e987cd093a 0x17bc03b844d0f3e 0x35c10d41ed82aa)) (q (w 0x1d744c987250c6a 0xa763e682c50c8a 0x1c6c3428909036d 0xb640cb89930e4a) (w 0x18d410d41b7853a 0x1841c180d70d52 0xa76322875d0816 0x6041bdc44909e5))) (q (q (w 0x161c2c5829d05de 0x190c29a870d069e 0x167c17181b710f6 0x20fa0dbc7cd058a) (w 0x54c079862500c6 0x1c9431a80d70436 0x1264358429d9326 0x1b142b082e38926)) (q (w 0x221414e887b0a6a 0x12743be82c5036e 0x17bc03b81d30f9a 0x18da0dbc15503da) (w 0x1804095854b0a92 0x174323873b0bce 0x15ac212805900aa 0xd2c07586830d0a)))))))) (q (q (q (q (q (q (q (w 0x344173819712f6 0x1e4441089b10257 0x8bc14b883a83db 0x86c079875900c6) (w 0x12c4173884b0c56 0x34424e8779028a 0x12c40f688811362 0x12743bc8791028a)) (q (w 0x6dc3e48155112a 0x8bc508414580ee 0x3cc3ac805302c6 0x20ec315809b0436) (w 0x35c0cb86130b72 0x1ba4265409b8776 0x104449580f30c6a 0x7b606b8401081e))) (q (q (w 0x18ac1a4826d0b71 0x1d6402e821b1142 0x15440f68565045e 0x1f9406b809b1102) (w 0x1a34257815304f2 0x1de40a28155112a 0x1dc0db87c9093a 0x26e34c875e80ef)) (q (w 0x1db20a2c6990eed 0x36c0a286130d32 0x4a43b2409b8136 0x1b3204dc09b0f02) (w 0x185c47c40db9096 0x5e449782388253 0xa843ab4145846a 0x1dd443980f6836f)))) (q (q (q (w 0x1d7c0a5812a83db 0x11343cf82010efa 0x3da136c26100a2 0x22143c7877710fa) (w 0xa5e4ba88f881ef 0x18c06d429d91d6 0xa743be876d05ce 0x36e06b82350296)) (q (w 0x18c0a9829701e5 0x1e7c06d87850ebe 0x36e06b8235089a 0x36c43d81ed0f19) (w 0x127413680f70d6e 0x15cc48d40db8b3e 0xa7445488b681ef 0x7b64d980d10c56))) (q (q (w 0x7b4136c27d0ec9 0x22a407b88f883db 0x3d4316862b11ee 0x1e0207bc34f00c6) (w 0x11343cf81ed04fa 0xa5e13e87dc83db 0x36e24e80db03da 0x26c27582a11441)) (q (w 0x16f413e84ff088a 0x14d40b7849d122a 0x167c226879f01b6 0x1edc02b86028137) (w 0xb940ed82e10cb6 0x247c0dd823d01ba 0x14ac2888705028a 0x14411a81970bbe))))) (q (q (q (q (w 0x19aa02bc17904c2 0x158419886ef0a5e 0xc1c12885530cee 0x71a06dc2a11122) (w 0x144437b81bb00b2 0x1dd434085df02f2 0x65c10082690efa 0x23e206ec0d7046a)) (q (w 0x1ddc0e3c1530d12 0x133439341ed90e2 0x154408b83310436 0x14f417780110c8a) (w 0x1db428d85d10a5e 0x4208bc59f0d6e 0x36c08b85db02f6 0x5e40e3876d0a36))) (q (q (w 0x212a008c59f0d6e 0x23dc45588a90722 0x3bc06dc62d0c56 0x21cc3ba84af02a6) (w 0x3740f6801110f6 0x4624e823501ae 0x14c3a28309013d 0x19e431980f50386)) (q (w 0x95c1778097018a 0xb2415c8891036e 0x1fa4257844d0542 0x70c3a240dd82a6) (w 0x12dc177862d0c8a 0x3742ed852f0a7a 0x167c2bf85ad0eca 0x1f5206ec51102f2)))) (q (q (q (w 0x9f40a987e901ee 0x374136859f122a 0x201a06ec011052e 0x7dc3db40f78b5a) (w 0x7640dd83a3046e 0x23dc32886e911f2 0x262431686310c6a 0x146c031811781ea)) (q (w 0x1fa43f087d5095e 0xbf413e817902a6 0x3dc48a826d052e 0x1274008859f01ba) (w 0x15841f980088023 0xb2418381870ace 0x13ac27785870e1a 0x124c24c85bd088a))) (q (q (w 0x3762cf853502de 0x4606e80110135 0x1adc07980630f71 0x4ac42587c30c56) (w 0x1ec406887b505ce 0x12bc03b859f0296 0x84c00e409b8f9a 0x1b42b282cb1122)) (q (w 0x58c11784170b8e 0x18ac10d87430932 0x65c30985b90f72 0x2244322401d81ae) (w 0xe8c08587430aa6 0x16e437482d9031e 0xd2431586351096 0x18c0a988a101e6)))))) (q (q (q (q (q (w 0x1adc24e87b90ec6 0x167c06b801d0f86 0x12bc04d877f0f62 0x4603b80110f9a) (w 0x7643d85f30fed 0xa0204dc3550ff1 0x4ae00880d184c2 0xaa43cd82191311)) (q (w 0x228406a851102f2 0x356031815b069e 0x256477809508b5 0x20a444780d513c5) (w 0x8e419089d881ab 0x195444f81bf0762 0x12a433786a90d46 0x18c06a84c7095a))) (q (q (w 0x200c414883f069e 0x245428881790ba2 0x3562cf80770b5a 0x182447b889f064d) (w 0x32c07a86950c5a 0x14443b389690f36 0x64c0cc87eb0ff6 0x1fbc24e8063012a)) (q (w 0x245406a85f3095e 0x2562cf80770b5a 0x56c03183e301e5 0x1d5a065c803107e) (w 0x31406584af12d2 0x61c00281a504ee 0xa844a481eb0526 0x161c2c781710e1a)))) (q (q (q (w 0x16f422284eb09de 0x25400e8535093a 0x3342d6891509ee 0x442cf80770256) (w 0x32e1f180f4812b 0x18c4f180d58552 0x5e4401883f02b6 0x146c0bc811682f7)) (q (w 0x1fec3f7850700c6 0x740bd85f3095e 0x245404a809b09fe 0x113409580cd0b5a) (w 0x7600880770b3e 0x4400e89f30f65 0x7633e83828023 0x25619b85e31229))) (q (q (w 0x26e46885351341 0x15bc12141178b3e 0x13e2095c59104d2 0x36e06b84af01b6) (w 0x184c00ec4c70039 0x5ee06b834f00c6 0x1ae079806b0101 0x4ae1a385730255)) (q (w 0x1d7420b839b0692 0x200c035805300ba 0x5ec41f847704fe 0x2520bdc19701ae) (w 0x21ec41f80958a6a 0x167c0bd85110a2e 0x12743be815300ee 0xb8c085417b8022))))) (q (q (q (q (w 0xd2400e84568327 0x18ac0c788a90326 0x18c28d80f300d6 0x9fc41f887b1006) (w 0x5ec44286b7022e 0x54c03b859f01ae 0x76008849d0efa 0x743f4827b0021)) (q (w 0x9fc0b6401d80ee 0x1dc00e85f302f7 0xeac12b40118022 0x12ac3a8401d8542) (w 0x1c9417986350c8a 0xa0c4dc85b70f16 0x5e424e8773003a 0x1efc43588630872))) (q (q (w 0x184294401d8022 0x10444188751069e 0x15542b18401081e 0xd442498499103a) (w 0xd84183889110ca 0x1152030c5350b3e 0x18c3c580f505e6 0x1c9431a82831372)) (q (w 0x1974362851d0b6e 0x12743b984d700c2 0xfec2b1406190d6 0x44030801c80ef) (w 0x1862f8886e803b 0x4443581938fea 0x1774250401d803a 0x6663ed88650516)))) (q (q (q (w 0x1e2c3a882ef0c89 0x2220dbc143029e 0x1d442078335045e 0x14c031805d1062) (w 0x66406b81b701e6 0x12743b982790fb6 0x1c9431a881d058a 0x1fd42db871b1212)) (q (w 0x4421c88630be2 0x1d440a780f28113 0x158c418841100c6 0x66406b8551033a) (w 0x15fc2c382790fb6 0x734115853d010a 0x18d448480890396 0x20742db87250e36))) (q (q (w 0x12743b984930932 0x17c43fa88630872 0x44435801d10de 0x60421f81d4810b) (w 0x172424c881d06f6 0x1b1402485870b16 0x14d42cf82c50e1a 0x66620887508113)) (q (w 0x21ac04280890325 0xe6a00ec01d0022 0x126440e4085881e 0x53c4b840898926) (w 0x4ae06b812a836f 0xd3c09541cd832e 0x2ac060412b832e 0x7b649684f883b3))))))) (q (q (q (q (q (q (w 0x1efc10cc23502f2 0x1f6a10dc86302f6 0x1fd410d823d84fa 0x99a10dc011003a) (w 0x108c190886f0e42 0xd2432b85450ae6 0x1a942a8821d0216 0x219445588a90ca2)) (q (w 0x63c0cb862b0c62 0x2044031806b01e6 0x4406b83e110ce 0x12743b9808902a2) (w 0x5e406a421d8022 0x9ec3df424382a2 0x8743ed80630486 0x1dcc431801d0436))) (q (q (w 0x444188011093a 0x1fd40bd80dc8437 0x13bc0b880d481bb 0x16f4222815100c6) (w 0x37429a87bf02de 0x5ee2cf849d0ee6 0x65c43289a111a1 0x54403180d700d6)) (q (w 0x1dcc0bd827b0fb6 0x14d4418859f093a 0x4400e821b01ba 0x65c382826880d7) (w 0x1efc06b80dd846a 0x16d42f2886504fe 0x5ee13e87db004a 0x15941cd82170d69)))) (q (q (q (w 0x151c1a48089081e 0x194437b899b09fa 0x21bc16e826b0d02 0x35c0cb84cf08ee) (w 0x1794432817b0fea 0x1ac43180250b6a 0x24520bdc011003a 0x167c0bd87db0b5a)) (q (w 0x5ee008801d00d6 0x5ea10dc53511bd 0x742cf806b012a 0x219204ac51b00d7) (w 0x218c2cf85170136 0x1ac00e8011012a 0x218c19b821a812b 0x245443285810a22))) (q (q (w 0x1ac04a88310d4e 0x16d4008859f004a 0x15642b14011803a 0x1ae2f78850803b) (w 0x234204ac0250022 0x146c0e6409b88f2 0xd3c0128011108a 0x5ec1cb87d682f7)) (q (w 0x254474844d108e 0x440128843105a 0x2134474844d0136 0x940088843012a) (w 0x736125828082f7 0x4aa10dc56b0bcd 0x26c423812b8a2e 0x1f5c012882d089a))))) (q (q (q (q (w 0x5ec2ce844d041a 0x444218095109a 0x1ac4214095804a 0x26e012801100d7) (w 0x9417e884900ad 0x10c36c40578022 0x71c3b7849f092e 0x8d442388d101ae)) (q (w 0x1eec13e87d700ae 0x23a4426885104fe 0x210c04a88450136 0x1eea021c011004a) (w 0xb143eb876f0402 0x21341d3827d0596 0x15e04a80250022 0x15c423827f0975))) (q (q (w 0x10c2ce806b109a 0x440128843012a 0x44012884312be 0x10e199881c8023) (w 0x114202bc22703a9 0x2782035c30f0622 0x5e412b4095904a 0x3d40be84268137)) (q (w 0x2214289883e82f7 0xe74022839282fb 0x103c2098008808b 0x876176871e841b) (w 0x89e0c2834109e5 0xc8c0c585731201 0x2452128c1790a36 0x23fc0d8426b8b32)))) (q (q (q (w 0x17cc13e87fa84db 0x17bc433428390ce 0x26a2141c283110e 0x49c077428b8aa2) (w 0xa0c44741218242 0x23cc21d41278fc2 0x23dc46a82a10507 0xa760c887988527)) (q (w 0x68a15cc3d100dd 0x13e2828503009e 0xac4129872f0ba5 0x5dc19288fc8347) (w 0xc3e008884085c7 0x252c07983810705 0xc4639287230c6a 0x75a0a7c14f06b9))) (q (q (w 0x14741ae43218286 0x217402088e8864f 0x116c0fb81be8083 0x6c20dfc17900c6) (w 0xfdc2b141f78646 0xcd63b588f88667 0x23e21a3c95d0b6d 0xd2e47b88d5128a)) (q (w 0x1d021a7c179068d 0x43c0a3873f11d6 0x51e2db87250c6a 0xd561f680250db1) (w 0x1eba118c0110461 0x178407780f5006a 0xe0e2d489a88703 0x13f216ac2af05a9)))))) (q (q (q (q (q (w 0xc4c07980370072 0x1f6401287d6806f 0x1ee41f3875a8073 0x255a189c7bb12ca) (w 0x237a1c3c2510ade 0xe462cb84f11026 0x6e634d81b90c21 0x19da1cbc4210875)) (q (w 0x4ce11a86710266 0x9da1cdc5ff0cad 0xe8e2d980e705e6 0x1f2163c0e7058d) (w 0x18c07843d188e6 0xf8e2c6833087c3 0x225a1f5c2b10dbd 0x102600883ed8bee))) (q (q (w 0x21bc13f84239006 0x225a213c47310c2 0xdac145443f8022 0x166447185bc8517) (w 0x114635886228893 0x72c0f181ef02d5 0x1156095883e8397 0x203c22581cb03ce)) (q (w 0x166446785830b52 0x9ec3f4825d0892 0x11262cc88d083cf 0x21443e6842703cd) (w 0x9f440141e7912a 0x238c095880e884f 0x3560a880d4891b 0x9a406b88e31229)))) (q (q (q (w 0x1fa44428235032e 0x12862cc827d0d6e 0x1fa433f8235059d 0x200c0b8827d0942) (w 0x203c10087e8859f 0x1df413585ad11c6 0x12741f6420190de 0x21bc16782010943)) (q (w 0xb3e250877c8403 0x18c0b8842701aa 0x22544378201107e 0x1fa424688ce81ab) (w 0x2254100883f01aa 0x7b611a81ec81ab 0x21ba100c33708d1 0x108c437448d8bee))) (q (q (w 0x1582250c47310c2 0x7bc0f181cb0d62 0x32a0f1c4950936 0x78c3be81530562) (w 0x5c40088189112e 0x11cc430886f0496 0x62623b883f00c6 0x23dc12b82b1087d)) (q (w 0x18c0a980f50c5a 0x2214095895a83c7 0x1df424a849b08a2 0x21bc0b8818903c6) (w 0x11dc41f847310c2 0x35644a80d50942 0x11620c4c2011035 0x8341ce41e3897e))))) (q (q (q (q (w 0xe7621483d08403 0xf4607080e50dcd 0x35642880d503cd 0x124c24c83af05fd) (w 0x35443785f5112e 0x7641fa41e790a2 0x126424e857f05fe 0x17d444b870d0926)) (q (w 0xac214844710de 0x7640f5818683b3 0x354428825d0056 0x7ae1d588e083b3) (w 0xfec23242ff8fd2 0x10fe2d785030757 0x13a41f883fb0abd 0x10a42d181d90896))) (q (q (w 0x230c0c3445190a2 0x5542fa81cb112e 0x13a401780d50b6a 0x168c0ec84290896) (w 0x1144232857f10a2 0x112c43784e7087e 0x214421481d90b46 0x11462fa886e887f)) (q (w 0xfdc16f445981aa 0x225c24986cb087e 0x10a422584e908b2 0x76642885a303b2) (w 0x1f3216fc06310b5 0x10fe15082c504ae 0x1166428844503b1 0x2224250c5350599)))) (q (q (q (w 0x21ba254c5a302fa 0x552250c0d50942 0x65c3f48575137a 0x16d40b881bb031e) (w 0x222444280630b1e 0x116425484a109d6 0x214406a886f0b46 0x1c32254c1e7107e)) (q (w 0x5542fa8897087e 0x16d40b8864f11ee 0x12a221fc86f01aa 0x22242c3843f0396) (w 0x11642d184a109d6 0x19643e641cb90a2 0xf4407381850fd2 0x52c087443f818a))) (q (q (w 0x20fc289843f0f2a 0x31443780d503ce 0x12c1ff443f8396 0x1e4284404b89a6) (w 0x39c3ca814b01e6 0x134c28e80630096 0x118422f843f110a 0x76443781cb018a)) (q (w 0x3540b881e7107e 0x112c2cf82cc8097 0x54c08740798852 0x113400d818c81e7) (w 0xbc03c410f8096 0x54c1ae40798056 0x17d444b849d0efa 0x1e4238883f00c6))))))))) (q (q (q (q (q (q (q (q (w 0x3540258527021e 0xcaa025c86f10a2 0x133c0c540798296 0x72e2d384bc821f) (w 0x21840088451112d 0x72a025c04b01aa 0x8fc2fe40d5885a 0x72e19786910c0e)) (q (w 0x268a087c179021d 0xf3c10741d98b2e 0x1104053805500c6 0x3bc4f480f50222) (w 0x29e3198641120a 0x234a0f3c3a70601 0xad41c1423f88ea 0x280215ac4d3101e))) (q (q (w 0xeec25242cd8a7e 0xd7c004432b8766 0x258422b40ed81da 0x73e06b88a9039e) (w 0x1ef421fc0110f95 0x114603186a08897 0x11aa22bc4970475 0x12644f284bf01da)) (q (w 0x112a22cc0e70852 0x112e3dc87cb047e 0x19ea22fc4150a15 0x9b43104415882a) (w 0x14d445f89650a1e 0x9b61ba87cb0a5e 0x11fa230c9490ab1 0x254c2208621063a)))) (q (q (q (w 0x54c22580630f96 0x112c031895288ff 0x1ec41f984608943 0x85c16f85610ace) (w 0x5c431889890ca2 0x259418084ef01ea 0x9b42508441063a 0x1f2c23f84f70a2e)) (q (w 0x54c225806306ea 0x302136c763086e 0x11cc46943f3800a 0x1ef413687bb08c3) (w 0x6f2136c7cb087e 0x85c0c784dd1206 0x1594085852f099a 0x115a23fc55f0662))) (q (q (w 0xc4a22bc551093e 0xd24351847f0802 0x249429789191246 0xf9c4b28331099a) (w 0xc0422b87bb0f82 0x42404a8375093a 0x27cc3d9806304da 0x79a198c44b0f96)) (q (w 0x12743e5826d0596 0x1f34486826d0f96 0x100435d874283cf 0x1eec4b28313132a) (w 0xfa42a384c306ea 0x259403181970a2e 0xf9e3e087bb06ea 0x7dc18984030445))))) (q (q (q (q (w 0x227c4a581bd09ca 0x1bd437c865511aa 0x1ec40cb83e70df6 0xcc43e185170f6a) (w 0x11cc3dd837512ca 0x1ef403181e70f82 0x17cc3d9844b087e 0x264427e41f78f9a)) (q (w 0x1a8a111c4cf0a2e 0x8243bf43e792ee 0x14f426e82ef0de2 0xeac11d42098a5e) (w 0x176c24b85630b12 0x594117830b0412 0xc4c4ca84010e86 0x2594111834907ce))) (q (q (w 0x127c3d887bb032e 0x27cc3d98095093a 0x79c3e084cf03ee 0x42419887c30a2e) (w 0x10fc3de85ab04da 0xdd43e688e50f96 0x1ada04ac7bf0896 0x65417b41098b32)) (q (w 0x6562b986ad01a6 0x1f343e485eb0129 0xbb412340958f7e 0x224436241e78b66) (w 0x40408e41f7844a 0x88e2d7828a8413 0x1b2c11dc5371111 0x39c2d9846e848f)))) (q (q (q (w 0xd4c1a6893e84db 0xfe01f819a8517 0x23120cdc891074d 0x57c16342f7845e) (w 0x2562da8094858f 0x25604a89c70f91 0xa0a189c00b07e5 0x1b8446a86e90c2e)) (q (w 0xa41ee83428663 0xeae00b832e8053 0xda62d8836910d1 0xf762d284d30141) (w 0x9940ea84331221 0x9962d8819d0796 0x9921f9c2750c15 0x1b6c2d282410a6e))) (q (q (w 0xf74269836906f2 0x1eac108827684cb 0xdba108c5b1033e 0xfdc1eec00f134a) (w 0x2c2d284d30e52 0x3a21fc4330862 0xf6c1a1844b833a 0x2c412d84f109da)) (q (w 0x1c2d284d30b62 0x10cc218842d0b12 0x9c421f8504800f 0x1e26985b1000e) (w 0x9dc1fb80e307b9 0x173400587290a0a 0x90400385930532 0x2e2d285b109a6)))))) (q (q (q (q (q (w 0x13c427683db0895 0xfcc05c825d0cca 0x164c09d85cd0016 0x90426985b1000e) (w 0x2840ea40078b4a 0x1c2d284d3033e 0x75412e86be8017 0x169412080ab0422)) (q (w 0x97a055c4d3000e 0x16940c084ed03e2 0x2c05589d70163 0x90426985b1000e) (w 0x75421a899c800f 0x199429c83bb04be 0x6141bc84ed06de 0x192a005c5a5000a))) (q (q (w 0x134c2d283690a6a 0x1acc01286ea8157 0x1fd2055c0070156 0x1ca205cc5ed0bd6) (w 0x67c3d5855706de 0xde4332825f057a 0x134c0558005030a 0xc5a055c5a50482)) (q (w 0x140c3d581a10016 0x90426985b10a0a 0xda418a400b800e 0x2c4278802d0cca) (w 0x169412084d30302 0x121421a402d800e 0x13413b82990b26 0x134c2d881a10e52)))) (q (q (q (w 0x2c600385a50482 0x9ec0f8c5e91045 0x2c437382718db6 0xb40ea80ab000e) (w 0x164c24280088157 0xcfc12f82950aa2 0x6141bc84f10cca 0x134c2d881d50156)) (q (w 0xb400585a50482 0xc5c1bc836e8157 0x155c1088729009a 0x90426980ab033e) (w 0x282005c00b000e 0x24cc00640a18b4a 0xa642c9842b0d96 0x14041b7804d04ee))) (q (q (w 0x2840ea85a50482 0x16c400584d30796 0x7c436d404d8aa2 0x2860d081850096) (w 0x2ae27882d70629 0x10dc29a827b0141 0x13428481a10156 0x2c26985a5000e)) (q (w 0x2ac34784eb0b62 0x134c02685090342 0x16c400580070b4a 0xc5c0c280aa809b) (w 0x134c28285030342 0x16c400580070b4a 0x9942f5870a8143 0x198402584eb0a6a))))) (q (q (q (q (w 0x1341b48379066e 0x134c00584370142 0x1ac2005c0070b4a 0xefc153850304e2) (w 0x6140c08317076a 0x10a42c980070156 0x16c426982410016 0xdb4434404d8b4a)) (q (w 0x154400440a18b62 0x9c2055c315067e 0x6141da86b10a6a 0x258c05584f109d6) (w 0x140c0cf802d03aa 0x169412085b10a12 0x2c050804d000e 0x258c14740ab89a6))) (q (q (w 0x614278833f0012 0x9042d8802d062e 0x28402680070b4a 0x2c055836b09a6) (w 0x168c36584ea800f 0x2134012885c8017 0x1062ca8040805b 0xae2026c59511a1)) (q (w 0x13dc15a40a183c2 0x2c62f984088157 0x8a20c2c5a5044d 0x16741b041a18b66) (w 0x7c62bf82a683c3 0xd6a108c5950975 0x145c16f42278b0e 0x43e288810e8453)))) (q (q (q (w 0xdea035c06b0e69 0xc340e542418b4a 0x26e47b809a8397 0x25aa01bc50d006d) (w 0x35c14b426581ae 0x14d44d5870c84e3 0x5c0c5428f8b3a 0x177c48b81bb0266)) (q (w 0x5e42678235032e 0x16602c80f08317 0x229a074c0e90ae9 0x18ac33880ef126e) (w 0xa6628d899e852b 0xf5a153c9730fcd 0xe1c12886c70ae2 0x17bc449425182f2))) (q (q (w 0x21b215ac89710da 0xad43f38973141e 0x226c2ff88f88573 0x9fc3e580d7046a) (w 0xae44368897095e 0x21b444b8983056a 0x15741778294857b 0x6cc06b81cf0a72)) (q (w 0x188c269838f08f2 0x12bc21b844d0b52 0x26ec3c982bd10f2 0xae43e5886d112e) (w 0x194c44141b3856a 0x260c15c87cb0366 0x10620d9c86d112e 0x225c15a81b3141a))))))) (q (q (q (q (q (q (w 0x4ce19681328367 0x24fa0e7c20d0729 0x110421d841f0842 0xc8c0a8880a841b) (w 0x17b4430429580c6 0x15e1168056856b 0x163423480210a9d 0x8bc20b89988043)) (q (w 0x6f40c781e6845b 0x1f3215cc217012e 0x16c1c24095812a 0x21842f78852857b) (w 0xb16162809485af 0x1b5a16fc15303ad 0x21ea186c4c1097e 0x6cc427433f8bd6))) (q (q (w 0x9fc04a435b90be 0x23e4099810e86c3 0x1743db410f846a 0x21d409081fc8267) (w 0xabc50d826908a6 0x8d445380d7130e 0x185c31a8685083a 0x22ec35e88a90d8e)) (q (w 0x7f62f587e88243 0x9f449e82fd0242 0x1e24036874e855f 0x22ac31989670386) (w 0x262c47086710cf2 0x1d3a036c025074e 0x3143c48053013e 0x3bc45780f50386)))) (q (q (q (w 0x1dc433c81530c66 0xc0c44882cb04a6 0x218403682a1060e 0xd6c01c8025046a) (w 0xd6a04fc27d055e 0x214442085eb0022 0x21ea04fc09f055f 0x65c2a782690dda)) (q (w 0x2214025823501ae 0xc0e21b87e910c2 0xc1e2f5801110f1 0x206c1c8801f0731) (w 0x220a1b6c477066e 0x1ddc24e836f8bd6 0xdb4376830686f7 0x1a0c23183b70692))) (q (q (w 0x9ac2c185810496 0x71c1bd4307846a 0xe421b6c0d7046a 0xcdc40d854f0056) (w 0xc1c3b0437b88ee 0x21c41388235060f 0x160c1bd81090fba 0x9c6125826b0b02)) (q (w 0xc1e11a80d7060d 0x1f9a1c3c5eb0fcd 0xc1c2f583958022 0x42413585810606) (w 0xc1e1b0827d013e 0x9c4183836d01ed 0x42413585810606 0x3de1b0827d013e))))) (q (q (q (q (w 0x247c10b89350315 0x65c29585110dda 0x21541c68857046a 0x160c181837b01ee) (w 0x27c084826b0b02 0xd8413e824b05fa 0xb941448132813f 0x62c0dd851f03b6)) (q (w 0x51429585df0dda 0x65c11a81790a22 0xe1c17e826301ef 0x1fa4087887a8267) (w 0x1bb434e418b90a2 0x4cc0c541bb846a 0x11d44988939047e 0x2212099c27d0b56))) (q (q (w 0x8fc09988830bd6 0x11d42de85791166 0xd8404f827d0b56 0x4ce13e87d4813f) (w 0xbbc17a853902d5 0x15740d4416b860a 0x26044ba89b483b7 0x27c2f5883e84c7)) (q (w 0x19e40a980a68513 0xa8416588a70eda 0x24e441684d70602 0x922053c011105e) (w 0x15ac2f382670fa6 0x110421d82d90652 0x154c448830b0bc2 0x12cc26542d98a8e)))) (q (q (q (w 0x10043b681530702 0x21c2928565092e 0x1e143a5841505b2 0x241437289670386) (w 0x19e445587330c66 0x3dc47c88350ce2 0x24e441680a71066 0x8d441b880505fa)) (q (w 0x20f4008882f107e 0xd8413e87d50512 0x1a4c33c42d9813e 0x20cc11788f90e96) (w 0xa2441e80a705b2 0x27c13e87d5046a 0xa26437809f86c2 0x219211ec09f0479))) (q (q (w 0x218c2bc80f71166 0xbf42d589310b7a 0xdec329884285b3 0x218c49885810b06) (w 0x92c0cb82690dda 0x23e2182c0d7046a 0xffc20e83490736 0x46c421857910c6)) (q (w 0x4242d488d1071e 0xb64429830510ca 0x28c300411b846a 0x8b403386490e16) (w 0x1d440ae822f082e 0x22c43fe80f100ba 0xfac333877300b2 0x9420e878b10da)))))) (q (q (q (q (q (w 0x214c42180d71376 0x8d408d847508ee 0xbf413e8051047a 0x20c41448361013e) (w 0x259c41f4059813e 0x33c077862b1156 0x24ac13140678282 0x5840b1876d0e96)) (q (w 0x1f5411a80670f0a 0x20ca033c05904fa 0x29c04fc62d0d9e 0x58c418874b0386) (w 0x164033883d046a 0x29c04f80ee8147 0x1e1406782351062 0x20f402c81410146))) (q (q (w 0x214a033c13300ce 0xe4184886100da 0x9f411f8437004a 0x1ddc06b81c680db) (w 0x8d408d814510ae 0xe3204fc27d047e 0x8fc17e809f0022 0x218c1388854813f)) (q (w 0x129c1818477013e 0x127413e823f0212 0xc242bf85db0a5e 0x8fc036830f04d6) (w 0xc241d3406d8b2a 0x58c3a2406d80da 0x25e431a848b0386 0x48445d841d0d8e)))) (q (q (q (w 0x255404fc14105fa 0x29e135827d0147 0x29c42182650fb5 0x29e135827d0282) (w 0xa740b089ef0f11 0xa940bb87710842 0x23844c082d50876 0x23dc46a88ab114e)) (q (w 0x8d442c862d0c56 0x1d3c0b187888267 0x4cc07781c3019e 0x29c3ec884110a6) (w 0x9ac2de847506b6 0x9f402885970282 0x4ce2f58852814f 0x25aa0a2c5ab11c6))) (q (q (w 0x576421860f0282 0xdec1ad81450146 0x29c2c085830b56 0xaba051c27d0496) (w 0x27e02c815d013e 0x164033806d0145 0x27c09988608147 0x164033806d06b6)) (q (w 0x1f6c2f5818a813f 0x62a053c7e70fbe 0xcfc099c2fd01ee 0x1d540b1878e828b) (w 0x18cc07781c3019e 0x51443888f90cf2 0x16f42bc88b30282 0x51611a84750b56))))) (q (q (q (q (w 0x514432813310c5 0x16ac2de85791166 0x43c441413388ea 0x29c099884f10f2) (w 0x11d42de85791166 0x19c036809f0b56 0x27e13e80a300b2 0x11dc2f5811b0fb5)) (q (w 0x24e408484a70606 0x3dc3f340a784fa 0xc0c05388791106 0x42449c827d094e) (w 0xbf403680a3013e 0x1661b0806700b2 0x1162033c3630725 0xff409a406d88e2))) (q (q (w 0x9e404a409f8272 0x29e25b887a8147 0xb32087c05d0e99 0x5e40e4411b8456) (w 0x14d40fb85668267 0x57617d8890828b 0x62e41f85ef1061 0x726262840f00ed)) (q (w 0xb5a116c0ed08dd 0x9cc116823d8022 0x15fc2c485c90392 0x25c16682f30bb6) (w 0x7264de853d05da 0x218c116c34f1085 0x2142132c43904c7 0x17bc3558527069e)))) (q (q (q (w 0x62c178819b04ca 0x62c0e4859f0146 0x158a0cdc2f11122 0xfec2e585d5012e) (w 0xd7c13784650b26 0x11c4044840f07ea 0x7262d9859f0852 0x5e40e483471085)) (q (w 0x121c2f781c990c6 0x62c05183a7094e 0x77434b89de84df 0x5ec4ae809b065e) (w 0xf0c31a889f079a 0x5e426787250e3a 0x22140a585b70b9e 0x724137879510f6))) (q (q (w 0x121c25380a30ba2 0x214a0bdc18b074e 0x5ec11e426f8022 0x406f80f082f7) (w 0x189c34b832f0756 0x77414d86fd0e06 0x170c11c83cd0136 0x133c44f81790762)) (q (w 0x1b62d9806c8003 0x1d4a000c0011089 0x1c9431a81c31382 0x18d432a80010137) (w 0x17442db87250e3a 0x272a000c11f090e 0xaca06fc1610da2 0x83c0ee868701e6)))))))) (q (q (q (q (q (q (w 0x108412986030c52 0x10ec00c85730ade 0x17441e2895d0882 0x275444f87250c2e) (w 0x128c2db871d11aa 0x79c08281a50066 0x98417e8287043a 0x113408f83a7090e)) (q (w 0x1ea00cc06d01ce 0x6940f9800507be 0x15f44ae857502e2 0x25c0ea853d0bb6) (w 0x16dc07386450032 0x6606f83a7090e 0x17541d984130039 0x172c2e480970946))) (q (q (w 0x8f400c81c8803b 0x661d384a7090e 0x7400c8001108d 0x11340e4806d01be) (w 0x9840bd8645047a 0x66c24384a70146 0x1d4a000c18b074e 0x85c15c892700ba)) (q (w 0xe9421c4019875a 0x42c0c782750032 0xbdc089830b0aba 0xd9424483a70946) (w 0x2b408340198a76 0x1224240849d00da 0x149c1d68926803b 0x17bc132403390f6)))) (q (q (q (w 0x4b418582170066 0x63c13a846f098a 0x15e42bd819d0a12 0xd9400e80190bb6) (w 0x8f424485b1074e 0x39c16b4019843a 0x279c0b38489027e 0x240c6401d8946)) (q (w 0x7408c849703e6 0x167c20b83690122 0x46c2ed85670af2 0x272c0ea80ff0a7a) (w 0x92c0088019012e 0x14b41134019874e 0x17240f8819d0236 0x42d880190b0e))) (q (q (w 0x60c5819b0146 0x4bc0238417011d 0x163c10a856504ee 0xf2c2a9819f01fe) (w 0x133c26f40198b62 0x29c2f7886310ca 0x121c2db871d113e 0xf340e5401d8146)) (q (w 0x27a4388825512ba 0x133c0bc85cf006e 0x1df431a86171212 0x1c9438d887b110a) (w 0x49c24385b70bde 0x218c044822c8067 0x14bc2b185550066 0x98420b82f7003a))))) (q (q (q (q (w 0x121c0a081f50146 0x66c0c582250032 0x17bc04d8850803b 0x127424382630b6e) (w 0x26c087403382ce 0x1b413185b706ba 0x28c00e823d0066 0x272c00c84870282)) (q (w 0x66c000822503a2 0x1c92000c18b074e 0x121c35585b70266 0xd9411e40198542) (w 0x642a9819f0216 0x28c000818b1122 0x51c0a683508033 0xcec10f817113fa))) (q (q (w 0x68407480e30636 0x105c13b80c5047a 0x8142b385810b1e 0x167429a81e10782) (w 0x28c125818b0032 0xb2c16482a10336 0x60008891044a 0x45c00cc5971031)) (q (w 0x11dc23a8038803b 0x159a00ec38f003a 0x6a4017834307a6 0x1f9a017c59711be) (w 0x763ed801d03fa 0xce23a84730031 0x4c44008011071a 0xde1c7801d04fa)))) (q (q (q (w 0x1c08b82110031 0x17dc2f98897000f 0x11aa01bc01d006e 0x17ac400403984ea) (w 0x1764fc87f4808f 0x74003886d04fa 0x9443f74007806e 0x21e200ec7f70fe2)) (q (w 0x6c04a403784a2 0x444fc886c80db 0x23e128883080f7 0x21bc2f6886d047e) (w 0x1ec42989391086 0x218c3ed827d0fea 0x17b4436407b800e 0x26e13d80948123))) (q (q (w 0x16203dc7db00f6 0x29e04a828104a2 0x21ec056c251107d 0x29e13f80a681bf) (w 0x38e3f485eb00f5 0x29c06640e9872a 0x3a43ec84730fae 0x1f7407187e7009a)) (q (w 0x2542053c07b000e 0x1664053835b04fa 0xe2066c07b0b2a 0x29c03d85a90062) (w 0xd942fb801c8063 0x9f42dd80310a12 0x9ec04a80070b52 0x15e42cc857b014e)))))) (q (q (q (q (w 0x1ca201cc0cd00f6 0x29c23a83650062 0xc6066857b0af2 0x213c01882511079) (w 0x16642ca803910f2 0x29c13d8095000e 0x1ec2f980de8063 0x9f44688473003a)) (q (w 0x29c13d80950062 0x127c36c4039800e 0xe41c440cd892e 0x2344239801d00f6) (w 0x9ec04a803104fa 0xe32003c007014e 0xe600888610be6 0x1c4c180e380f6))) (q (q (w 0x225c03d80a704fa 0xd6a003c00701c6 0x1c13584750072 0xc4468807b0b52) (w 0x253c03d85eb000f 0x1c053827d00f6 0x15441b5810a800f 0x6cc2fb81208063)) (q (w 0x166c4684039804a 0x8ec35880aa80f7 0x6ca053c31d0e92 0x30c4308025091a) (w 0x218401c886e81c7 0x38e00380e3012a 0x2342074c3430721 0x50408e40f38af2)))) (q (q (q (w 0x10bc0ea813b1016 0xf6c2a986b10a72 0x13b4332831d0052 0xa840b8877d03b2) (w 0x18c45388e11302 0x20fc07184370b52 0x134c2cb8007046a 0x3fe056887b0156)) (q (w 0x4160ec831d0881 0x40c15b802b0239 0x29c3ca877d0722 0x200c0a08153063a) (w 0x17dc07a8441019e 0x414013806307c2 0x92c41f855310de 0x2ac2698597000e))) (w 0x241431980ad10f6 0x13c0ff0cf2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139516820878729288),(1,1805979735667294212),(3,16711999542),(4,119860593524869),(5,8707894651365021622478),(6,119860593524871),(7,119860593524883),(8,2072663),(12,9335174024613211046088),(13,125356473065558),(14,8412670170696606285877),(16,69218862436282955969495177),(18,16979255381),(19,75264155567561923034259509),(20,116561655931021),(22,1139547059529613432),(23,616565474637103355857487691941),(24,127008023109798),(25,9335174024613211087063),(27,9298185902040080261173),(28,436896998315450421),(29,109957672927297),(31,886458763716739102561779728391),(32,139104664338552),(33,8043739796121182576736),(34,972891882211803271),(35,1135012667737251904),(36,139103590383803),(37,11073994836),(38,139104932913368),(39,9076870067985174675630),(40,1491011),(43,12483698833),(44,16711688264),(46,12885925984),(48,8120959041),(50,539806844418294389203784573063),(51,7969930302377963323527),(53,119998505593084561550655492),(54,125350835830836),(58,4219219100147671792618166002262152),(59,1062972121566273712),(60,153938137899039),(61,136904701575349),(62,9187451443338951557268),(64,2287643984012358369288),(65,1612345298226110519),(66,972891332456005768),(67,1040449725315408017),(68,139102516789344),(71,900775457254449205),(72,138546988712001),(73,1788082988123422751),(74,1474612),(75,12953534641),(76,1711436585125961788),(77,16711606324),(78,549707643026093256057979797638),(79,7637807818416556556438),(80,1207024624592855044),(81,12953509940),(83,616567892562493526011619745861),(84,15237379927543069720595),(85,1121527164602982526),(87,41875671944170399535920279178701938843),(88,6510272577),(89,7932901679850289528979),(92,12885942397),(97,136901345394752),(99,153933775626259),(101,270245117116547080),(102,1139527267782991956),(104,12886376503),(106,972894630655205523),(108,153936527368209),(109,38387305919405100232007733),(110,463926290647785494),(111,1026930674659663925),(113,1121523315170590805),(116,616563358906175511021344948356),(117,4685720713594600153096),(118,981902929958609095),(121,136904701665496),(123,4685936921013477892149),(125,10404391531424638009371),(132,136904701550793),(133,130857387475110),(139,1139547610426417365),(147,876598),(148,238051045842994),(149,56630687899703),(152,105561505669184),(155,2150158270771006118234128973406212),(162,139103590547649),(167,544992731462770696),(170,16644571233),(174,626460531142316860569103245448),(180,51509734987502575441508606129532452868),(181,1035953821330170015),(182,1139547607808778304),(183,139104798679220),(190,1035937873914699881),(194,8707894651364685815941),(196,69218973125754596407541892),(201,12885893216),(202,45633423802375),(204,114912857423888),(209,4612235516959112183837),(211,30831298194880434066735108),(213,136347965653057),(214,544992733207724063),(216,13134568226422474448964),(217,138546787311701),(219,1261048029784490001),(220,8377444811133982674741528111710246),(221,463926291117563957),(223,10920940921527537672239),(225,18791276561),(226,1513259508011958288),(227,3726679181193598181398),(230,12886392885),(231,65894427067769522454855813),(233,106111328239668),(234,12483674284),(235,66527433400352),(236,1121523316177797284),(237,9003087594190452195505),(239,1535786853541388341),(241,9076784491345179041942),(242,85768349949985),(244,1139537714687410376),(245,544992733207896100),(246,391853303447068708),(251,139103590424753),(255,124825391359385098349092908),(256,8043753304170949574789),(257,125732343802867218601263118),(259,549703412597462412191520178318),(260,56826413324834500674486412),(261,153936527097878),(262,12544263398417475641350),(263,30225949719762040749342724),(268,454911396019626037),(269,14093884489946221928510),(271,139103590449316),(273,127008962699471),(276,1333122119449894948),(280,1116962534630105175),(286,16980295801),(287,139104932782281),(288,584376917884760118676226982052),(289,454899300049330184),(291,73752998423698609201070285),(292,119688342092277903713206338),(294,108307599851528),(295,18135842874291025558609932),(296,55531042054197),(309,136905708183753),(310,8191322758108935544991),(311,16980295776),(321,1531393203801391157),(325,262474421489152474352848510994),(326,959376134184804486),(327,1139536612960993444),(328,1270082716897075218),(329,229260858662965),(330,454910296508080157),(331,1121521664493649974),(332,10920927395334150553608),(333,1639378441399271468),(335,1071983720276877513),(339,1135044003617046582),(346,117656133484609),(347,106115557081245),(349,103915996954781),(350,12101532530700077006853),(351,139100905914525),(352,9003042556543501901988),(354,139101174472756),(355,67103315912816914783772817),(359,959335996372557852),(362,1387177408264028205),(363,14362288214),(365,2398324448454615752712),(367,544992736026632221),(369,3136315827835799748613),(370,1396185707164639279),(373,454910296507809800),(375,106115691282591),(379,869299194304897169),(383,6715182362910758707236),(384,9335174023512558469308),(390,8412719718539650654308),(392,62644859323837023775130256417501741064),(393,98966516703367),(394,108311694327940),(395,109411205955716),(396,116008275722372),(397,124804368744580),(400,544992734415675421),(403,66525352689672),(405,16913129628),(408,194069507047477),(409,1062963875161890992),(410,32644834507279761295163428),(417,954875284611965060),(418,968391031363379333),(419,544992735221162020),(421,229254953082933),(426,9335034403677772824780),(427,1873633794092630113),(428,12027664488512367419398),(432,16711688244),(435,66195625320336024197562508),(439,1135033558458220641),(440,1035941177416278150),(441,1035945575865442438),(444,1031448572972146821),(447,124809201172684),(448,102769025321361848742297632),(449,1121527164602982598),(453,136904701567189),(454,1121513960731312182),(455,136904701681880),(459,22817710099),(462,1121514519011033236),(464,16912425057),(465,7932969247040450379935),(467,1139536613296578748),(471,1031442526463713481),(474,112709740839044),(476,113809252466820),(478,954875284611965077),(479,120406322233476),(481,544994935452770340),(488,968361341193584766),(496,18791079958),(497,1121527164602835041),(499,22079512644),(500,1612349146651205687),(501,4612068869479248314397),(502,138546921611329),(506,9076770979996205965462),(508,9002984003701568995476),(511,9076838540037124964486),(518,32039670540121858879045636),(529,105561572778071),(531,136901479612480),(542,139102515888156),(545,9334957830937623953504),(548,136904701575381),(551,2576128492272046993798198600974340),(552,436895897998622749),(554,900789201619574839),(557,10920927395334150471688),(559,7563953288127307718796),(560,139104932782293),(563,999917878962077846),(564,1031440326299385988),(566,7969952822025367494789),(573,4575283464424686755886),(583,454892702778261512),(584,454903698096013344),(603,1878060425221546037),(604,762603103169254499858438660102),(616,9335115477815639122096),(618,139103590695108),(620,139103590695076),(621,13208337187768711561223),(631,129757741613220),(634,51510160965148391581760664216128339974),(636,153937466957879),(658,981897982156275784),(664,1639370194458026028),(665,1139547058992291960),(672,117654254436417),(679,1031448573777617060),(694,963857187447693335),(699,135805055565988),(706,7674638256168252850309),(747,1121512868400496694),(766,1751936540138848260),(769,1787965337157812228),(770,1099008066954502308),(772,1823994134176776196),(774,1121526065091354820),(778,4685765758937125347336),(779,3547445),(780,1333121019938250790),(784,186923755413577),(785,1121527164602982497),(788,212945636025492529259076435972),(793,3514649),(794,3547417),(797,3318043),(798,3416349),(800,3514653),(802,869299194304913553),(808,3481897),(810,3547433),(813,1783483730447679532),(815,1819512527466643500),(816,1040457422299799716),(817,1945622115810689074),(818,73752924623208216073109653),(823,1477237857751474246),(825,19931594760),(826,3449141),(834,3547447),(837,1026900988382969956),(838,1139547059462455416),(842,14905446626656480772125),(846,1396172513494884405),(847,262463237744594295481530769412),(848,436895897662758920),(850,3481929),(853,15301812324),(855,14610298737421724516418),(857,954843394345042004),(864,3449173),(868,1040450825162973383),(869,1031444175731146949),(871,229254952820786),(873,864771401797632064),(875,1026940575633997924),(877,1134987379439861884),(878,11437229051169701281801),(882,3514721),(883,80273342496894),(885,963850593599782998),(887,3481957),(891,3481959),(895,819735405523927094),(899,1035908187637710950),(901,80273342496864),(902,139105000005820),(903,725166955476254736),(904,169328347815965),(905,1387177408666705956),(907,16644489269),(908,1117012568181407864),(917,3416445),(924,7121289985950399856799),(932,1026930674659663941),(977,138546787590241),(978,138555109081185),(979,8389599328),(983,102762605831897403118108676),(987,32038895664264827462058000),(1001,1787965339640979460),(1014,16644022392),(1029,46733807845384),(1037,8449581680390569533588),(1038,119860593524832),(1041,1116972980930379896),(1045,968373436358566035),(1052,18790662151),(1087,10920963441173062778888),(1092,1099008066954502340),(1096,139101174472878),(1103,3416421),(1107,169328817659957),(1108,3383639),(1109,3383607),(1110,2547993),(1113,9187519004480523280566),(1120,1067469668241670228),(1125,2531613),(1128,136905574113496),(1130,3416405),(1131,1139544861513105604),(1132,25692699239116720486719500),(1133,8191327264457543114887),(1134,12986944727088527310875),(1135,1121526064957112516),(1136,169328482099236),(1139,139104060145843),(1147,3416373),(1148,169331569106994),(1154,3514709),(1156,3383655),(1157,9334921792243591536797),(1159,12581147876616525348872),(1166,9150553435095270719608),(1167,1396149973036736550),(1169,15385071003414905397316),(1176,136905708314840),(1180,16711868629),(1192,12885925985),(1194,116556621946964),(1196,27917549576),(1198,207263646523428),(1201,74357940935341591244529842),(1203,1396185707164639263),(1204,105563586043937),(1206,572010482681421855),(1216,1387177408264028189),(1217,1135012667737473121),(1219,1396163717401862197),(1221,1026938368556441637),(1222,100067236438167),(1223,1711471770639220844),(1225,25233924197),(1238,9298185943824139460677),(1239,1108016365720846471),(1242,153933574184968),(1243,869299739899117598),(1247,13208337187768711561271),(1249,9150589481488032718968),(1252,9076798001593970114583),(1253,869299194305134752),(1254,25233924199),(1255,869283249304879120),(1257,9150553421901131186296),(1265,139102516133916),(1267,122609775247516),(1268,18790744069),(1276,8389394497),(1277,15385071003414905397284),(1279,169337474703413),(1281,900825487114215496),(1283,100063947268150),(1287,138546787393601),(1292,169335864074290),(1297,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728679 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x225c06f84370031 0x18343a44027804e 0xc041f640ad863a 0x2ac21b85530576) (w 0x254071844d0036 0x254061886f004e 0x258c0ea40c3804e 0x7bc12c8553014e)) (q (w 0x1a8418e80ad03b2 0x16a426980ab00c6 0x9c04a859b01c6 0x21bc061877d107e) (w 0x9c04a886f0036 0x22ca00dc0e3089a 0x11d4003826101e6 0x214200dc0e30036))) (q (q (w 0x2342013c01b0212 0x111422440a788e6 0x2182055c01b10a2 0x9fc49c80950432) (w 0x9c41f8851000e 0x12c05581d910f6 0x2c443740278036 0x6c428893910c2)) (q (w 0x17b400dc0271006 0x2ae2f9801a804f 0x1fd2056c5eb0035 0x1ec04a40c38bda) (w 0x37e16081d880f7 0xc62071c0d70ad9 0x134c06f40f38012 0x3fe4e4808081bf)))) (q (q (q (w 0x42c281818f0b1a 0x1c16e801a8207 0x44013886c820b 0x9e01387f4820f) (w 0x13043a881570205 0x63c30a878b010e 0x207436485510062 0xa543b9849f092e)) (q (w 0x20c400c806310c6 0x41400d885308ea 0x9c436801102da 0x1ec04a80070b52) (w 0x41c42940279086 0x1ec01387f508e6 0x11a013c09504fe 0x6c013809502da))) (q (q (w 0x34079407b86c2 0x6c2f9807a810f 0x17cc3f74027804e 0x11d4418801b00b2) (w 0x17cc02c87f280f7 0x4400d807b04de 0x3ce0a9848e80f7 0x8d4031849d0ee2)) (q (w 0x9c0088855000e 0x214c03d837508f2 0xdd400c41038022 0x40c08b810300f6) (w 0x193a019c0330033 0x8d4031845b0d9e 0x211403d8027000e 0x40e00c84730066))))) (q (q (q (q (w 0x18c06680f30edd 0x2114081818f0062 0x1c01382351086 0xcc00c847300f6) (w 0x3ce1918450819b 0x65445382a309e9 0x22ac12a843b0842 0x18b431588f711aa)) (q (w 0x3cc439806301ea 0x8d4130805102a6 0x242c4c6846e81e7 0xc42a883e3061a) (w 0x127c24b86d70d92 0x9842d487750f1a 0xcc00c8473000e 0x1c079896d04a2))) (q (q (w 0x9c066803300f6 0x6412888628033 0x334019807b004e 0x92c00382610502) (w 0x18cc0784019804e 0x6400d40318d06 0xce45683e08033 0x23c431407b84d2)) (q (w 0x33c0198966811f 0x6600c804c8067 0x1a026c0b90035 0x164013824b01a2) (w 0x1643f740cd86ea 0x17dc050805f01a3 0x18e430d82910ba6 0x34c00980030bfa)))) (q (q (q (w 0x44408680cf0192 0x190439880f501de 0xac433c86170c66 0x8d413080511302) (w 0x54c01380cd000e 0x132c124801a8143 0x16c1be831f0fa6 0x1b9407a80ef0882)) (q (w 0x9840288633120a 0x222c066883d000e 0x18c41e405b8032 0x26b2079c019019a) (w 0x3cc350831d03b2 0x16c33c88e102e2 0x1c0a980a1109e 0x16e01380cd0032))) (q (q (w 0x68c297860d011d 0xfac220856b063a 0x19e448280cd1086 0x6402d886d1302) (w 0x16e0038027046a 0x11cc42940f38892 0x217a079c05b01e6 0x29c07980190142)) (q (w 0x200202dc05b0b32 0xdc41e40a18156 0x9c00c884f019a 0xbc30240378716) (w 0x58418582ef0a72 0xadc4b681db0f26 0x92c00385530036 0x641c580cd004e)))))) (q (q (q (q (q (w 0xdc31184d30b2e 0x2b400c877b0142 0x273c387875e806f 0x3bc07a80cf00be) (w 0x13b2050c2fd0282 0x334013824b005e 0xbda017c4d30b2e 0x154c29c82b705de)) (q (w 0xadc39c40a7805e 0xda055c5530a72 0x334047403780b6 0x29c027408f804e) (w 0x16a409c809d05ea 0x13e269800704c2 0x27617181a70cc5 0xbe017855d0155))) (q (q (w 0x26bc1b5845d009d 0x106c057802f0706 0x1e2c00d85c1013a 0x31406780c901a6) (w 0x185c31983e10142 0x1442d484f70cf2 0x1c11a824b04c2 0x135c21b801910da)) (q (w 0x1dcc1c784d30b2e 0xbe047802700b2 0x6a027c16106cd 0x2074027878b0066) (w 0x3a400283ff06d6 0x19940ec80df0052 0x238445381710542 0x9842d48773005e)))) (q (q (q (w 0x10dc066824b000e 0x134c2cb802700b2 0xe2c4214029811e 0x13443640298052) (w 0x16c01b80290032 0x64056885e8053 0x3ea014c02910a6 0x1ac21280a9024a)) (q (w 0x18ec0f6817702d2 0x261c454865b0cbe 0x35c45582690322 0x36c00d402f846a) (w 0x9c436883d1116 0x1c01480cd0032 0x1a01bc5eb0033 0xba026c02909f2))) (q (q (w 0xb8411a898105aa 0x18ac47b88ab130e 0x1c013804d0c5a 0x6400d803710ce) (w 0x16450140078052 0x6c00c80cd000e 0x6602b8584800f 0x25200dc2c30129)) (q (w 0x1b2c4444027817a 0x252014c5a30a6a 0x168c123402f848a 0x1360bf8094806f) (w 0x302027c25f0129 0x2ec04a40578496 0x1ae05a809480b7 0x252047c0bf0129))))) (q (q (q (q (w 0x168404a409d84ba 0x29e2d280948143 0xa12054c1810129 0x92c0c340ab8496) (w 0x2be12d8094815b 0x25205ac2d10129 0x11b404a40bb9056 0x2fe1258468817b)) (q (w 0x252060c3450129 0x92c0b740cd851a 0x37e1bc809481b7 0x252074c2410129) (w 0x35404a40f3830a 0x3561258312812b 0x622010c24b0041 0x1c42340fb8496))) (q (q (w 0x34c41c4103909a 0x41e02f89b4820b 0xd8417e89ff0719 0x36c22285bc8213) (w 0x1041b083750602 0xb9434f40418b6a 0x13ea06dc23504d2 0x10402c410b8ade)) (q (w 0xe3411a88f910aa 0x106084836105fa 0x237a087c22900b1 0x10438685350b0e) (w 0x8d447c88550212 0x10617e838d06c2 0x102084c10b0875 0x43a085c67f11ee)))) (q (q (q (w 0x104087c6770ca2 0x1c42b82fd071a 0x218417084f48083 0x32406980410227) (w 0x2164085891f04d2 0x65c1b08235101a 0x1c42b82fd071a 0x1c08788568083)) (q (w 0x34c08982fd071a 0x22ac48f82690192 0x8d440688590ce2 0xbf41c6819706c2) (w 0x2182085c00710ae 0x21640fc865b05c2 0x10442f810b05aa 0xbf41c68361046a))) (q (q (w 0x15a44c7830a821f 0x14bc29c84fb05de 0x10042b285670a8e 0x215c02c8517032e) (w 0x26043b88161000e 0x8d4020885f0216 0x1cac17e838d06c2 0x45e34086f70cfe)) (q (w 0x196c15085c50ba5 0x13ec17781fb0616 0x13c427784cd0a72 0x45c1c2831d0a62) (w 0x1a0439586a50dee 0x1c04087869d0cfe 0x21640b881770fa6 0x145c16a8197101a))))))) (q (q (q (q (q (q (w 0x164031800710ae 0x26043b880e302c2 0x8d4020885f0216 0x135c17e838d06c2) (w 0x42c12a82170b2e 0xbf41c68361046a 0x8d4085825481c7 0x44c1b082fd071a)) (q (w 0x6f432688ab123e 0x65c406885901c6 0x1c42b851706c2 0x34c064805900c6) (w 0x1932064c2fd071a 0x262c30c871303fe 0x8d416a819710aa 0x65c11a807a81c7))) (q (q (w 0x217c08580e30192 0x215c17e838d0082 0x10602c8361000e 0x36a018c03104d1) (w 0x5dc0b9891f05c2 0x120c1ea871880f7 0x36e1ac89be8193 0x52c13488ad0415)) (q (w 0xd8442180cf046a 0x1c4238059032e 0x162c1de804e81c7 0x1c341d3828f07b2) (w 0x21b2053c0a7058a 0x42e3fa88310886 0x2252087c0250365 0x235414141138462)))) (q (q (q (w 0x5cc43f411791ee 0x1cc404c843a8233 0x26633c8617120a 0x1f401581ef0159) (w 0x16042c1857711be 0x1f602087f28057 0x1fcc16b804110b9 0xdfc29a800a8083)) (q (w 0x1e9c436400b894a 0x1a208ec3a10237 0x2c215881b003e 0xe4c1ea8417081e) (w 0x12a08fc3370732 0xcac1b986610bde 0x47c21b844d0022 0x1264249800a8243))) (q (q (w 0x17d43d18125875e 0x46a090c12105ae 0x206a096c12104de 0x8619b801f0042) (w 0x48409681250235 0x4863f688928237 0x17ac025412d9272 0x46c092812c825f)) (q (w 0x224c097886a824b 0x2174008811b086e 0xdca08dc1250236 0x46c330821f0656) (w 0x46e092811f066e 0x46c19b802b04d5 0x1406a80fa8057 0xcdc05f402b8056))))) (q (q (q (q (w 0x342078066817f 0xe4c20b806880cf 0x206c05b83170732 0x126c24a8067017e) (w 0x802034c3370056 0xac24a80690042 0x37c1dc4021866e 0x12542c6808700ce)) (q (w 0x254013849b1036 0x2a013c3370042 0x8404a83b50772 0x112005c027066e) (w 0x2f2013c0670826 0x2a015c0df0b1a 0x840158337004e 0x124c08e81208017))) (q (q (w 0x168c2c085bd0016 0x9c04e854e804f 0x84005842b1036 0x11c411e811c8017) (w 0x44c43540218016 0x84238847710ba 0x44c42e400b8016 0x9e008885c8043)) (q (w 0xc9a015c04d009d 0x1ec470404580c6 0x2342088584809b 0x19e1f88076809f) (w 0x218200fc01f07f1 0x214a012c851004a 0x19cc11440698a82 0x2bc180408780c6)))) (q (q (q (w 0xecc1dd84a2813b 0x1a6034807c815f 0x25a03ec1170e39 0x2de2b385db0b96) (w 0x36a05ec57111f1 0x207205fc4cf0106 0x3b206ac4c1097e 0x7ca06dc4990926)) (q (w 0x5243c540df8456 0x56c0f240fb82b6 0x46e0ad87508227 0x1baa08fc5ed0dcd) (w 0x17bc38541258022 0x1b6a097c6e7025b 0xe740924133893a 0xefc0978719062a))) (q (q (w 0x49636d83b50772 0x4cc092805706c1 0xefc1dc812f0e32 0x17e44114057876a) (w 0x4ce00886da824b 0x1b4c38589390249 0x15e09986eb00ae 0x8fc092c12d1045)) (q (w 0xefc02b83550a4a 0x1b9c36d83b9076a 0x1354128868a825b 0x1acc18a831b025a) (w 0x1c2a096c6db00ae 0x1acc087813380da 0x1a202bc12d00ae 0x17bc11841398022)))))) (q (q (q (q (q (w 0x3261f880c88277 0xda08dc1570235 0x146c0df40378766 0xc6c46b8056827f) (w 0x1b6c09680a1062a 0x4b62fb86d280af 0x51e2d584751261 0x7bc05683610259)) (q (w 0x165c46f84f1103a 0xc5418d812f1046 0xee41df83b500ae 0x16408f86d2815b) (w 0x208a096c057023f 0x23dc38e812d0b6e 0x1641a38822825b 0x4b412b82ab0da6))) (q (q (w 0x15c288817904a2 0x4b4056868a825b 0x1c0978822825b 0x1aca096c12d0e0e) (w 0x1b9c092812d1272 0x4ac13e86fe824b 0x208c00380590e0e 0x49437586d3025e)) (q (w 0x49638580570bee 0x1c1c02b812b023d 0x49404d4057800e 0x15e41180570dfe) (w 0x49402b80ad0265 0xe5c3044057825e 0x1ebc1be820e815b 0x18e407e83a911ba)))) (q (q (q (w 0xe05280350006 0x704265840500dd 0xf3c20680030492 0x19e448284410876) (w 0x17f430188a70c36 0x18b407a80350c52 0xe0528331022e 0x18a408888cb114d)) (q (w 0x18b407a80350006 0x2362001c0a5022e 0x5c009824f0ae6 0x19d41414013802a) (w 0xc086863f0d82 0x45c31680f50026 0x1fcc11f87ee8007 0xcd2009c0591002))) (q (q (w 0x77c21d85730ade 0xcf4277401582f2 0xb740dd40178a6e 0x254385403581ee) (w 0x103c40e406f8182 0x2961a083f8812b 0x236c23380e10e15 0x2cc244804281ef)) (q (w 0x1bc1af80cd005e 0x30446d80f70e16 0x20740768084805f 0x7e011801e8087) (w 0x472011c0b910d9 0x1fd428c8863028a 0x22442ed406f80c2 0x167414f855b0aa6))))) (q (q (q (q (w 0x218c08e826f0b92 0x1fd428a851910ca 0x103c209881d00c2 0x1474418406180de) (w 0x50c0d6406180c2 0x210a037c49d0ee6 0x99c2b9806f0876 0x1c9438e868511aa)) (q (w 0x1be17380cf0b6e 0x21616280a1016d 0x11bc06286dd01e1 0x14bc29d89fb01aa) (w 0x235421d841b0ae6 0x172420980948167 0x2cc2ed80b7012b 0x42c05085af06ca))) (q (q (w 0xb142e882fd06ea 0x176c04a80848167 0x6e2042c2c50142 0xfa405f840d0a96) (w 0x4140ba81970106 0xf0c0d88329065a 0x219c0598865099e 0xdd4085826f0022)) (q (w 0x1a1416285d105fa 0x1c7444f87250c6a 0x1c6c48480850a5e 0x20e037878b0b6e) (w 0x20c4218471005d 0x9bc042853b01aa 0x53a017c06f0f16 0xbbc322875100be)))) (q (q (q (w 0x12743b982c50a7a 0x1004199846e80bf 0x18c0db8311018a 0x19144e587510282) (w 0x18d424e87730852 0x25c044857f0e4a 0x28416285db0b96 0x2161f783328107)) (q (w 0x384223802b0e15 0x214237846501ca 0x22404b808305de 0x176c2bf858b0b96) (w 0xb1405085b700be 0x1bc3c5826f0852 0x352015c02f1062 0x1e2c137802b0932))) (q (q (w 0xf5405b402b80de 0x17e16280a10a76 0x119440e80970109 0x15fc2c485c90b96) (w 0xc8c49140838bb6 0x20c297853510c6 0x16dc38e805f01aa 0x20c4015884308fa)) (q (w 0xb14037878b005e 0xae13785b50142 0xc7414788f910c5 0x238415081710882) (w 0x235430b8235114e 0xac2db87250e3a 0x1c2c0b1804e805f 0x41c07280e10ea2)))))))) (q (q (q (q (q (q (q (w 0x11c4042883108de 0x172c06a8083012e 0x176c24c80890afe 0x12743b9859f0852) (w 0x11c42498042809f 0x41c4da883100a6 0x14ec17786450ea2 0x229c150804f0a7a)) (q (w 0xbc421849d0ee6 0x18d430b89670f16 0xac2db87250d0a 0xae137806110de) (w 0x12e4078803d0379 0x18c38882370f6e 0xa84448825303ea 0x185c08387510c8a))) (q (q (w 0x16dc39286350caa 0xbcc24e80010ee6 0xbe17e88671022 0x1e2a01ec07708dd) (w 0x1f6c21e802f0642 0x218a017c7db0002 0x5c418e8323051e 0x1c7446a895d0882)) (q (w 0x210c3ed85b70002 0x10e030802b005e 0x10c150807d0b6d 0xac030802f1086) (w 0xae01587db0146 0x472017c2350251 0xb7a015c1930056 0xe9c0f440438a3a)))) (q (q (q (w 0xa3a027c53509a2 0x1104150887b063a 0x1c7446a81170c42 0x20fc0f585b702e2) (w 0xbc392405f82fa 0x7dc027402f9326 0x1860a989e2809f 0x2c3f4802f0d55)) (q (w 0x184022883f0002 0x17e4401811d10a2 0x3a2017c02b0bde 0x1c3429a85870b16) (w 0x200c01782c500da 0x12c08e80110bf2 0xbe01585ef10a2 0x176a01ec0850079))) (q (q (w 0x74a022c0a1058a 0x29c41f81710452 0x10dc162806d074e 0x22144e687250caa) (w 0xbdc02f89b680c3 0x75c3be814b0596 0x17e4401883f0086 0x18d40e1875d0a2a)) (q (w 0x17bc44289cd0e4a 0xdd400087168087 0x200c2da80610086 0x10e2f780110bf2) (w 0x9440bc800105fd 0x200c355806d0a32 0x17bc08e80110bf2 0x10a000c02f0056))))) (q (q (q (q (w 0x17e44018001009e 0x10dc08e802b0bde 0x3c02b4001805e 0x1f9a004c009001a) (w 0x22006c8830256 0x168c052400f8926 0xbe16582f68057 0x130408a845f0011)) (q (w 0xbe404582c7026a 0x57c07382bf05a6 0x40404f4043892e 0x125c24f89cb0012) (w 0x1c6202fc1610596 0x2aa01bc223006e 0xc9415e406185fa 0x108420f828a80df))) (q (q (w 0x270c06d846680ef 0x25b40e38791018a 0x2c43b8471046a 0x18b4077407d8932) (w 0xe0a981170006 0x20e32282f30e2d 0x17a044c1e30011 0x22e38b82f301ce)) (q (w 0x1f940cb807b010d 0x270c042888104da 0x124c24c868d006e 0x2084443853503ee) (w 0x18c07a862b1156 0x1f9201bc8950852 0x8cc11a818f0746 0xdc43b84910c32)))) (q (q (q (w 0x18c07a86310ca2 0x5dc07c8136806f 0x18f4065810d0222 0x3d431688f70e22) (w 0x60c03980de80f7 0xf42aa891d03aa 0x14d42b180490d1a 0xf611785b30852)) (q (w 0x12dc09f847b0531 0xa8c01e88770a36 0x102c3ac807b0542 0x1f9420084070806) (w 0x1e4425a896d0996 0x20844438895006e 0x1ba431886510c5a 0x54c03180f50c6a))) (q (q (w 0x286414740378ba2 0x21dc18e82a10ae6 0x94422881170876 0x235447b8037109a) (w 0x54c03180f50c5a 0x73a01bc83b0f4a 0xfd448e8339003e 0x16cc249868d01da)) (q (w 0x126444a807d0fca 0x21ac214859f08e2 0x105c1ab401f8ef2 0x7dc1508567022e) (w 0x57201ec3a70a6a 0x86a039c08302c6 0xe0421d812307ca 0x19e43208905021a)))))) (q (q (q (q (q (w 0x2f4271407b84ae 0xf241e386170dde 0xe0435786c70d86 0x1f61a5862d02f2) (w 0x540da81af0405 0xe7c1f2807f0536 0xab434a82e900fa 0x12d426581c500f6)) (q (w 0x1c0439e86090bf6 0x1e4404980c70d72 0x14c02a841700e6 0x3bc0e180f50eb2) (w 0x18b4370873713d2 0xf443b81790696 0x221c2e8801f109a 0xdc1ba81531042))) (q (q (w 0x1e9443587790ffe 0x127400ac06110d6 0x19c232401f8242 0x14cc2bf8589010a) (w 0xb2c29a81f70e1a 0x94443b87a5006f 0x1ffc00f884d08fa 0x7e41d886b002a)) (q (w 0x7c02ac2fd02a9 0x12743d2401f90d6 0x59403a802e80c3 0x14c3f28417045e) (w 0x70c07a80790eb2 0x21dc0a5834b0c5a 0x1ffc045803d0f22 0x5400f8061109a)))) (q (q (q (w 0x15443587a510d6 0xf9c037401590d6 0xd34206401f864a 0xc7c2b7803f09fa) (w 0x2414220843b064a 0x229c33f86f50cf2 0x113a017c235022e 0x19bc265842106a6)) (q (w 0x235435286e90876 0xc7c31686310c6a 0x7c031880b01ea 0x8342b784da803f) (w 0x100c46a89090876 0x7c1bb862d0c56 0x7e031880b01ea 0x19ba01ec90f0881))) (q (q (w 0x2354352843b00ee 0x18c01e862d0c62 0x1a140cb804c807b 0x34c106403f8c2e) (w 0x1b1c37d8108809b 0x2562029c03f032e 0xaa40a88061822e 0x21cc029884480cf)) (q (w 0x1e1a037c26100a2 0x944423407381c6 0x13203ac00710e2 0x1bc01886c70a92) (w 0x21ec4228063007e 0x984028823510e6 0xd4428404d832e 0xa9a01ac04d04a2))))) (q (q (q (q (w 0x9442eb404d8bd6 0x1dda037c059052e 0xc0415082cb0006 0xdbc003884710fa) (w 0x16400388850066 0x4f2001c26100a2 0xc2410983d513ce 0x17c2b385611122)) (q (w 0x213c0b581f70602 0x24e400380731182 0x1b1c106403389ae 0x144029803f0a92) (w 0xc4069851704c2 0xfe0cb823500c6 0x13ec18082930de9 0x14e29085231116))) (q (q (w 0x225c18082a1005d 0x145c0198053007e 0x1640318031018a 0x24e40018197046a) (w 0x2b4336402f889a 0x4640fc822102ee 0x70c11481bd120a 0x193c33c80990d3a)) (q (w 0x45c453867f0c5a 0x34c28b826100a2 0x65c11a80630062 0x102c01e81c28067) (w 0xcc15086450eba 0x17ac447879502d6 0xc4067802f12aa 0x145c0318235000e)))) (q (q (q (w 0x24e4001819700b2 0xb2c1804003889a 0x1d428b8034805f 0xe49c80590006) (w 0x54c3b2802f0099 0x1fa43eb8517003e 0x1c13e80510fbe 0xc093806f00b2)) (q (w 0x210a001c0151272 0x1f6a017c86304a2 0x21bc4338843007e 0x164003827d10ca) (w 0xe00a80031272 0xc02018c9390029 0x1e0c3a380470086 0x1f3c0a5815912d2))) (q (q (w 0x743f8803f003e 0x145c3fd87eb0062 0xc3fc88030fde 0xc3fa8015000e) (w 0x762fb8a0e8007 0xa842f9806110a1 0x24e4031815b0602 0x157a00ec03b003a)) (q (w 0x18b42aa80d90332 0x127c24b81170012 0xc0429a82a1057e 0x20c403180670ee6) (w 0x7443780231086 0xa00ec2fd1272 0x90c167401f8be6 0x7c41f887b00c6))))))) (q (q (q (q (q (q (w 0xc60018015003a 0x20fc428825110f5 0xc00e8031003e 0x90c21e401f802a) (w 0x20c4031809110c6 0x7c0018015003a 0xba018c01f10de 0x7c0188831003a)) (q (w 0x4c2001c003002a 0x54226801300b2 0x1643fa800306ea 0x4e00a800306ea) (w 0x762fb823f141d 0x4c00e805d10d9 0xc1ba8059047e 0x21ac0108003802a))) (q (q (w 0x5622a88848027 0x7600180690025 0x7e00980030271 0x4e400640218122) (w 0x7400980070006 0x2c3fb40038bd6 0x35c01c80dd0fe2 0x1643f787f90f9e)) (q (w 0x7400980070006 0xbe09587da8007 0x4c003800310c9 0xe001801d005e) (w 0xc017c0590399 0xbf40e640038026 0x1c44240038006 0x1fa2018c0030026)))) (q (q (q (w 0xc00e80310256 0x4a001c013005e 0x11c017c00304fa 0xbc3fa401f803e) (w 0x17cc010401f803e 0x109c001401f803e 0x740588013003e 0xc00f886e8007)) (q (w 0x4443640038002 0x4e11180288023 0x4a007c499001d 0x24e444940138926) (w 0x23c015401d8002 0x40aa886a803f 0x1e42010c01d08c2 0x324075846f13a6))) (q (q (w 0x15543f28563032e 0x3a405481d50146 0x161c042815301e6 0x220400787790afe) (w 0x1274024804511ce 0x14d400981f7112a 0x20ec03182c50852 0x4001800b10d6)) (q (w 0x841b08021003a 0x224c01380138006 0x26c006401d8002 0x1a4003800b107a) (w 0x360018013003a 0x3400e80130271 0x7a009c5ed001b 0x17ac435401d8006))))) (q (q (q (q (w 0x444a8001001a 0x8600180a2803f 0x1e541e883f50111 0x18c0cb801705b6) (w 0x1fa4442804b02b6 0x1c21b886f107e 0x7400585ab0852 0x5e009801f08e6)) (q (w 0x5e00b82b50019 0x5c0208939003d 0xc1b087f4802f 0x1c0058014803b) (w 0x4e00b8013003e 0x360098a070019 0x34409583610ff1 0xc00f80070016))) (q (q (w 0x1f3a005c00d002e 0x7c006800b06c2 0x26c00f400b8006 0x26a005c0030016) (w 0xb141d3400d8006 0xe9c23e80368027 0xc00d800b005a 0x402a87ff0f4a)) (q (w 0x4e0018012802f 0x13c0b880871101 0x6e001800b014e 0x1543ff80130f49) (w 0x6c3d240138002 0x1543ff80131076 0x1f9400b877902a6 0x17cc01240138002)))) (q (q (q (w 0x2c3f8884f028e 0x1a200bc37500b2 0x4c00b810f028e 0xdc416e80fe802f) (w 0x21041a1800510a2 0x163405783d913ce 0x65c09580630b02 0x136427787f112d2)) (q (w 0xc0404e82c5016a 0x40c460882d109e 0x2c2da800709ae 0x93427740058006) (w 0x2c44b8535013a 0x17cc41f80630006 0x2002002c00502b6 0xc1b080051446))) (q (q (w 0x25a4031824c800b 0x27405a82c509de 0x1f543f383010a6a 0x2c00b80050fae) (w 0xd82002c0030026 0x254400240178006 0x1a2002c013002e 0xc05a4013821e)) (q (w 0x7e00180ba8037 0x1aa012c00300d9 0xc02d40278006 0xe001809c8053) (w 0x2252015c00110d5 0x44c126402d8002 0xc031801b09de 0x14d411f88310602)))))) (q (q (q (q (w 0x5c3fa800b1086 0x443580170046 0x3ec16d4003800a 0xc43740238f16) (w 0x144fc4003800a 0x21ac0018013003a 0x1400588430002 0x1601480568007)) (q (w 0x2e01680010355 0x2e005800d0005 0xc00080210ffd 0xe001800d0016) (w 0x21aa002c0270009 0x2e0018001004a 0x62009c0030049 0x1402b80710412))) (q (q (w 0x1274048400582be 0x4c06140198026 0x9e08d880a803b 0x14072820700c9) (w 0x9c0af8411011a 0xc8c011801f01aa 0x127c418800900c6 0x21b400d823f092e)) (q (w 0x343ed8197003a 0x210c005800710ca 0x4c3fa88630032 0xfd400740058006) (w 0x262d5842908e6 0xc03182eb10c5 0x3c0048842801f 0x20c40318081018a)))) (q (q (q (w 0x65c2f6886d047e 0x2c003886505ba 0x4c3fa80050226 0x1400687da800b) (w 0x2c00b800b0026 0x140128852800b 0x2609d80058006 0x260c002844d0271)) (q (w 0x22005c5eb0012 0x12004c00b002e 0x1605c80090022 0x1400b80090055) (w 0x225402c8422800b 0xc00280250002 0x92000c00510de 0x1c01640098162))) (q (w 0xdd43f48025002a 0x1e002800310de 0x200a001c0030011 0x21bc00380030042) (w 0x50002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h112 h116 h120 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728679 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1145 21),Z2011,Z3319⟩,⟨⟨(R Z323 u5 5),Z4151,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u37 Z2296 37),Z3577⟩,⟨Z647,(R Z1627 u28 28),Z2639,Z3813⟩,⟨Z927,(R Z1842 u44 44),(R u121 Z2936 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4097,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1206 u56 56),(R u57 Z2074 57),Z3388⟩,⟨Z405,Z1500,(R (R u110 Z2376 110) u112 112),Z3652⟩,⟨Z734,Z1724,(R u37 (R u21 Z2716 21) 37),Z3862⟩,⟨Z982,(R u37 Z1874 37),(R u121 Z2979 121),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1265 121),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3456⟩,⟨(R Z506 u76 76),Z1537,Z2426,Z3710⟩,⟨Z777,Z1758,Z2796,Z3897⟩,⟨(R u21 Z1046 21),(R u101 Z1901 101),(R u57 Z3106 57),Z4042⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4132 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1341,Z2206,Z3525⟩,⟨Z551,Z1566,(R Z2565 u58 58),Z3759⟩,⟨Z806,Z1797,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3941⟩,⟨(R u21 Z1086 21),Z1958,(R u64 Z3221 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4081,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),Z2026,Z3325⟩,⟨⟨Z333,Z4157,Z333,Z333⟩,(R u21 Z1449 21),(R u110 (R u101 Z2311 101) 110),Z3610⟩,⟨Z671,(R u92 Z1644 92),(R Z2644 u116 116),Z3820⟩,⟨(R (R Z931 u81 81) u84 84),Z1846,(R u121 Z2940 121),Z3971⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4101 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1222,(R u121 Z2093 121),Z3427⟩,⟨(R Z429 u10 10),Z1512,Z2383,Z3660⟩,⟨Z747,Z1729,(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R u20 Z992 20),(R u37 Z1879 37),(R u121 Z3027 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4118,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1282 u81 81),(R u110 Z2161 110),Z3470⟩,⟨(R u12 Z515 12),Z1541,(R u64 Z2445 64),Z3716⟩,⟨(R u12 Z783 12),Z1765,Z2823,Z3905⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u121 Z3137 121),Z4047⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4136 u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1365 u28 28) u59 59),Z2219,Z3547⟩,⟨Z558,Z1573,Z2586,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,(R u57 Z2923 57),Z3947⟩,⟨(R u85 Z1106 85),(R u37 Z1970 37),(R u64 Z3265 64),(R Z4064 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4085 u112 112),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3334⟩,⟨⟨(R Z349 u69 69),(R Z4161 u127 127),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1467 21),(R u101 Z2322 101),Z3632⟩,⟨(R (R Z697 u10 10) u46 46),(R u37 (R u1 Z1677 1) 37),(R u20 Z2651 20),Z3833⟩,⟨(R u20 Z941 20),Z1859,(R u121 Z2944 121),Z3978⟩⟩,⟨⟨⟨Z87,(R Z4105 u112 112),Z87,Z87⟩,(R Z1229 u84 84),(R u121 Z2106 121),Z3436⟩,⟨(R u65 Z450 65),Z1519,Z2389,Z3668⟩,⟨Z761,Z1735,(R Z2776 u56 56),Z3879⟩,⟨(R u20 Z1001 20),(R u37 (R Z1888 u5 5) 37),(R u121 Z3040 121),Z4034⟩⟩,⟨⟨⟨Z139,(R Z4123 u127 127),Z139,Z139⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3512⟩,⟨(R u12 Z519 12),Z1545,Z2511,Z3724⟩,⟨(R u12 Z789 12),Z1774,(R u120 Z2838 120),(R Z3909 u112 112)⟩,⟨(R u85 Z1066 85),(R u37 Z1915 37),Z3158,Z4051⟩⟩,⟨⟨⟨Z284,Z4141,Z284,Z284⟩,(R u92 Z1372 92),Z2251,Z3563⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1584,(R Z2591 u116 116),Z3783⟩,⟨Z883,Z1814,(R u57 Z2927 57),Z3951⟩,⟨(R u85 Z1111 85),(R u101 Z1986 101),(R u64 Z3271 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1187 20),(R Z2059 u112 112),Z3341⟩,⟨Z401,(R u85 Z1488 85),(R u110 Z2372 110),Z3641⟩,⟨(R u110 Z712 110),(R u101 (R u65 Z1703 65) 101),(R u20 Z2662 20),Z3854⟩,⟨(R u20 Z946 20),(R Z1868 u116 116),(R u121 Z2975 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4109,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3446⟩,⟨Z495,Z1530,Z2399,Z3691⟩,⟨Z773,Z1753,(R u120 Z2792 120),Z3885⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1894 101),(R u92 Z3088 92),Z4038⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4127,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u92 Z1316 92),(R Z2196 u59 59),Z3519⟩,⟨Z528,Z1553,Z2557,Z3754⟩,⟨(R u12 Z795 12),Z1787,(R Z2858 u127 127),Z3915⟩,⟨(R u21 Z1078 21),(R u110 (R u101 Z1936 101) 110),(R u110 Z3204 110),Z4055⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R u92 Z1421 92),(R (R Z2271 u76 76) u112 112),Z3569⟩,⟨Z622,Z1596,(R Z2615 u59 59),Z3791⟩,⟨(R u20 Z898 20),Z1822,(R u121 Z2932 121),Z3958⟩,⟨(R u21 Z1131 21),(R u101 Z1997 101),(R u64 Z3283 64),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4078 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1154,Z2016,Z3321⟩,⟨⟨(R Z326 u5 5),Z4152,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 (R u101 Z2304 101) 110),Z3578⟩,⟨Z648,(R u92 Z1633 92),(R Z2641 u116 116),Z3816⟩,⟨Z928,(R Z1843 u44 44),(R u121 Z2937 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,(R u57 Z2076 57),Z3395⟩,⟨Z406,Z1506,(R (R u110 Z2377 110) u112 112),Z3653⟩,⟨Z736,Z1726,(R u37 (R u21 Z2719 21) 37),Z3863⟩,⟨(R (R Z983 u81 81) u84 84),(R u37 Z1875 37),(R u121 Z2980 121),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4115 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),(R u110 Z2144 110),Z3458⟩,⟨(R Z508 u76 76),Z1538,(R (R Z2429 u112 112) u127 127),Z3712⟩,⟨(R u12 Z778 12),Z1760,Z2797,Z3901⟩,⟨(R u21 Z1048 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4043⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4133 u112 112),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1352,Z2211,Z3538⟩,⟨Z554,Z1570,(R Z2566 u58 58),Z3760⟩,⟨Z811,Z1798,(R (R u120 Z2909 120) u128 128),Z3944⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),Z3227,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),Z2029,Z3327⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,(R u21 Z1452 21),(R u101 Z2313 101),Z3613⟩,⟨(R (R Z693 u10 10) u46 46),(R Z1656 u128 128),(R Z2645 u116 116),Z3823⟩,⟨(R (R Z932 u81 81) u84 84),Z1849,(R u121 Z2941 121),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4102 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1223 120),(R u121 Z2096 121),Z3432⟩,⟨(R u65 Z434 65),Z1513,Z2385,Z3661⟩,⟨Z749,Z1731,(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨(R u20 Z993 20),(R u37 Z1880 37),(R u121 Z3028 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2167,Z3501⟩,⟨(R u12 Z516 12),Z1542,(R (R Z2457 u44 44) u46 46),Z3718⟩,⟨(R u12 Z784 12),Z1770,Z2824,Z3906⟩,⟨(R u85 Z1060 85),(R u37 Z1909 37),(R u121 Z3138 121),Z4048⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4138 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R (R Z1366 u28 28) u59 59),Z2220,Z3548⟩,⟨(R Z559 u76 76),Z1577,(R Z2588 u116 116),Z3774⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u57 Z2924 57),Z3948⟩,⟨(R u85 Z1107 85),(R u37 Z1971 37),(R u64 Z3267 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4086 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1171 85),(R u120 Z2049 120),Z3335⟩,⟨⟨Z374,Z4165,Z374,Z374⟩,(R u85 Z1475 85),(R u110 Z2361 110),Z3633⟩,⟨(R u110 Z701 110),(R u37 (R u1 Z1678 1) 37),Z2655,Z3835⟩,⟨(R u20 Z943 20),(R Z1865 u116 116),(R u121 Z2945 121),Z3979⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,Z1235,(R u121 Z2109 121),Z3437⟩,⟨Z455,Z1524,Z2390,Z3670⟩,⟨Z765,Z1749,(R Z2777 u56 56),Z3880⟩,⟨(R u20 Z1005 20),(R u101 Z1889 101),(R u121 Z3041 121),Z4035⟩⟩,⟨⟨⟨Z141,(R Z4124 u112 112),Z141,Z141⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3514⟩,⟨(R u12 Z520 12),Z1546,(R u121 Z2516 121),Z3750⟩,⟨(R u12 Z790 12),Z1775,(R u120 Z2839 120),Z3910⟩,⟨(R u85 Z1068 85),(R u101 Z1932 101),(R (R Z3183 u46 46) u58 58),Z4052⟩⟩,⟨⟨⟨Z285,Z4142,Z285,Z285⟩,(R u92 Z1373 92),Z2252,Z3564⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1585,Z2592,Z3784⟩,⟨(R u20 Z894 20),Z1817,(R u57 Z2928 57),(R Z3952 u112 112)⟩,⟨Z1128,(R u101 Z1987 101),(R u64 Z3274 64),Z4069⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4090,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u20 Z1188 20),Z2064,Z3372⟩,⟨Z402,(R u85 Z1490 85),(R u110 Z2373 110),Z3644⟩,⟨(R u110 Z715 110),(R u101 (R u65 Z1704 65) 101),(R u20 Z2663 20),Z3858⟩,⟨Z956,(R Z1869 u116 116),(R u121 Z2976 121),Z3987⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4111,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1248 57),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3447⟩,⟨Z502,Z1532,Z2401,Z3696⟩,⟨Z774,Z1754,(R u120 Z2793 120),Z3886⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z1895 101),(R u92 Z3094 92),Z4039⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4128,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 Z1325 92),Z2198,Z3521⟩,⟨Z531,Z1559,Z2560,Z3756⟩,⟨(R u12 Z796 12),Z1788,(R u120 Z2888 120),Z3916⟩,⟨(R u21 Z1080 21),(R u101 Z1937 101),(R Z3206 u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4147 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 Z1424 92),(R (R Z2272 u76 76) u112 112),Z3570⟩,⟨(R Z642 u5 5),(R Z1601 u127 127),(R Z2616 u59 59),Z3792⟩,⟨(R u20 Z899 20),Z1825,(R u121 Z2933 121),Z3959⟩,⟨(R u21 Z1133 21),(R u101 Z1998 101),(R u64 (R Z3286 u56 56) 64),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2020,Z3322⟩,⟨⟨Z331,(R Z4153 u127 127),Z331,Z331⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u110 (R u101 Z2307 101) 110),Z3579⟩,⟨Z660,(R u92 Z1637 92),(R Z2642 u116 116),Z3817⟩,⟨Z929,(R Z1844 u44 44),(R u121 Z2938 121),Z3969⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1217 120),(R u57 Z2080 57),Z3401⟩,⟨(R u1 Z417 1),Z1507,(R (R u110 Z2379 110) u112 112),Z3656⟩,⟨Z740,Z1727,(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R (R Z985 u81 81) u84 84),(R u37 Z1876 37),(R u121 Z2981 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),(R u110 Z2154 110),Z3460⟩,⟨Z512,Z1539,(R (R Z2432 u112 112) u127 127),Z3713⟩,⟨Z781,Z1761,Z2804,Z3902⟩,⟨(R u21 Z1049 21),Z1905,(R u57 Z3112 57),Z4044⟩⟩,⟨⟨⟨Z174,(R Z4134 u112 112),Z174,Z174⟩,(R (R Z1363 u28 28) u59 59),Z2217,Z3545⟩,⟨Z556,Z1571,(R Z2567 u58 58),Z3762⟩,⟨Z817,Z1799,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3945⟩,⟨(R u85 Z1104 85),(R u37 Z1961 37),Z3231,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1168 85),(R Z2034 u56 56),Z3328⟩,⟨⟨Z335,Z4159,Z335,Z335⟩,(R u21 Z1461 21),(R u101 Z2317 101),Z3619⟩,⟨(R (R Z694 u10 10) u46 46),(R u37 (R u1 Z1666 1) 37),Z2649,Z3824⟩,⟨(R (R Z933 u81 81) u84 84),Z1853,(R u121 Z2942 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1224 120),(R u121 Z2100 121),Z3433⟩,⟨(R u65 Z443 65),Z1517,Z2387,Z3663⟩,⟨Z754,Z1732,(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨(R u20 Z995 20),(R u37 Z1882 37),(R u121 Z3029 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,Z2170,Z3508⟩,⟨(R u12 Z517 12),Z1543,Z2488,Z3721⟩,⟨Z786,Z1771,(R Z2829 u56 56),Z3907⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),(R u121 Z3150 121),(R Z4049 u127 127)⟩⟩,⟨⟨⟨Z259,(R Z4139 u112 112),Z259,Z259⟩,(R u92 Z1369 92),Z2221,Z3550⟩,⟨(R u12 Z570 12),Z1580,(R Z2589 u116 116),Z3776⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u57 Z2925 57),Z3949⟩,⟨(R u85 Z1108 85),(R u37 Z1972 37),(R u64 Z3268 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1180,(R u120 Z2053 120),Z3337⟩,⟨⟨Z393,(R Z4166 u127 127),Z393,Z393⟩,(R u85 Z1482 85),(R u110 Z2362 110),Z3635⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u20 Z2656 20),Z3840⟩,⟨(R u20 Z944 20),Z1866,(R u121 Z2973 121),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4107,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2112,Z3439⟩,⟨Z491,Z1527,Z2392,Z3689⟩,⟨Z771,Z1750,(R u120 Z2790 120),Z3881⟩,⟨(R u20 Z1008 20),(R u101 Z1890 101),Z3052,Z4036⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4125,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3515⟩,⟨(R u12 Z521 12),Z1547,(R Z2537 u81 81),Z3752⟩,⟨Z792,Z1782,(R u120 Z2842 120),Z3911⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u110 (R u101 Z1933 101) 110),(R u110 Z3192 110),Z4053⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,(R u92 Z1375 92),Z2257,Z3566⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1587,(R Z2593 u116 116),Z3786⟩,⟨(R u20 Z896 20),Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3953⟩,⟨Z1129,(R u101 Z1995 101),(R u64 Z3276 64),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1193 20),(R u57 Z2067 57),Z3375⟩,⟨Z403,(R u85 Z1493 85),(R u110 Z2374 110),Z3645⟩,⟨Z718,Z1712,(R u20 Z2667 20),Z3859⟩,⟨Z962,(R Z1870 u116 116),(R u121 Z2977 121),Z3993⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1251 57),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3452⟩,⟨Z504,Z1533,Z2408,Z3707⟩,⟨Z775,Z1755,(R u120 Z2794 120),Z3889⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z1896 101),(R (R Z3099 u116 116) u128 128),Z4040⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4130,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u92 Z1328 92),Z2201,Z3522⟩,⟨Z532,Z1560,(R Z2562 u58 58),Z3757⟩,⟨Z801,Z1791,(R u120 Z2889 120),(R Z3917 u127 127)⟩,⟨(R u21 Z1081 21),(R u101 Z1938 101),(R u64 Z3219 64),Z4057⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1427 92),(R (R Z2275 u76 76) u112 112),Z3572⟩,⟨(R Z644 u5 5),Z1606,(R Z2618 u59 59),Z3810⟩,⟨Z903,Z1831,(R u121 Z2934 121),(R Z3960 u127 127)⟩,⟨(R u21 Z1140 21),(R u101 Z1999 101),Z3317,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1157 85),Z2022,Z3323⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,Z1447,(R u110 (R u101 Z2310 101) 110),Z3601⟩,⟨(R Z666 u69 69),(R u92 Z1643 92),(R Z2643 u116 116),Z3818⟩,⟨(R (R Z930 u81 81) u84 84),Z1845,(R u121 Z2939 121),Z3970⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1218 120),(R u57 Z2083 57),Z3422⟩,⟨(R u1 Z421 1),Z1511,Z2382,Z3658⟩,⟨Z743,Z1728,(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R u20 Z990 20),(R u37 Z1878 37),(R u121 Z2982 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1274 121),(R u110 Z2156 110),Z3465⟩,⟨(R u12 Z513 12),Z1540,(R u64 Z2443 64),Z3715⟩,⟨(R u12 Z782 12),Z1763,Z2806,Z3903⟩,⟨(R u21 Z1052 21),(R u37 Z1906 37),(R u57 Z3124 57),Z4045⟩⟩,⟨⟨⟨Z180,(R Z4135 u112 112),Z180,Z180⟩,(R (R Z1364 u28 28) u59 59),Z2218,Z3546⟩,⟨Z557,Z1572,Z2577,Z3763⟩,⟨(R (R Z825 u76 76) u112 112),Z1800,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3946⟩,⟨(R u85 Z1105 85),(R u37 Z1969 37),(R Z3237 u59 59),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1169 85),(R u120 Z2043 120),Z3331⟩,⟨⟨(R Z348 u69 69),(R Z4160 u127 127),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1462 21),(R u101 Z2320 101),Z3620⟩,⟨(R Z695 u46 46),(R u37 (R u1 Z1672 1) 37),Z2650,Z3830⟩,⟨Z936,Z1855,(R u121 Z2943 121),Z3974⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3434⟩,⟨(R u65 Z449 65),Z1518,Z2388,Z3665⟩,⟨Z755,Z1734,Z2753,Z3876⟩,⟨(R u20 Z999 20),(R u37 Z1885 37),(R u121 Z3039 121),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1309 u10 10) u28 28),Z2188,Z3509⟩,⟨(R u12 Z518 12),Z1544,(R u57 Z2490 57),Z3722⟩,⟨(R u12 Z788 12),Z1773,(R Z2830 u56 56),Z3908⟩,⟨(R u85 Z1064 85),(R u37 Z1912 37),(R Z3155 u127 127),Z4050⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4140 u112 112) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1370 92),Z2222,Z3551⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1582,(R Z2590 u116 116),Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,(R u57 Z2926 57),Z3950⟩,⟨(R u85 Z1109 85),(R u101 Z1985 101),(R u64 Z3270 64),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u120 Z2056 120),Z3339⟩,⟨⟨Z400,(R Z4167 u127 127),Z400,Z400⟩,(R u85 Z1487 85),(R u110 Z2365 110),Z3639⟩,⟨(R u110 Z706 110),(R u101 (R u65 Z1698 65) 101),(R u20 Z2657 20),Z3841⟩,⟨(R u20 Z945 20),(R Z1867 u116 116),(R u121 Z2974 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4108,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2117,Z3445⟩,⟨Z492,Z1529,Z2394,Z3690⟩,⟨Z772,Z1752,(R u120 Z2791 120),Z3882⟩,⟨(R (R u20 Z1010 20) u28 28),(R u101 Z1892 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4037⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4126,(R u20 Z153 20),(R u20 Z153 20)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3517⟩,⟨(R u12 Z522 12),Z1550,Z2541,Z3753⟩,⟨(R u12 Z794 12),Z1785,Z2851,Z3913⟩,⟨(R u21 Z1077 21),(R u101 Z1934 101),(R u110 Z3194 110),Z4054⟩⟩,⟨⟨⟨Z288,Z4145,Z288,Z288⟩,Z1393,Z2263,Z3568⟩,⟨Z621,Z1591,Z2594,Z3789⟩,⟨(R u20 Z897 20),Z1819,(R u121 Z2930 121),Z3954⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),(R u64 Z3280 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z1194 20),(R u57 Z2070 57),Z3384⟩,⟨Z404,Z1496,(R u110 Z2375 110),Z3651⟩,⟨Z724,Z1723,(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z980,(R u37 Z1873 37),(R u121 Z2978 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4113 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1254 57),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3454⟩,⟨Z505,Z1536,Z2421,Z3708⟩,⟨Z776,Z1757,(R u120 Z2795 120),Z3896⟩,⟨(R (R u20 Z1015 20) u28 28),(R u101 Z1898 101),Z3105,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4131,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1339,Z2205,Z3524⟩,⟨Z538,Z1562,(R Z2563 u58 58),Z3758⟩,⟨Z805,Z1796,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3940⟩,⟨(R u21 Z1085 21),(R u110 (R u101 Z1940 101) 110),(R u64 Z3220 64),Z4058⟩⟩,⟨⟨⟨Z320,Z4149,Z320,Z320⟩,(R u92 Z1433 92),(R u37 Z2291 37),Z3574⟩,⟨Z645,(R u64 Z1615 64),Z2636,Z3811⟩,⟨Z926,(R Z1840 u44 44),(R u121 Z2935 121),Z3964⟩,⟨(R u21 Z1144 21),Z2009,Z3318,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
