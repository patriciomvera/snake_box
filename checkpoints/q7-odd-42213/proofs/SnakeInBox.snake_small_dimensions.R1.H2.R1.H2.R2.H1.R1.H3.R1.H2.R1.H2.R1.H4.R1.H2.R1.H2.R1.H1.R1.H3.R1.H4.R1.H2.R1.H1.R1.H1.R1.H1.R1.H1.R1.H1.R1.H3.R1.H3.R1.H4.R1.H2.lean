import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2673847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302115428) (lf 57349) (lf 57349)) (lf 3288703013) (lf 1695823) (lf 16443547829)) (node (node (lf 1207006484530069517) (lf 125358687682646) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 1253401) (lf 68723570860085) (lf 9003074085041038983332) (lf 3350935)) (node (lf 55528357437477) (lf 1859779) (lf 9298240007368015970476) (lf 3244399))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 53331750395921) (lf 1135045110511911098)) (node (node (lf 113811198828687) (lf 131956697071716) (lf 113811198828687) (lf 113811198828687)) (lf 33538661720085) (lf 139103322218715) (lf 3375385)) (node (lf 10805747853) (lf 12953559221) (lf 136904835916005) (lf 3162443)) (node (lf 125906229436549) (lf 14430101703) (lf 1076488969238724782) (lf 3187075))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 14295916691) (lf 9445872513900345131228)) (node (lf 12013756563) (lf 516147) (lf 122610245099679) (lf 3309863)) (node (lf 8191210140627843104910) (lf 516143) (lf 136905372803241) (lf 3473751)) (node (lf 127004935774343) (lf 1712265) (lf 8892402629997261095088) (lf 83572547584016))) (node (node (node (lf 9739988966106397196292) (lf 15302418532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 91882494582086001678942224) (lf 1761493) (lf 141304224686273)) (node (lf 117110136283283) (lf 1116994424494424216) (lf 15504023779) (lf 3391797)) (node (lf 123708011454623) (lf 141300197728433) (lf 62129722466349) (lf 3391845)) (node (lf 101716705222821) (lf 6241787981) (lf 2023651) (lf 116558433779736)))) (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 7449731143) (lf 17249018103)) (node (node (lf 13758472325) (lf 131955757547606) (lf 13758472325) (lf 13758472325)) (lf 434227) (lf 14698569883) (lf 3457285)) (node (lf 1261025489527668744) (lf 68723570810925) (lf 1612349146651181094) (lf 3473729)) (node (lf 55528894341157) (lf 11953868503918561476612) (lf 7584211023) (lf 3408241))) (node (node (node (lf 78582687194285503361908741) (lf 117659019165736) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243471) (lf 14027448465) (lf 1711436586065690684)) (node (node (lf 82209907429036952849072136) (lf 16644882534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 16980353237) (lf 3490073)) (node (lf 990879889287708812) (lf 16980123837) (lf 16175145191) (lf 3293515)) (node (lf 8412526040113556504708) (lf 14430036103) (lf 62129856716849) (lf 3416479))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 1744981) (lf 9335178535360133824700)) (node (lf 29138736029715) (lf 106115288703145) (lf 53332690051153) (lf 3457321)) (node (lf 35736342700049) (lf 105565935583390) (lf 909419) (lf 3277149)) (node (lf 1035923583015338118) (lf 745549) (lf 1007699) (lf 123154966773776))) (node (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849705) (lf 2040023) (lf 141303419248833)) (node (lf 99516071190661) (lf 4094124083) (lf 59930162274341) (lf 3522869)) (node (lf 106113677861009) (lf 9445602264933595545776) (lf 110016824881924623630434348) (lf 3539301)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 2056403) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 16040845519) (lf 1024123)) (node (node (lf 1216014783430647814) (lf 126458870415456) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 417811) (lf 53332555817045) (lf 3178761)) (node (lf 155037179535378) (lf 11658900736126696718380) (lf 127008828350631) (lf 3178821)) (node (lf 99517413531813) (lf 15369674949) (lf 7449731119) (lf 3506545))) (node (node (node (lf 13221601413) (lf 11275165736) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 132505178579089) (lf 141304224768189)) (node (node (lf 7674638247921714299016) (lf 16644964464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101716973625493) (lf 53332690034775) (lf 3326235)) (node (lf 990895282853150860) (lf 16980091053) (lf 15638257833) (lf 3391829)) (node (lf 2751782919) (lf 14027382981) (lf 1657386792661942320) (lf 3539325))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 35737416605737) (lf 1531270608053633044) (lf 210014909087806)) (node (lf 46730922074117) (lf 136901614280873) (lf 1585320401457348688) (lf 3195179)) (node (lf 1297071879269580816) (lf 35738356260897) (lf 1958123) (lf 3408225)) (node (lf 10920688686960707141640) (lf 1679555) (lf 679987) (lf 10604445720))) (node (node (node (lf 92919001325701) (lf 117661971955796) (lf 92919001325701) (lf 92919001325701)) (lf 106114751766697) (lf 1745049) (lf 1157561459784024256)) (node (lf 7822230218758660702340) (lf 16845873339) (lf 13134568224772871192612) (lf 3473719)) (node (lf 417827) (lf 9445602263833815416992) (lf 132507057823917) (lf 3457383)) (node (lf 10994736881380318609442) (lf 15906513101) (lf 1728691) (lf 16644243480)))) (node (node (node (node (lf 873787397950718084) (lf 2031651) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 1712209) (lf 1007675)) (node (node (lf 96217938927759) (lf 16644833376) (lf 96217938927759) (lf 96217938927759)) (lf 837768498751226002) (lf 68725987057741) (lf 3440913)) (node (lf 102815008776339) (lf 12685107381) (lf 8781695141208057757862) (lf 3211591)) (node (lf 125906229469349) (lf 56630687948871) (lf 132507191861423) (lf 3506547))) (node (node (node (lf 7231862348606289805445) (lf 105565196386356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 5839167571) (lf 141304224653533)) (node (lf 1204243) (lf 9002857885867424759956) (lf 6510338127) (lf 3178789)) (node (lf 122608365592719) (lf 4362592303) (lf 16712016101) (lf 3539285)) (node (lf 6912532487) (lf 1712325) (lf 141303419347121) (lf 3441023))) (node (node (node (lf 22541666164743) (lf 14362894422) (lf 22541666164743) (lf 22541666164743)) (lf 35737416572945) (lf 9003002017000365523092) (lf 141304224751857)) (node (lf 10182981044251920580612) (lf 136902151184537) (lf 9445746397716005126304) (lf 3359023)) (node (lf 15100813471) (lf 1441187618913386528) (lf 62129722662989) (lf 3514795)) (node (lf 1333091880732491784) (lf 1794243) (lf 2007267) (lf 98966247473176))) (node (node (node (lf 10268844169) (lf 131955623329876) (lf 10268844169) (lf 10268844169)) (lf 132504104607917) (lf 2039961) (lf 3227907)) (node (lf 5838675975) (lf 9224227824150620029082) (lf 9003074085041039229092) (lf 3522875)) (node (lf 1466531) (lf 811075) (lf 139104127590605) (lf 3244397)) (node (lf 1925295) (lf 15906611405) (lf 16712114357) (lf 12886196288))))) (node (node (node (node (node (lf 155653) (lf 2031774) (lf 155653) (lf 155653)) (lf 4094042157) (lf 5436465223) (lf 16443416757)) (node (node (lf 9731940485) (lf 126458199326806) (lf 9731940485) (lf 9731940485)) (lf 132504104607889) (lf 14967087323) (lf 3350935)) (node (lf 2214797333) (lf 35738221977645) (lf 1892455) (lf 3375425)) (node (lf 29139809902597) (lf 1613893) (lf 9298226494919463764140) (lf 3285391))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 62128917192721) (lf 2072701)) (node (node (lf 927837190414786694) (lf 16644866148) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125476) (lf 16980353243) (lf 3408153)) (node (lf 14832378005) (lf 139101174472885) (lf 15638257893) (lf 3195211)) (node (lf 6641602578041397330052) (lf 15503843527) (lf 1974385) (lf 3219847))) (node (node (node (lf 319495) (lf 15772057652) (lf 319495) (lf 319495)) (lf 8781505959783715618958) (lf 14698602707) (lf 9445872513900345131196)) (node (lf 14161240211) (lf 417831) (lf 122609976598687) (lf 3375401)) (node (lf 999903581619609742) (lf 106115691405471) (lf 16175145129) (lf 3490135)) (node (lf 127005338427527) (lf 1908873) (lf 9445818464106941382832) (lf 10604380176))) (node (node (node (lf 9740061023700435124228) (lf 15436636262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91882494649641645491191824) (lf 16711868629) (lf 141304224555201)) (node (lf 10268876933) (lf 1116998273120665752) (lf 1876069) (lf 3424565)) (node (lf 12953329817) (lf 141300197695665) (lf 68726792429645) (lf 3424613)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 2023635) (lf 117657945423896)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 16040730831) (lf 17249018041)) (node (node (lf 13758734477) (lf 16644751446) (lf 13758734477) (lf 13758734477)) (lf 3959857203) (lf 16846119067) (lf 3514795)) (node (lf 12416393365) (lf 11658630518499585720364) (lf 1612345298024710182) (lf 3506497)) (node (lf 55528894275589) (lf 11953940561512599404548) (lf 7584210991) (lf 3441009))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 132505178595473) (lf 1711436586065559612)) (node (node (lf 82209907429036952849055752) (lf 16107044971) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387141674136010772) (lf 16980353229) (lf 3522841)) (node (lf 990895282853200020) (lf 12685058221) (lf 132506789404841) (lf 3342667)) (node (lf 1368103) (lf 15503777927) (lf 1657386792662171728) (lf 3441021))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 51132995510293) (lf 9445872510601273245884)) (node (lf 46730922074131) (lf 106115288703129) (lf 53332690051105) (lf 3506473)) (node (lf 53328528744465) (lf 105565935485086) (lf 876643) (lf 3342685)) (node (lf 1384489) (lf 745551) (lf 1007667) (lf 125353990062096))) (node (node (node (lf 10268778631) (lf 2031683) (lf 10268778631) (lf 10268778631)) (lf 106114751783057) (lf 1761433) (lf 1157563659344281824)) (node (lf 12147925125) (lf 8254890043) (lf 1603340847750594628) (lf 3359031)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 110016824868412175078228012) (lf 3359079)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 2056371) (lf 10201423896)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 14966972559) (lf 8389615707)) (node (node (lf 87420906365063) (lf 15033262176) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 68725718605909) (lf 3293453)) (node (lf 10671579283) (lf 106115557187765) (lf 131407143297191) (lf 3227973)) (node (lf 95119098552453) (lf 15369543813) (lf 110620845065368920025317422) (lf 3539313))) (node (node (node (lf 11074183301) (lf 131952670539816) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 16175079633) (lf 139105067180253)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 134702591025317) (lf 6510338139) (lf 3211553)) (node (lf 88521357615247) (lf 1564735) (lf 136905372803301) (lf 3424597)) (node (lf 6912548903) (lf 1630405) (lf 1657386792527724592) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16644571200) (lf 13356032135) (lf 13356032135)) (lf 26941055115281) (lf 1531274456545656852) (lf 210014908956734)) (node (lf 46732801155093) (lf 136901614280857) (lf 1585320401457348640) (lf 3244331)) (node (lf 10805829785) (lf 1441187619047702576) (lf 2056427) (lf 3440993)) (node (lf 1333091880732508196) (lf 1794253) (lf 1666398938913718322) (lf 10200834072))) (node (node (node (lf 10268778629) (lf 125358553464916) (lf 10268778629) (lf 10268778629)) (lf 97318390276241) (lf 16711852185) (lf 3162371)) (node (lf 204819) (lf 12819325083) (lf 1603340847750348836) (lf 3506487)) (node (lf 811043) (lf 565315) (lf 139104396091597) (lf 3506535)) (node (lf 1433773) (lf 14832738501) (lf 9224480056518695862450) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 2031779) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 62128917192783) (lf 8255135803)) (node (node (lf 113810124972175) (lf 126459138850916) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 68725718556749) (lf 3457297)) (node (lf 981886983952621714) (lf 139100906021045) (lf 9076843046387410583718) (lf 3227975)) (node (lf 125905424130181) (lf 56630687883271) (lf 131407143362735) (lf 3539315))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 6107603027) (lf 139104664527069)) (node (lf 172051) (lf 9002839869819446395028) (lf 6376087639) (lf 3227941)) (node (lf 855771900802187406) (lf 532543) (lf 136904835899561) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 15638077637) (lf 141303419117745) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 15033172035) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446953) (lf 1761367) (lf 141304224751841)) (node (lf 10268876947) (lf 136901614182553) (lf 1859683) (lf 3457327)) (node (lf 88521357598865) (lf 141300197744825) (lf 62129722662957) (lf 3539297)) (node (lf 101716168335525) (lf 1053962173398220994) (lf 2007251) (lf 105563317338136))) (node (node (node (lf 11342585993) (lf 16644735060) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 1117015867253227672) (lf 3252619)) (node (lf 712729) (lf 1548349) (lf 8707908163813707907236) (lf 3178813)) (node (lf 1859747) (lf 1614019) (lf 139104127590573) (lf 3309933)) (node (lf 1532067) (lf 14832738445) (lf 16980549861) (lf 14228373588))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 6376005711) (lf 16712130791)) (node (node (lf 11611021453) (lf 14362173526) (lf 11611021453) (lf 11611021453)) (lf 8855301943827497320616) (lf 14967070931) (lf 3416479)) (node (lf 2214797321) (lf 68723839311925) (lf 61029808136231) (lf 3408193)) (node (lf 55528894308389) (lf 55531042086981) (lf 1957999) (lf 3342703))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 12396716465226540220432) (lf 68726792364093)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 139103322218701) (lf 3424537)) (node (lf 14832279693) (lf 12953559213) (lf 128108608659625) (lf 3244363)) (node (lf 8412490009117514285188) (lf 13893165191) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (lf 1450033) (lf 14430134419) (lf 9445872513900345000124)) (node (lf 945853788618653843) (lf 516135) (lf 1008928926708973774) (lf 3408169)) (node (lf 999903581552459918) (lf 106115691307167) (lf 16712016041) (lf 3539287)) (node (lf 783718705347707014) (lf 1044949476048404616) (lf 9445818463007429755056) (lf 105562780467216))) (node (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 1843415) (lf 141303956250817)) (node (lf 12147957909) (lf 1531963) (lf 59930162520133) (lf 3473717)) (node (lf 12953329809) (lf 141300197695649) (lf 68726792429613) (lf 3457381)) (node (lf 8560118009301034123428) (lf 5436448781) (lf 2023603) (lf 123155503644696)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14966972615) (lf 9445854497302812360888)) (node (node (lf 918828891648401540) (lf 138552827412566) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 9224371956933029675162) (lf 3547567)) (node (lf 828750302635262088) (lf 11658900736126696767532) (lf 1612349146650951718) (lf 3522881)) (node (lf 88255274378863047984037892) (lf 15369609413) (lf 7449927759) (lf 3457393))) (node (node (node (lf 10000375941) (lf 125355600674856) (lf 10000375941) (lf 10000375941)) (lf 91277957943850287122137102) (lf 16174948557) (lf 14020088513050138345532)) (node (node (lf 6493974569610265067656) (lf 2031723) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716973740197) (lf 9298167940976811344076) (lf 3244315)) (node (lf 990895282853200012) (lf 139100905971885) (lf 16712016103) (lf 3342673)) (node (lf 3154452519) (lf 127008023109831) (lf 1657386792662171696) (lf 3473789))) (node (node (node (lf 13355786375) (lf 125357211287616) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 1531274456545771588) (lf 7449862207)) (node (lf 46732801122323) (lf 136902151184565) (lf 53332689952801) (lf 3522857)) (node (lf 53330676293657) (lf 1581121) (lf 1007723) (lf 3318163)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 811091) (lf 9664552976))) (node (node (node (lf 11342520455) (lf 2031811) (lf 11342520455) (lf 11342520455)) (lf 132504104607919) (lf 16711950549) (lf 1157563659344150720)) (node (lf 14295670933) (lf 94905178124558541550665754) (lf 1603340847750594596) (lf 3408183)) (node (lf 303139) (lf 9445602264933595480224) (lf 139104396091621) (lf 3408231)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 1859795) (lf 15771828248)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 16040714383) (lf 8389615675)) (node (node (lf 96216999387271) (lf 15772418144) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 53332555767885) (lf 3211535)) (node (lf 12550660251) (lf 12953559227) (lf 9076870068535266394310) (lf 3293509)) (node (lf 125905692598437) (lf 8412670172895966150788) (lf 132507192058063) (lf 3359091))) (node (node (node (lf 13221666949) (lf 16644374568) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 16174948497) (lf 141304224719069)) (node (node (lf 7674638256168252850312) (lf 16913465468) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6936804533563976614036) (lf 53332690001999) (lf 3244321)) (node (lf 122606352326811) (lf 4362592315) (lf 16175145189) (lf 3473749)) (node (lf 56627600613383) (lf 1712327) (lf 141303419363565) (lf 3383707))) (node (node (node (lf 891803995215036551) (lf 14228676692) (lf 891803995215036551) (lf 891803995215036551)) (lf 62125695672361) (lf 14832804037) (lf 210014103650366)) (node (lf 46732801122309) (lf 106115288604825) (lf 1585320401457250336) (lf 3309867)) (node (lf 10805829777) (lf 1441187619047702560) (lf 1941613) (lf 3473761)) (node (lf 1333088032240467976) (lf 1695939) (lf 2023669) (lf 10939990040))) (node (node (node (lf 11342520453) (lf 126458065109076) (lf 11342520453) (lf 11342520453)) (lf 132503030833321) (lf 2040033) (lf 3187075)) (node (lf 5838675987) (lf 12550824091) (lf 130307497435301) (lf 3522871)) (node (lf 1351843) (lf 581699) (lf 139104396091565) (lf 3539303)) (node (lf 1532077) (lf 15906480325) (lf 16980582645) (lf 11275583528)))) (node (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 53331750412305) (lf 16980599003)) (node (node (lf 96217938911367) (lf 15301697636) (lf 96217938911367) (lf 96217938911367)) (lf 33538661834789) (lf 12839492374438441861196) (lf 3522833)) (node (lf 10805797013) (lf 16980091067) (lf 9076870068535266164902) (lf 3293511)) (node (lf 99517413499013) (lf 12027664488512300269574) (lf 1080995317913796814) (lf 3252619))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 12819226767) (lf 5704933395) (lf 139104664527037)) (node (lf 221203) (lf 9002857884217955877012) (lf 6376054863) (lf 3309861)) (node (lf 999887088878043278) (lf 4362592303) (lf 15638241449) (lf 3408215)) (node (lf 96218610196615) (lf 1908933) (lf 9445818464107210014928) (lf 3506559))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 62125695639569) (lf 1540282755446358086) (lf 141304224751809)) (node (lf 12147925139) (lf 864792845361676440) (lf 6913040483) (lf 3178801)) (node (lf 106113677910169) (lf 141300197744817) (lf 68727060930637) (lf 3342691)) (node (lf 101716705222823) (lf 1679437) (lf 2007219) (lf 10201096216))) (node (node (node (lf 11342651529) (lf 138552693194836) (lf 11342651529) (lf 11342651529)) (lf 106114751733905) (lf 1794139) (lf 3260675)) (node (lf 712723) (lf 35738222026805) (lf 9003056068993060733092) (lf 3309885)) (node (lf 1351717) (lf 1630403) (lf 139104127393965) (lf 3342701)) (node (lf 1053944579064430754) (lf 15906480269) (lf 16980549845) (lf 14362591318))))) (node (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 7449747535) (lf 16577781975)) (node (node (lf 13758505101) (lf 15772336214) (lf 13758505101) (lf 13758505101)) (lf 1466419) (lf 14967070875) (lf 3449251)) (node (lf 18143619751945) (lf 68723839311917) (lf 1612349146651181126) (lf 3440961)) (node (lf 55528088969221) (lf 55531042021381) (lf 7584211047) (lf 3375473))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 16174948559) (lf 1711436586065690716)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 1387137825643986964) (lf 16980386013) (lf 3473689)) (node (lf 846764701211852940) (lf 139101174472877) (lf 136905372803303) (lf 3260747)) (node (lf 8412526037914533249156) (lf 15503909063) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 4765048839) (lf 16644472884) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 8043744303020015894674) (lf 9445872513899808129212)) (node (lf 1220629) (lf 170428463464486) (lf 1843297) (lf 3424553)) (node (lf 1318945) (lf 105565935583406) (lf 893035) (lf 3391835)) (node (lf 1035923583082487970) (lf 647245) (lf 1007715) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 16107044931) (lf 9731907719) (lf 9731907719)) (lf 97318524493969) (lf 16711950551) (lf 141303956119745)) (node (lf 14295441557) (lf 4228358203) (lf 59930162520101) (lf 3506485)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 110016382146554406048989228) (lf 3506533)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 2056419) (lf 125354526933016)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 16040714439) (lf 2056315)) (node (node (lf 1216014781417381894) (lf 125359358771296) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 483379) (lf 1810525) (lf 3383707)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 128108608413863) (lf 3547567)) (node (lf 88255274414894044026257412) (lf 13758931077) (lf 7449927727) (lf 3482023))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 14027432081) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 2031851) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103916265447589) (lf 1826911) (lf 3277083)) (node (lf 990895282450497676) (lf 16980091061) (lf 136904835915945) (lf 3375445)) (node (lf 56628003282983) (lf 127008023044231) (lf 13577312605488510795824) (lf 3506557))) (node (node (node (lf 11208351879) (lf 126456722931776) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 1531274456545771540) (lf 210014909087838)) (node (lf 29138736029701) (lf 101716973658265) (lf 53332555735073) (lf 3162411)) (node (lf 53330676293649) (lf 35738356260913) (lf 1941739) (lf 3375457)) (node (lf 26940786663433) (lf 1695949) (lf 811059) (lf 16644177936))) (node (node (node (lf 9731907717) (lf 16913031292) (lf 9731907717) (lf 9731907717)) (lf 132503030849681) (lf 2040021) (lf 1157563658807279808)) (node (lf 117110136283269) (lf 12819341499) (lf 1603336999258325028) (lf 3424567)) (node (lf 319523) (lf 9445602264933327044768) (lf 132507057823949) (lf 3424615)) (node (lf 385069) (lf 14832771277) (lf 1859763) (lf 131951596797976)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 8781650092566125265038) (lf 1007707)) (node (node (lf 113809185431687) (lf 131956428636256) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 68725987057749) (lf 3326223)) (node (lf 14698143899) (lf 139101174472891) (lf 9076870068535266394278) (lf 3342661)) (node (lf 99517145063557) (lf 1630279) (lf 132507192058031) (lf 3391859))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 1728595) (lf 141304224719037)) (node (lf 7674638256168252833928) (lf 9002857885867424759972) (lf 6510338135) (lf 3293473)) (node (lf 105014032031887) (lf 4362592315) (lf 132506789388457) (lf 3490133)) (node (lf 6912598055) (lf 1630345) (lf 141303419363505) (lf 3408255))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 121510330671253) (lf 1720442135247568958)) (node (lf 10182836929063844724740) (lf 136902151184553) (lf 1585320401323032608) (lf 3326251)) (node (lf 12953329823) (lf 1441187619047604256) (lf 68727060930661) (lf 3490145)) (node (lf 1333091880732508168) (lf 1794255) (lf 2056437) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 15772319828) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 1843353) (lf 3195139)) (node (lf 204807) (lf 16845856923) (lf 9003074085041039229124) (lf 3391803)) (node (lf 1368227) (lf 680003) (lf 132507057627309) (lf 3178861)) (node (lf 1532079) (lf 13758931085) (lf 16712114405) (lf 12080889908)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 62128917192781) (lf 16980598971)) (node (node (lf 113810124955783) (lf 15772450916) (lf 113810124955783) (lf 113810124955783)) (lf 33538661834773) (lf 12839492372788973043788) (lf 3178773)) (node (lf 14832378011) (lf 106115557138605) (lf 132506789404901) (lf 3342663)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 1080995317913600174) (lf 3449251))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 6107586579) (lf 139104127525053)) (node (lf 679955) (lf 9002857885867424645268) (lf 123710025097375) (lf 3211559)) (node (lf 999903581619609754) (lf 516155) (lf 16712081641) (lf 3424599)) (node (lf 127005338443943) (lf 1613961) (lf 9445818464107210014896) (lf 3539327))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446929) (lf 1108007568553951430) (lf 141304224686305)) (node (lf 14295408787) (lf 1116998273120764072) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 106113677910161) (lf 141300197728441) (lf 68727060930605) (lf 3375461)) (node (lf 101716168335497) (lf 5436448837) (lf 2056439) (lf 13087473688))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 6376104027) (lf 3293443)) (node (lf 712711) (lf 68723839311931) (lf 9003074083391570215076) (lf 3326269)) (node (lf 29140078370853) (lf 1728707) (lf 8855504637150434525356) (lf 3162479)) (node (lf 1417261) (lf 8707854109071898083468) (lf 16980549813) (lf 15033679968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de1cc84b508b9 0x1a9445cc79f0ea5 0xad42ee82be9177 0x3ac0ce832b056b) (w 0x3ac0cb82b4917b 0x23063088652917f 0x230e1088213024d 0xf12462c5c90ca5)) (q (w 0x1ea43b048c78a62 0x232465c7891193 0x175c32348cd87ee 0x34c15246478c96) (w 0xae2467c2890c97 0x1cea468c3210596 0x1ed437548d38f6a 0x1e9a46bc6a111ab))) (q (q (w 0x236e3a888d98f52 0x237e26988dd8c4e 0x13ee27d85d90a01 0x7c41a081ad058d) (w 0x19ec35c86d3031a 0x1433986790cea 0x238612080a28a03 0x113a471c5870ca1)) (q (w 0x1ed43d948e58872 0x49a474c7a511cf 0x1e22475c11301ba 0x23b62d5862711b2) (w 0x2082477c5c70cad 0x22d2478c85305b6 0x1902479c5f90bfe 0xb2c41048f58bbe)))) (q (q (q (w 0xd140fe48f7859e 0x11c443d48f98686 0x11bc3f048fb88f2 0x23fe47d87f111fb) (w 0x11e4480c4771131 0x1fc423a87e49207 0x1ed439749059206 0x23be4778506920f)) (q (w 0x23c2484c7a90e09 0xb5441a490b85b2 0x1d3a478c8f11216 0x24363d9890b8f6a) (w 0x1e542e9490f89aa 0xb4c41a49118d1e 0x1e7c3714913859e 0x245e1d48054922b))) (q (q (w 0x1d4448cc7a90e61 0x1f9c29c87f09237 0x1174485873a923b 0x24861d3851a923f) (w 0x1c2c3abc7590ead 0x1b82492c4d51247 0xb5c3f849279212 0x24a647887d70fb6)) (q (w 0xa9a495c6110c9d 0x1e7c399492d803a 0x1a2c37382a6925f 0x1e8437d49318e6e) (w 0x24d634587bc9267 0x23dc3eb82c90fb5 0x24de308865091ef 0x244c40f82db108d))))) (q (q (q (q (w 0x24e619d86529227 0x1ed4381493b8c22 0x1a3c3818356927b 0x2506328893f8f66) (w 0xb1c4a1c8d50e05 0x4ea4a3c357128b 0x179415c494982a6 0x253613881fc9297)) (q (w 0xb1a4a7c479108d 0xd5a112c229044a 0x9fc1b849518676 0x255637582c692a7) (w 0x1e1a4abc289054d 0x256e3b589598f6a 0x190a4aec56d0c8d 0x21ea4afc5dd0bd6))) (q (q (w 0x1ca24b0c5f50bfa 0x7c41e686d50e9a 0x17fc2fa884692c7 0x259e14a82b892cb) (w 0x624b4c27f06d1 0xc8c322496b8752 0x1a0c36b496d8bfe 0x231422e46d783e2)) (q (w 0x25c62e784ee92df 0x25ce19785ff0c89 0x25424bac61f03f9 0x54c3fa49778e0a) (w 0x25ee2c3865492f3 0x7f24bec1531005 0x1ea4370497f8416 0x206c43680189303)))) (q (q (q (w 0x260e2ed864490db 0x261625585730c8d 0x261e39b87590dcd 0xa244c4c93108a1) (w 0x11ac23c888a9317 0x1d943c78734931b 0x26462778451131f 0x1eca4c9c5570fcd)) (q (w 0x24fc32a493d927a 0x26564938358927f 0x18324cbc7590e6d 0xdf44b5499985a2) (w 0x266e13f81ec92d7 0x26760ba817703d1 0x1daa4cfc5550c8d 0x185c32949a18f6a))) (q (q (w 0x26962e586529347 0x11424d3c4a307b5 0x1b540f849a98ba2 0x25664ac87b28dab) (w 0x7aa4d5c6550b62 0x16824d6c5310382 0xfd42de49af881e 0x26ce2c286549363)) (q (w 0x26d6138819103d9 0x150c0f682150b7d 0x150c13f81ea936f 0x58c19483709373) (w 0x250e4a183549377 0x1eaa4dec9150f55 0x26f431549bf8f3e 0x96c4ca82aa9383)))))) (q (q (q (q (q (w 0xcec1aa4995830a 0x1b8434287051387 0x251a4e2c289054a 0x1964444833b04b6) (w 0x155427c8880928f 0xa8c317817d030a 0x1c1434286e10f4e 0x223424b83051386)) (q (w 0x18aa4e3c289128e 0x23543d249c98c22 0x184419d862b058e 0x273619d82c69397) (w 0xd9a4e7c68f0dd6 0xb1a4e8c237045e 0x1e9a4a1c33b1286 0x274e1aa89099212))) (q (q (w 0x74c37087a90d89 0x27560c2825b0546 0x275e363879f0e0d 0x13124ecc3f50b01) (w 0x50c09d840d090e 0x25444e78702890f 0x276e25b845c939f 0xa924eec68f0e76)) (q (w 0x1d0c4b749df8ba2 0x1bcc343868b0f72 0xcec25b82c70dde 0x27863cf873e92df) (w 0x24e44f1c45d0f72 0x12dc4b785cb0ba2 0x1ee43cf86ee92df 0x279632982c70ddf)))) (q (q (q (w 0x1b4c4f3c79d0cf1 0x13dc4c949e9800a 0x13f410a85809327 0xcb40fe49eb89ee) (w 0x27be3cf86c693db 0xc6c4f649f18f16 0x144f387248637 0x155431449e7879a)) (q (w 0x27ce01381d493db 0x13424fac6c703a1 0x236c31548dd91ba 0x242e48586ea91b7) (w 0x1c924fbc2890545 0x277439749f98f3a 0x27f6251848c93f7 0x12324aac68f12a9))) (q (q (w 0x45c4fe448d822e 0x27fe2bc84f693fb 0xb1a500c5cf058d 0xcc40fe4a038512) (w 0x12ac4d34a05863a 0x281e0c284ee934f 0xd1a504c90d0ca5 0x4f60a1813d05e6)) (q (w 0x2762340c6830d01 0x7b427e820f0b72 0x1a0e168819909f2 0x1d8422685cd09d5) (w 0x13423b0c6850e62 0x282e3de89d98eae 0x134431385a50c9d 0x1a1c3a787a50f72))))) (q (q (q (q (w 0x117439d873f0d1e 0x1fcc25b8611092e 0x264a506c4390cba 0x1d643a149938aaa) (w 0x259a508c6f3141f 0x22fc00c8a1381ba 0x285e1cb896e942b 0x1f6a50cc18503a5)) (q (w 0x6ac3f78a0d142e 0x11bc3f083a70fc6 0xd444604a0d872e 0x1e943dc84d30c56) (w 0x1cfc34786870e9e 0x125c50dc45d0e76 0x1f6c3f984b70c22 0x10e450686650cb2))) (q (q (w 0x1f841cb83a70fc6 0x10e450d4a0d88de 0x1f8a50dc4970c22 0x18443134a1d874e) (w 0x288619d8a02943f 0x1314242861d0be5 0xf6c2be81fc9447 0x191c322861d0c3e)) (q (w 0x1f422bec9a7140a 0xca41b68a2582ae 0x8dc11781bf05ba 0xa6c3f681770afa) (w 0x264c2de87ee8afb 0x125c30886270aaa 0xecc1da857d0fe6 0x18141be860d0746)))) (q (q (q (w 0x283428885130a1e 0x117439d868f0f4a 0x1f8421c8397096e 0x13942e9457d88de) (w 0x189c227844d053e 0x1f9c24b86110c56 0x15f42fa85f70fe6 0x1cec34787a50e5e)) (q (w 0x117439e86850f2e 0x1f8421c8397096e 0x25bc3ed457d88de 0x1f642fc860d059a) (w 0x6ac30283970afa 0x13ca2beca0d0a1e 0x15f450e4993830a 0x134c49183548afb))) (q (q (w 0x247e48f84d2941b 0x51c0a580b50f89 0x1cec347874f09a6 0x125c425843908ba) (w 0x287621c845c8f8b 0xa94513c92706a9 0xa240a683051453 0x28ae41f884d01a6)) (q (w 0x1e9434786eb1405 0x28b41d3883a945b 0x155c27c8a2a945f 0x125c51786270aaa) (w 0x28c646d84d29457 0x28ce2e1820f0b79 0x160a51ac25b06ad 0x712519c5bd1466))))))) (q (q (q (q (q (q (w 0x250a51bc22f03ba 0x28e6144814d060a 0xb4416b883b1096 0x28ee0d58177038a) (w 0x3ec51ec46f10e1 0x1aae34686aa947f 0x15f451fc3a7147d 0x290e1da85bc9483)) (q (w 0xdc41b7832511f1 0xc541b54a4582ae 0x291e13881fd11f2 0x2862524c157148a) (w 0x8bc0e24a4b848a 0x1352527c177149b 0x55c5234a518846 0x20e40a68950948f))) (q (q (w 0x1a1438287f7148e 0x291e12288430f4e 0x15542ab8a431089 0x184424b8a470c4e) (w 0x155c2df88449487 0xcec5174a478aaa 0x1fdc522883912de 0xe5c5218a470c4e)) (q (w 0x144c28781ab02ee 0x17e442181bf092e 0xe9c51d48438c22 0xb5c41c896f145f) (w 0x14c0d583971086 0x135a421c5f9037e 0x1a142e187510832 0x189c51587a7108a)))) (q (q (q (w 0x5344b7833b1457 0x77441c8a470c22 0x183416882d703b6 0x6ac30283971086) (w 0x125c28885130a1e 0xcec2aa8a2a9087 0x20e427c814d12de 0x183416b81db03ba)) (q (w 0xe5c41f86110bee 0x144c28781ab0c0a 0x210e42184970a22 0x1eaa4ccc5f91331) (w 0x189c2298a2b925e 0x13e427e85550706 0x14c07d8a2e9487 0x28be28786050c1a))) (q (q (w 0x1cdc31585c9089d 0x1b9c343868b0f56 0x6fc5174a478dc6 0x7c41d38884945f) (w 0x1433c867b0da6 0x9c516834101ee 0xa9c184830102da 0x174421c843d054a)) (q (w 0x1ccc229844f06e6 0x34c3d586870dc6 0x1ff40ab836a945b 0xccc1d38a3b1096) (w 0x1b7c34786eb058e 0x6fc02984e9054e 0x10e422981ab0512 0x28ee24b80d3089e))))) (q (q (q (q (w 0x200444f82d71491 0x19e40024a49909a 0xddc52ac67b14a7 0x62c0f885d30da6) (w 0x3cc07b816d09ce 0x1b9c16382a70682 0x1a3c34586eb0f2a 0x292451d872f0e6e)) (q (w 0x34c0df81770512 0xc0418482fb1472 0x28b431385470c56 0x17dc30884970356) (w 0x18144cc8843145e 0x17dc52147958a1e 0x1a1c399844e9087 0x18ac15287ab0ba2))) (q (q (w 0x17dc27b4a2f948e 0x5dc52685be9473 0x276c4404a3b80a6 0x15542ab817d09f6) (w 0x1eac3738627054e 0x1a3c343868b0e76 0x113c39787330e6e 0x2202524c611092e)) (q (w 0x29362aa85571472 0x5f40c288431101 0x1a1c37182a71087 0x10e452686270f56) (w 0x292630884971492 0x27ee21c89fb089d 0xe0c51d8a491111 0x1cdc31384530aaa)))) (q (q (q (w 0x1b9c343868b0f56 0xa2442182a70dc6 0x1444289850f074e 0x125c308839713f6) (w 0x1b8e2e8844e8d17 0x210e3708731054e 0x28ee11b822f06d9 0x15f406987950d15)) (q (w 0xe9c414468b9482 0xe5c06989fb0d16 0x15f45208795092e 0x170c1f885828d17) (w 0x13a40ea4a498b7e 0x11342698627020e 0x1b0c397874f0f4a 0x27ec4ed873b0d1e))) (q (q (w 0x184441d8439096e 0x17dc40f883f074e 0x125c0d583970bf2 0x28ec17d862a903f) (w 0x1a3c0ab87a5038a 0x286c39d88390fee 0x20ec21c84b713b6 0x14c0bb8397074e)) (q (w 0x22223fbc611092e 0x25bc3e24839949a 0xedc1da8839096e 0x6ac1d383970766) (w 0x292411c82cd0a22 0x7140f981f9045e 0x1a2c40f860d0fee 0x15f452087950c0a)))))) (q (q (q (q (q (w 0x144c311805302ee 0x28d44144a578a1e 0x28d60a6896f0676 0x1f1642584b70f89) (w 0x134c25b8a351111 0xedc1da87c5029a 0x1a143828751074e 0x292452b86270f4e)) (q (w 0x7cc0fc8239045e 0x18443fb82cd038a 0x14c0d58177072e 0x183424b86230a26) (w 0x29043ca868b103e 0x295e28786050afa 0x51452cc4b70ff9 0x17cc3a880c309a6))) (q (q (w 0x1e9c26286210d0a 0x189c00c83d3029a 0xab40d085810f8a 0x13dc27e85c30aaa) (w 0xe8c1d983b7076a 0x188c263839706fa 0x8bc1d38611092e 0x7dc0fc8239046e)) (q (w 0x1fdc16681c503e6 0x1a2c40f860d14ae 0x5dc3028a410f2a 0x1444289850f00a6) (w 0xc1451741f98afa 0x1b5c3c242ad81a6 0x10642aa85c08d17 0x1eac3cac4d70c4e)))) (q (q (q (w 0x1ccc34286870ea2 0x1e52399c4970e62 0x1e5624b874f0f4a 0xd5a3e2c3e90c4d) (w 0x1e563818795048a 0x1b1a3fbc0c708a5 0x1a34366481f9172 0x1bd634686f48d9b)) (q (w 0xa5400c48b9858e 0x7f2520c2b9117e 0x4540964a57837e 0x2976069895694b7) (w 0x7c2346c68d0dd1 0x155431346e993d2 0x172c52382a493d3 0xab418280d314bf))) (q (q (w 0x298636981f0855b 0x298e3138a2b089d 0x1e9422785c90c4d 0x17445314a658e5e) (w 0x1c941e64a678b96 0x29ae1908a1494d3 0x7f2536c31303f9 0xb44520832b0632)) (q (w 0x2906484862e8657 0x1e9c22685c90c55 0x1e32537c6850e62 0x29c63aa878d8f1e) (w 0xaf2539c4d70b66 0x1a8a53ac9730bd6 0x2862370c6e10f52 0x23243624a7784b6))))) (q (q (q (q (w 0x29ee06982a694f3 0x17d432e82d70c19 0x306060829894fb 0x1ecc4e685cb1271) (w 0xd5a53fc68f0dd6 0x15ec27c4a818e0e 0x2a161c184509507 0x34c50188d70211)) (q (w 0x2a1e48c86a291af 0x2a2633a86730009 0x113a50ac2d11429 0x15f2545c6850e62) (w 0xe9c4468a8d81f6 0x1b263c786c8951f 0x24d43274a918d4e 0x172c4ed84070e86))) (q (q (w 0x61425a8a7b09aa 0x1c44392838b079a 0x19cc33c86750cf6 0x16402e80f5000a) (w 0x1cbc3a7810908a2 0x34c21c86a10dbe 0x24d62488495029a 0x27ea549c43913b5)) (q (w 0x286a54ac49701a6 0x28b43134a1b896e 0x22243088557145b 0x2204156884b0cca) (w 0x17e424b81ab1076 0x1dfa54bc0fb0bee 0x16942c9830b1266 0xb9c2a3822b080e)))) (q (q (q (w 0x189c460864f0412 0x1e943dc84d10c56 0x1cfc34786870e9e 0x12dc50d89db0e76) (w 0x125c28183970c22 0x5c453d477f8872 0x2a543bf417182da 0x20e4516477f872e)) (q (w 0x212c33286110766 0x144428781ab055a 0xe9c0fc877f092e 0x5dc53549338afa) (w 0x23543ca4a2d85a2 0x131c337833b139a 0x1e56425814d1096 0x1704342824512ed))) (q (q (w 0x113c2aa88390e62 0x18443ca85d114ce 0xed4516884b029a 0x14c0d5837d0766) (w 0x125c28885130a1e 0x1dfc499883b152e 0x15f41d38a8f03f2 0x96c16083569073)) (q (w 0x1ccc34288890e0a 0x172c2e8844f0e62 0x1e52398c14d092e 0x1cc642587310c22) (w 0x57c084805f0f8d 0x1a143518487028e 0x293431387a70ffa 0x199444486110766)))))))) (q (q (q (q (q (q (q (w 0x8e411b822f0e62 0x131c41c81c51052 0x143c02981ab02ee 0x1dfc24b85110a26) (w 0x15f41d38a8f03f2 0x5dc19581c48e63 0x52c12c89ce8657 0x1e560ab87fc8e67)) (q (w 0x1f1c399884b13a2 0xa5400c802f0162 0x5dc15c82b5050e 0x1cce11782390356) (w 0x1a143d3c7a71391 0x53441cc9c30e0a 0x1ccc17d83211096 0x14c1be83b5076e))) (q (q (w 0x19e407b8004876f 0xbfc0f886d30cf6 0x125c3d38733860e 0x1e9e442880b10ae) (w 0x1a1438287331385 0xb34425814d0f4e 0x8740df8829076e 0x31c06580d10656)) (q (w 0x221c499883b0e62 0x1dfc42b880b110a 0x15f4029837d152e 0x2a3c24b81f9074e) (w 0xe9c546884a83f3 0x18a195c1f90cba 0x1b3c00f86750d22 0x93c34281f11086)))) (q (q (q (w 0x3dc17e830304be 0x235c4a189cf0dda 0xcec14489c7139a 0x27ec40588851112) (w 0x144428781ab072e 0x34c0a686590bea 0x24d453b88aa876f 0x19d4388838b0d86)) (q (w 0x1b7c0b880050ce6 0x12541b980f501f2 0x53435081090042 0x10e4069872f08a2) (w 0x107445583cc8d0b 0x1c9434280630846 0x19e433a867b0d22 0x841b980050ce6))) (q (q (w 0x114426a80f501f2 0x1cbc3a7810902e2 0x1cec34786a10dbe 0xe5c21c84b713b6) (w 0x34c0a686590356 0x5c61db8491092a 0x297433d801f14a5 0x1a3c0f886df0da6)) (q (w 0x3dc17e8303049e 0x250c4e786eb01e6 0xcec14489cd11ae 0x19ce3cf86a4876f) (w 0xedc44446758e0e 0x5c442b880b110a 0x5c60a686590356 0x6ac1cb896f1075))))) (q (q (q (q (w 0xcac0d58a168cf3 0x1a1625b891e8cf7 0xaf402f817d03a1 0x5140aa811d0f8e) (w 0x288c36387fd0286 0x1c1c1d182870d0e 0x96c4a38239046e 0x285441481c5146a)) (q (w 0x19e433d8889065e 0x1964195814d02e2 0x131c302839706fa 0x144402981ab02ee) (w 0x15f41d381f90bea 0x17c0be89f482e3 0x1c1c3e382bd0d0e 0x51451a8155023a))) (q (q (w 0x19142f58a23090e 0xe5c1be832f134e 0x20a412d8887098e 0x26640e28239046e) (w 0x17d402981ab02ee 0xcac1db883a8657 0x215c40588850ffa 0xe8c28881ab01f6)) (q (w 0x143c30281f902e2 0xcae2be814d074e 0x22221dbc177146d 0xedc2e1851181f6) (w 0x15f428980530656 0x17d40b883b50c1a 0xe9c287860503f2 0xca40ab8a3a8657)))) (q (q (q (w 0x29f40e280fb0ffa 0x3ec42543b782ee 0x7e40b8832b076e 0x143c0298605074e) (w 0x1b8415341718afa 0x5c451f41f98212 0x33c08441718afa 0xede089812a8657)) (q (w 0x20a2287c0850165 0x44c0624513896e 0x18b6308862c8afb 0x5c233cc92309ad) (w 0x1d9c279417188f2 0x54c3fc467b8eb2 0x1a3e3da86c28d0f 0x19642e146a58dd6))) (q (q (w 0x1b4e08b812a8d8f 0x189a375ca270545 0x54c0a147258aae 0x164c0b9868a8e63) (w 0xa7c203822b0ba6 0x151c10485a50602 0x18ac268864f1182 0x1d3c3dc87990c4e)) (q (w 0x1ed43cf87590f4a 0x27ec39d873f0e86 0x125c30884391526 0xbdc17a85f28d17) (w 0x1a2e25b868a85ef 0x29b2051c2390145 0xc940fe4733863e 0x25642d6473b862a)))))) (q (q (q (q (q (w 0xfd427c473f8c9e 0x1dfe36681d28ecf 0x13b23ccc7b50ebd 0x18aa3d3c2a70b9e) (w 0x9ac39947f99456 0xada421c36f06d6 0x83c32185eb0416 0x1fe63fc844e91af)) (q (w 0x193a491c0990169 0x1e643d949338b0e 0x24d63cf87b88f33 0x181429084e10a35) (w 0x25664df8762928f 0x1dca4bbc5c70c4d 0x1d0e3a1850d0eb2 0x7d414981a5056d))) (q (q (w 0x26fe207859e934f 0x270e2c6858f12c5 0x141a465c8cb0b59 0x1d0c22e49c78b0e) (w 0x1e7c3b147438b0e 0x263e4c784ea8ec7 0x1eca49ac9350edd 0x9e447c47b3920e)) (q (w 0x1dc2483c36b06e2 0x1a3c3b547718f1e 0x19ee33d87368d1f 0xdba39bc78f0ec9) (w 0xc7c39988f9045e 0xdc413b88f88ecb 0x264121476b86d6 0x1ccc3b288f904d6)))) (q (q (q (w 0xae23b2c76b063e 0x129c32249d18bd6 0x285608a82f893eb 0x190a50bc5850a29) (w 0x8c44bf4a238ada 0x136026851a92ff 0xae415f829312fd 0x17bc15b42bf86e2)) (q (w 0x17bc15d4a278bb2 0x1a040024a2b8bb2 0x28b604980b48d03 0x28d630081a10575) (w 0x1c3251bc4dd0a11 0xbc098470d8e1e 0x155430786429477 0x1f0412e87ee947f))) (q (q (w 0x294e04d8416949b 0x1dba533c9350ca9 0xc5c0fe476f8f3e 0xe5c50b479f864e) (w 0x29ae2708514942f 0xe2c1e689f90e25 0xc7c13c837093f3 0x29f62f384fe94db)) (q (w 0xafc2f5854f0c85 0xafe191836b0572 0x2a3601782130349 0x2332470c41511c1) (w 0x13c05148cd8062 0x2a360ba8a8c8147 0xa620e3c177038d 0x154c310429982f2))))) (q (q (q (q (w 0x16862a885a08aa7 0x111a2cec5510b39 0xdec1ca437f86fe 0x7160bb81c4872b) (w 0x167a0e4c1770391 0x153c2bf44478aa2 0x16062a785808aff 0x6922a7c54f0b05)) (q (w 0x5d40d141a582ea 0x69e0ba81a68347 0x26ba0d4c1750351 0xbd406045838aa2) (w 0xbd60ba897e8183 0x23422a8c551137d 0x151c2b5459f81ca 0x15a62a385688ad7))) (q (q (w 0x6ea2b3c5470acd 0xdcc1c541bb82de 0xe761ba839c8717 0xe221cfc375073d) (w 0x15242c9438986e6 0x137e2a584de8b27 0x63a0c6c16d0319 0x1b44d6418f82da)) (q (w 0x234616489b48c43 0x235a4bfc5fb1505 0x9d44db432d865a 0x7ee0fd89a691af) (w 0x270a3b5c15f0ed5 0x57c3b249a78a92 0x1a0e2fc86828ecb 0x12280c16d0a01)))) (q (q (q (w 0x19dc002467f8cfe 0x1633e80048cef 0x7c2014c6890051 0x1b440f8467d8d9e) (w 0x1a2636c822c83e3 0xbb2116c6db0459 0x1be417646cf8dee 0x1b4639083cc85db)) (q (w 0xf3236cc7230799 0x1ca41e646db8e4e 0xf3639583cc8def 0x137a240c7470901) (w 0x1e5c2e944df8eba 0x174e3cd85d28df3 0x1b3a344c7b50d11 0x1ea424046cf8f52))) (q (q (w 0x1be63d486f88903 0xa234dc78f0d35 0x1e3c11640298f1e 0x1aa63ac86a8845b) (w 0xbb234ec70f0d39 0x1e8433e42ed8e1e 0x1b463d086d08cfb 0x7c233bc7a30ced)) (q (w 0x1e8c36c41f18f46 0x1aee3ce86ba8db3 0x1c6a387c79d0e25 0x1e0c00247138f3a) (w 0x1b6e3c186da800b 0x1ada349c74d0d25 0x1d3438a46b78e9a 0x1c6e3a6871c8e2b))))))) (q (q (q (q (q (q (w 0x1bda33fc74d0cfd 0x1c0434b46f78e9a 0x1ac638086b08d2f 0x6237fc7010dfd) (w 0xdec00c43d587aa 0x1c06432801886f7 0x621bec37d0031 0xf4400c43818702)) (q (w 0xf661ec801887a3 0x6238ec8250031 0x215400c472190c2 0x1c9e42480188e47) (w 0x62394c86f0031 0x216400c472b90d2 0x1d3643180188e8f 0x623acc7df0031))) (q (q (w 0x5c1ed401990ba 0x3600683da802f 0x302009c01307b5 0x205438040c182f2) (w 0xe060bd838087b7 0x1c720b9c17309bd 0x204439044df900a 0x1c7640487228e03)) (q (w 0x1ca2390c8070e4d 0x205c3954723903a 0x1ca640687468e4f 0x1d62395c8130e99) (w 0x203c00c47478faa 0xcb62ff832c8033 0x1e9a341c53b0d05 0x25c4151474d830a)))) (q (q (q (w 0xa2c3744759830a 0xa940c1875d851a 0x23243ac47838556 0x5c43647599302) (w 0x1e3e457800d0026 0x1e5e2bf82170c89 0x18840f4820b0351 0xaea3cdc1c10a62)) (q (w 0x258a3cec199052a 0x13bc2a3820507d2 0x1e5c32047a189da 0x7644f885b28f2f) (w 0x1e8e12e805f0846 0x1e9e372873709d9 0xa4c3d4c033056d 0x8c40fe81fb83f6))) (q (q (w 0xafc1b8836b065a 0x1ed63888388865b 0x1f7e3d8870d12a1 0x201e15a8a8d0261) (w 0x1f7e30887df0c4d 0x232446c897709d9 0x96c2ab87de9013 0x10ec4f347df829a)) (q (w 0x2a1c229480f887a 0x5f427748138212 0x113406385cd056a 0x8542bf481588a6) (w 0x24644648814902f 0x205e1fc8816902b 0x17943218645056e 0x12bc22f481d8bbe))))) (q (q (q (q (w 0x191c2f4848f09a2 0x20962d985550c86 0x260448c89a90549 0x191410789749093) (w 0x297c51748558c8e 0x6bc0da86e890b3 0xc8c2ff832c90bb 0xcc10a81a4865b)) (q (w 0x19142f582b70572 0x7ec15c48618c8e 0x9ac0fe41fb8526 0x3cc52a486384ee) (w 0x21a6199836690cb 0x2d411e808503f9 0x8f60e581fb016e 0x21be04980670159))) (q (q (w 0x13742c381b30a11 0x25d625989a292e3 0x25de20d841f0799 0x4144d1c2c503ad) (w 0x2f605e8110935b 0xaf42bf85eb0c91 0x4c45468085010e 0x16aa4dac5ff135f)) (q (w 0x16a432a49b78ab2 0x28da4e1c4cd137f 0xa4c50a49f18366 0xdb4431861f145f) (w 0x61c14786e894bf 0x1942541c1d5058e 0x135251fc5ab147e 0xc3a543c5b10c9a)))) (q (q (q (w 0x113a187c67d0df6 0x106c20f8a8f901e 0x17402c8107099e 0x151c2a485ac952b) (w 0x5bc0b681d2952f 0xa5430e82f882db 0x21b43c781fd0226 0x214049809b0132)) (q (w 0x2dc05a8083010e 0x27f20b7c8af1036 0x27f630e84c10886 0x2a66214842f0f1d) (w 0x31254dc05702de 0x3740898295088a 0x2a7e033886c953b 0x5be20c816f00de))) (q (q (w 0x1b5c26884910799 0x156c2ac85890c9a 0x2a740b785b30b62 0x1b2c4f787570f16) (w 0x228c40187cf135a 0xcfc40c88ad10d6 0x52c0a383330682 0x218c3e746cb86c6)) (q (w 0xd9c4d6c81b115e 0x51c0a586cb03f6 0x1b2e19985ff0396 0x218a550c6cd1345) (w 0x5ba551c36303f6 0x200c199816f953a 0x1d6c3c98a86954b 0x2a844fe8a9a950f)))))) (q (q (q (q (q (w 0x200c1998aa5150e 0xd8c0fd89ac9537 0x17fc0e580a51536 0x108c5508a86814b) (w 0x57c052436380be 0x1b2c40183630f9e 0x2a544d140a590f6 0x2314081844e8d97)) (q (w 0x279a266c4cf099a 0x15aa4d1c1870ab2 0x2a7a4f3c6f70ef6 0xd6c47c823d117a) (w 0x22bc551841902de 0x2a740e585ff1036 0x124421d844e82df 0xc4430c82ed0222))) (q (q (w 0x1437e86d50d5e 0x40c07982c30cfe 0x6040c381b1035a 0x188c14d81d903ae) (w 0x3cc2c489a2800b 0x1e344ba85b30b62 0x6c4397873511ce 0x4140ec81d7000a)) (q (w 0x21ac4568819069a 0x6c4407844c8223 0x7640eb818709d2 0x1640838a8e847b) (w 0x194c265823d00ba 0x162c1e686d70c32 0x25d42ad85590b12 0x1e4c3df85b30b62)))) (q (q (q (w 0x51c0b781110e72 0x200c43588ad1032 0x41e451814b0f9e 0x186414780bd0d9d) (w 0x1ac437f86d70622 0x15642c4858b079a 0x13342d985b10ab6 0x2464473878b12ea)) (q (w 0x41c36286c313de 0x2064456886b1146 0x2f61a686230536 0x34406580f70d01) (w 0x16434041078212 0x3cc083816f80ba 0x125425c83cc820f 0x8f64bb84d709aa))) (q (q (w 0x243426942c3820e 0x1244259897505db 0x15642c483cc8623 0x1e34357c5b30b62) (w 0x41c16189770eaa 0x6c407986808587 0x5bc0ec81d7030e 0x8f4364816f81e6)) (q (w 0xb0c35386730ea6 0x21ac45186b18622 0x21ec05e8819115a 0x1132052c88b014a) (w 0x12cc26940bd8922 0x123c4cf46cf8922 0x1b3408280049347 0x21ac4568819069a))))) (q (q (q (q (w 0x181c1d38824800b 0xccc51f85871152 0x13343df87930eb6 0xccc2ff80050f7e) (w 0x52c3e7880314be 0x1640d88af028e 0x4440b7897512ed 0x1ce439786cd11ce)) (q (w 0x1f3c52f8333000a 0x206c0a3814b1006 0x21ac45788ad1032 0x4461fc857e800b) (w 0x9ac30f88550c86 0x57c54d89ad04ee 0x168c1b188030f9e 0x14457881b0bfe))) (q (q (w 0x206400286b11146 0x16451886b115a 0x246447388c5089d 0xd8e26987510e9e) (w 0x21ec05280051115 0x31c0be82bc800b 0x1c1c33982c2814b 0x206419d83570622)) (q (w 0x534451886b115a 0x1b3c11e42c390a6 0x42405281d8847b 0xb0a1fcc9ef0ce6) (w 0x1aba002c87b000a 0xb0e0b7897512ee 0x1e3a357c20b0349 0x222a358c4c30982)))) (q (q (q (w 0x271a002c00508c2 0xcbc002482589ba 0x271e2e582c6800b 0x162430c849512c5) (w 0x25d432a865309a2 0x20c03780b6947f 0x28b60338a2c94bf 0x1bc0068429016d)) (q (w 0x12ac4da406f8106 0x2b24dac0eb00de 0xe1c4074a87810a 0x3dc2278453070a) (w 0x2a5620f84d6951f 0x1f0a432c0f710c9 0x2d23e1c16502ae 0x21b403380931532))) (q (q (w 0x27f454e88af136a 0x168c0e5880302be 0xc8c12e87cf048a 0x1a824dac25b10a6) (w 0x26d44454a9991ce 0x40c5474005800a 0x92c51f84cb0972 0x135a4dac9c304aa)) (q (w 0x1bec18549c3892e 0x2a3e175867d147f 0x20262ab84971011 0x5b60b686cb0999) (w 0x1aac11ec1070479 0x153454744cd8eae 0x189a365c62f0c4e 0x18543154a8f8a9a))))))))) (q (q (q (q (q (q (q (q (w 0x16ac32689b49537 0x239c43588ad09a2 0x1e343d5892f0f4a 0x1b2c3d787570f5a) (w 0x155c12a824b1032 0x22d4451849704b6 0x21b24dac29b000a 0x26d254fca5f145a)) (q (w 0x1f3c1228a9f0832 0x200c54e814704ba 0x2a7454f49b59116 0x135c20c81651006) (w 0x214c12e87cf048a 0x2a8645a849704b6 0x2a843a888d90d95 0x206414d8497136a))) (q (q (w 0x22d445185571116 0x954125825b000a 0x26d6230887a8d97 0x287a365c88b0d96) (w 0x5b42d94aa18aae 0x1b34473892f0f1a 0x1ec43d287ab0f5a 0x155c43588ad1542)) (q (w 0x2024351810682db 0x22b430989771032 0x604185480990d6 0xbac14d834d1012) (w 0x184c4bb86ff0c5e 0x5b453988ad0c4e 0x214a37fc86b0aae 0x1bfe45a86ff0fbe)))) (q (q (q (w 0x21ac45688190479 0x1ec43d786ab0eae 0x26d445a816d0dfe 0x1b2c00288a31116) (w 0x1b2e24b89b482db 0x1444588b502da 0x8841118650800b 0xddc1b9844c82db)) (q (w 0x16402181d48dff 0x1ddc2b447df8d9a 0x752368c5470da2 0x271c0b6480982fa) (w 0x1b724e3c221043e 0x13ca131c2630cfa 0xcfc1634aa5804a 0x2aa61028568954f))) (q (q (w 0x13b2553c28f154d 0x151c5474aab8a96 0x158c1c28760951f 0x2a6e17f8a9a955b) (w 0x28da557c0450a15 0x422111c223043e 0x203a558c05d01a2 0x1bfc2278453070a)) (q (w 0x2abe0218aae8dff 0x1092552c1871549 0x127a559c3cb0792 0x1b6c52a87490196) (w 0x15d447c449f94d2 0x2aa436b877c956b 0x15243274ab78a8e 0x18643294ab98a9a))))) (q (q (q (q (w 0x13aa55ec3371577 0x17fc53a4abf87d6 0x2b061d3851494eb 0x193a561c4350789) (w 0x2b1625c84d5080e 0xd52555c5471555 0xdc1bd4ac7866e 0x2b2e2ba81a49593)) (q (w 0x1643ef80a50211 0x8c0ea40a58d56 0x2fe05f844e8fbf 0x4c3804acd8196) (w 0x762567c00d002e 0xe52548c1091522 0x46a568c3c507ee 0x5d4564411b82ae))) (q (q (w 0xf7c1f187609593 0x2b4e25c86528ec3 0x105a56ac6190ca1 0x26c2158595075a) (w 0x5c1be442b8986 0x1bdc3bd856695af 0x1e163c2859295b3 0x2b6e31385550b89)) (q (w 0x171256ec3070dd1 0x2b1a55ac36d156a 0x94436a4ac785fe 0x12a44464adf848e) (w 0x34009872895c3 0x2a7a571c887002e 0x2b9e54e8ae582aa 0x24245634ae99006)))) (q (q (q (w 0x2a9401449099536 0xf7c1f2818700ba 0x3cc07b84d714aa 0x1eb43d787630eae) (w 0x258c2b186270f56 0xf96123825114c2 0x189c0b785630799 0x1c1438388d913de)) (q (w 0x12e425983e506ae 0x5be484833b0c22 0x1b2c0b782ed1271 0x21ac45688190c22) (w 0xf96429888b1146 0xc3a3b1cabd12c5 0x91c12889390c32 0x19d408447ad86aa))) (q (q (w 0x2426251878e8ceb 0x10d45744aa58956 0x2af612282590f9e 0x2b9a574c61f0c91) (w 0x9643e78ae7886a 0x1c1c1ab8aeb848a 0x12541e681070ce6 0x2bb643588ad1032)) (q (w 0x41c26b87610799 0x1c1c38586730eae 0x2bb457583570e0a 0x12cc401846110f6) (w 0x21ac45688190972 0x22c2575c8530676 0x101c1e64abd957a 0x19cc3ab810709aa)))))) (q (q (q (q (q (w 0xd5c49f87070e16 0x22b440c8495157a 0x118443d831110d6 0x1eb41ab44078676) (w 0x1d6c3a7870d11ce 0xcec575840709a6 0x228c45688190536 0x222c00288b107ca)) (q (w 0x299c4f843e590a6 0x13bc53c81d4880f 0x7523d6c4dd0366 0x25642754a798d1e) (w 0x2b9a275c3df0c4e 0x22c402f87cf0506 0x2af657388b092b3 0x11841e6810710f5))) (q (q (w 0x1aac46c86270ac6 0x22b440c875b0ea2 0x3444094ae790d6 0x118452a887b070e) (w 0x21ac40c80f301ee 0x2bae43588ad14d2 0x10843e782831579 0x22c457384d715d6)) (q (w 0x13aa55ec6cb0c22 0x29e428544eb8ac6 0x3dc340839d030e 0x29e60d984dd01e6) (w 0x105a55ecabd1115 0x166405083a1084e 0x187c30e81fd0f1e 0x191c32285730aea)))) (q (q (q (w 0x19ea573c8af1036 0xaf4226855502fa 0x17a42f884370c86 0x27f43c783a108be) (w 0xf741c28813018e 0x12e4230887b15d6 0x1984573848f0966 0x22c425788030646)) (q (w 0xf343898a788cf7 0x19345414a7994d2 0x7544f889c70402 0x1b344d088e707f2) (w 0x1d6c3a787530dea 0x3dc07981b309ae 0xa0c0af836c87f3 0x29e41fc84210f9e))) (q (q (w 0x190c454857511f2 0x19ec2ef85e50c0e 0xc8c3308ae7091e 0x206c55e88b511e6) (w 0x21ac45788ad1032 0x22c425984b9095e 0x2b9a1fcc8031116 0x22d447983230cc2)) (q (w 0x2ad2326c48f0d96 0x1984141843502be 0x200c4ac83f88cf7 0xf94002888b1146) (w 0x27c4204850a87f3 0x1b523a9c1b309ba 0x19fc2b2833f0682 0x3cc4acc6270ca6))))) (q (q (q (q (w 0x1d443a788d911ce 0x22d430886cb09a6 0x21ac45688190cc2 0x2ad62c2864e9507) (w 0x1d4c285871f0739 0x1d3c35589a1020e 0x2af60d984dd0eb6 0x134c573c6cb1169)) (q (w 0x1b2c2694aeb8cc2 0x3dc5588a8295db 0x2a0e575875b0d56 0x3dc0798ab112b1) (w 0x1d3c35588d911ce 0x1b2c576875b0ea2 0x21ac45688190c22 0x145411d81fc92b3))) (q (q (w 0x15d42f3861f0a36 0x1e3a576c6470c8a 0x12ac28a8aef8b2a 0x181c22f85ed0886) (w 0x15cc2ca890895e3 0x2bb2484c5c50b86 0x181c29483a715e2 0x2bc619188af1036)) (q (w 0x134c579c0f71579 0x2bc445488030c9a 0x2a0c4ac88b511e6 0x21ac40c846110f6) (w 0x1445188b11116 0x1b52326c3f907ca 0x163c1ce833f0e36 0x1d4c28586530aca)))) (q (q (q (w 0x2684473862713e2 0x1d3c30886cb11b2 0x198457588b50ea2 0x137444588ad1032) (w 0x10b43c745658366 0x1ac4401442d884e 0x7f430f86430ae6 0x10b4484827904da)) (q (w 0x23cc1918aed0906 0x21ec5418959116a 0x181c29483a708c2 0x1592365c8af1036) (w 0x29455e456581ee 0x17ac24784d30eb6 0xc8c2b986430c8e 0x21ec4ac88b511e6))) (q (q (w 0x200c358856508c2 0x21ac40c86cb1152 0xf941fc864d1146 0x29644580051162) (w 0x2a741418435153d 0x52c42988030f9e 0x22c40528147029a 0x7ea002c0051116)) (q (w 0x274c4e440a585e2 0xf9630f864285e3 0x5bc176c2ed1181 0x134a0b7c4970676) (w 0x165c28e43f9880a 0x193633a83568acb 0x7f418d85750c85 0x19d63088a308637))))))) (q (q (q (q (q (q (w 0x1dd2365c0131591 0x12cc37b471b8dea 0x12cc53449098972 0xe8c28e49598972) (w 0x10ec05e49d38b2a 0x25564aa86c2817b 0x2612518c7bf0ca9 0x1cca541c659065e)) (q (w 0x1dac3b28843047e 0x125c269476582be 0x2a7e21084d69087 0x29e455e8aeb892a) (w 0x134c25c84b301ee 0x9b40fe4a7995e6 0x5d415b427984f2 0x5941b84abd82f2))) (q (q (w 0x117c2f6851a95e3 0x205417d8a6e95e7 0x2bde1908abc95eb 0x2b5e1d083a915ad) (w 0xc1c2af8a4106b1 0x2be608b81269483 0x146c28a823b0389 0x2a063398a8095f7)) (q (w 0x113a53cc49714f1 0xae257ec4d31236 0x11a400247a98f52 0x2436486864e95ff) (w 0x13343b94b0189a6 0x26405944cd8eea 0x1dbc3834b0384de 0x28f40a6816e960b)))) (q (q (q (w 0x221442b880b000a 0x2bfc440888d1096 0x41c1228a8082df 0x109c2cc83cd0d8e) (w 0x15d457181fd0802 0x25cc323861f0c3a 0x124419d8a83065e 0x123c2378871092a)) (q (w 0x215c405880d110e 0x41e32c814d110a 0xa4c57185990635 0x29d415e86330946) (w 0xcbc2b9880d110e 0x37451687288637 0x55452f81a50636 0x17143638575086a))) (q (q (w 0x91412c87c7086a 0x1ff432c85f90396 0x2bfc425800502de 0x29543b089588637) (w 0x2ac407b84d309ae 0x1c2c339875701e6 0xc6c1ab87050e0e 0x41c23788710676)) (q (w 0x221442b880b000a 0x2bfc425814d1102 0x1e34161410782de 0x1c1c38488e713de) (w 0x96c19d83570e06 0x215c40581071112 0x212c0a68881110a 0x2c141ab410795fe))))) (q (q (q (q (w 0x220c12d833b12e2 0x41c29f852d1112 0x2204002884b029a 0x29e4438410795fe) (w 0x1f1c02f814b08de 0x181444187fd0eca 0x203444385f90c1a 0x220444288571016)) (q (w 0x1408382cd15fe 0x1408386650a7e 0xb0e3b287c682df 0x190c3d48acb056d) (w 0x183218dc5df0bca 0x2234191831b0a7e 0x17e40e5866502de 0x1408382cd15fe))) (q (q (w 0x52c16187fc82df 0x1c2624b8a3c8587 0x1d5c237823d10e1 0x189c3d887af0d56) (w 0x221442b880b0e12 0x222400286110aae 0x8f657f888102de 0x1ca2384c40b088d)) (q (w 0x22f404288eb10de 0xc84551836711f2 0x51c0a587fd0f8e 0x221c2fc81cb047a) (w 0x1408382cd101a 0x221c161476195fe 0x1d8411e82c3901a 0x1408382cd15fe)))) (q (q (q (w 0x21c42668970847b 0x1834296846f1106 0x1974191881d0586 0x5bc444823d111a) (w 0x22144408107059a 0x17e457f880b10ae 0x11c1ce4005800a 0xe2c38a877a808f)) (q (w 0xfe426b41078ace 0xce40db82c682df 0xb0e4328a60847b 0xfe61c380d108a5) (w 0x23b2266c5850a11 0x1eda3b0c5870c22 0x7dc1a5486f8df2 0x49405743498692))) (q (q (w 0xafe2ff82be824b 0x19021a5c37f0be5 0x1e342d548eb8ada 0x136025804c93df) (w 0x29ca53cc0990275 0xc6c40e4a738846 0x2a8e51584fc8637 0x1c4654487110715)) (q (w 0x258a565c57b0c91 0x194c204858b0c32 0x234c473845d0caa 0x15c40cf84f895ff) (w 0x2c16302860c8ae3 0x5c628a81710a2d 0x1832583c4e109f1 0x138451c4b098a66)))))) (q (q (q (q (q (w 0x2c362aa8b0b8a42 0x2912584c6591611 0x16b218ac31510c6 0x28242694b0f848a) (w 0x148427081709413 0x14843064b118c0a 0x23d45844b138c0a 0xdc247ac5f70ada)) (q (w 0x1daa58ac16510c6 0x218c1b34315862a 0x24d4328476b82be 0x28d60758a34926b) (w 0x254a58bc4dd09d9 0xbcc17a49538592 0x17ca179c37106d6 0xa9258cc5f709c2))) (q (q (w 0x24642264b1b8512 0xae414a8ac8963b 0x2c42564c459056a 0x261c1524b1f8b0a) (w 0x2c8e1d185149643 0x2b02592c0a10285 0x18043ce4b278c0e 0x2ca610a81a28f3b)) (q (w 0xad2595c3290c8d 0x12fc59242f385e6 0x2cb61938642964b 0x1da2597c68d0549) (w 0x26fc26a477f8efe 0x1c343a787bd06ae 0x12dc3a288d3141e 0x1a343b449bf9526)))) (q (q (q (w 0xb4e16982b89663 0xd5a599c2cd0571 0x17e41694b3584b2 0x2cde14081e685a7) (w 0x14540e18411088d 0x15b427c4b398a36 0xabe15784f89677 0x25ba599c5f91665)) (q (w 0x12dc49d496f8366 0x2cfe47c8366967b 0x23aa4c1c5e91305 0x27c0a148eb8bf6) (w 0x136621984d89683 0x16021f2c56d07c9 0x138427e4b438432 0x288e2fd8a22968b))) (q (q (w 0xd4a590cb2108a1 0x17a43204b478676 0x181c1d3851c9693 0x2d3610b85809697) (w 0x215c07d84790fb9 0x184453147dd88d2 0x1e342d74b4f81a6 0x28c637a8a308b5f)) (q (w 0x2da5a8c90f0ca9 0x2d562188b53810e 0x2d5e2fc82cd0c19 0x2d662e2840b0b7d) (w 0x16fa3eec7dd10d5 0x3940954b5b8b32 0x7040f44b5d82c6 0x2c262fb8b0896bf))))) (q (q (q (q (w 0x17b427e8b2909ed 0x19643064b298bb6 0x2d8e2938b618bea 0x68a5b2c3bf0219) (w 0x46417c4b678426 0x2da618283548233 0x4c00680170e39 0x132c4f2487790ee)) (q (w 0xcec30889431396 0x272e11a84469287 0x2dae0cc8293056d 0x25325b6c3991525) (w 0x115c1ca494d84ca 0xd044b14457806a 0x184446f4b6f867e 0xdc0d148df892e))) (q (q (w 0x13e451c8211006f 0x15b44ae86410bce 0x10a45294b718cb2 0x125c3088b0094a7) (w 0xca4330864696e7 0x7f45028ae896eb 0x33406a868095d3 0x2de624b8a6e96ef)) (q (w 0x3400980170e8d 0x1d741524b7b8fda 0x2df6184862a8ebb 0x190a5bfc0790219) (w 0x2e062ec85e70652 0x2e0e36a80ff0cfd 0x202a5c2c403073d 0x964326480b81f6)))) (q (q (q (w 0x484058464d80be 0x184c48840b1816a 0x2e1e2ed80c48243 0x1e025c4c55509d9) (w 0x5941b347818e26 0x2e3602f81089717 0x202a15fc0e5057d 0x11e43e9480b88d2)) (q (w 0x67c4bf47d39016 0x2e3e0ae836a9017 0x2b023e9c7d31031 0x299c284481989c2) (w 0x2b06377865094cf 0x290a5c8c5e908bd 0x12dc4994b93818e 0x12dc3274b958c22))) (q (q (w 0x125c4724b978c22 0x15960df856491cb 0x2daa59fc15d167d 0x2e6616486010626) (w 0x15fa4cfc2fb133d 0x4325cdc3fd0432 0x15b43244b9d80fa 0xc41fb83950bf6)) (q (w 0xe0c226848f0262 0x125454a40318892 0x2e7e25b84d0952b 0x11625d0c4a90c89) (w 0xb545c74ba38bd2 0x2e961338922971f 0x16ca5d3c6170df1 0x15fa5d4c3eb07c2)))))))) (q (q (q (q (q (q (q (w 0x5341ac4bab841e 0x2ebe4c3844e975b 0x21624a1c3051285 0x102c2d04bb1892e) (w 0x2612205c5bf0b8a 0x154c2f94bb38652 0x154e17b80c1022e 0x2d0a0b9c37902e5)) (q (w 0xfcc22b437987fa 0x2d0e3308bb288af 0xf920b8c60502e1 0x181458c43e58bf6) (w 0x23d632c88f49633 0x2daa5aec32116b9 0x14ac2b24b6b8c02 0x2ab624d8aac8acb))) (q (q (w 0x20723cdc0070f35 0x151c4f3481d8baa 0x13ae1f084ea93cf 0x218218dc5d50635) (w 0x180c56448618bfe 0x2b262fb8b708c07 0x2902326c1490c99 0x178428e4a4184ae)) (q (w 0x1b43cd45198a32 0x1e6e2998ac88a3b 0x2b2641a807b0f9d 0x2dc641a806d10d9) (w 0xfde1f983f70259 0x2ece24884950799 0x1b2a503c4dd140d 0x2e6c09846cb802e)))) (q (q (q (w 0x2abc3744bb58c8e 0xa8c11082e70176 0x1a3450181d3054e 0x6cc14486f50d9a) (w 0x80c15142218fa6 0x1b34346822103a6 0x74a110c1b30512 0x6cc111822b12aa)) (q (w 0x2ec33f422393e2 0xa9c2778025155e 0xa2436289811192 0x1f4c0c284dd0fba) (w 0x1a3449682208dd3 0x174a110c7dd0512 0x19fc1c48613087a 0x841f485a71552))) (q (q (w 0x1da427784ed0f42 0x7540e980410442 0x19f438a87770dd2 0x142c3a987dd0daa) (w 0xa2411184dd0366 0x1f4c4f88549030a 0x186c21f85d28447 0xe2440785d2887f)) (q (w 0x29a4368870f0c2a 0x1ed21c4c7d307d2 0x10fc2e98a890876 0x81411183890c36) (w 0x13bc27683e90b4e 0x1d4c3ee82210ed2 0x1040e989f10a92 0x13740d9850b03aa))))) (q (q (q (q (w 0x62c15340418fa6 0x6d402c81d48443 0x10fe3e987108713 0x11e4285c0fb0fb5) (w 0x187425189728b4f 0x18562a08b608ba7 0x3ec368c4691095 0x1c3e1fa86468dd3)) (q (w 0x1c461538b3109dd 0xba617382e9058d 0x2b3a3a9ca010a11 0x124c22647a1913e) (w 0x1a0421f87b5879a 0x1f14226489f8fa6 0x126e46c89190936 0x1134315802515b9))) (q (q (w 0x1f4c46c8919089e 0x2a2434f80d6925b 0xb3c5ce40d78fa6 0x250e144894292ab) (w 0x3ec07e80ff01ad 0x87c11385b093e3 0x2aa6464874c9403 0x16ac2d8820513cd)) (q (w 0x2abe487893293cf 0x13b41f4855b12c5 0x193a567c7d309de 0xe7a56ec6170976) (w 0xa2c3254b318e3e 0x13541f084d296c3 0x269e3e989a687c3 0x21723c1c7d30f05)))) (q (q (q (w 0x1f4c544485d8fa6 0x19de3e986769513 0x1a02407c7d3101d 0x1f4c52a46818fa6) (w 0x19fe3e9867e94ab 0x1b5a36ac7d30da9 0x1f4c53046d78fa6 0x19f63e9867c94c3)) (q (w 0x1bfa0f8c7d303e1 0x1f4c3b146ff8fa6 0x258e3e989628ec7 0x98a56fc7d315bd) (w 0x1f4c18742638fa6 0x127e3e9849e861f 0x219255bc7d3156d 0x1f4c16148658fa6))) (q (q (w 0x2bfe3e98afe8587 0x1d725b7c7d316dd 0x1f4c5bb475d8fa6 0x1f4e3e98b8296ef) (w 0x2e0e2c4858d114d 0x2ede33f86c10375 0x1b5240cc5231031 0x34c5144bb98cfe)) (q (w 0x22040c288289777 0x2efe2d085c0977b 0x18c348ca890d21 0x63433f86bc80c7) (w 0x2f0e25e86549783 0x2bf25e2c4b706c5 0x625e3c4b10922 0x225400b800d0026)))))) (q (q (q (q (q (w 0x1be414f80d6912b 0x9427280bb008a 0x1134315862708ba 0x246446c89e1089e) (w 0x18445cb87b70f72 0x139625b84390fba 0x100c5e4c6810799 0x941c280bb008a)) (q (w 0x113c226845d09a2 0x1ef448c89e10eae 0x12dc21c87b70f72 0x12ac2518b7a9797) (w 0xd6419a8ade979b 0x23dc4b44bcf86aa 0x280a47bc34d0fae 0x6dc2c783411582))) (q (q (w 0x4bc09a813092d3 0x1c3e1f9870e826b 0xa24560c185054d 0x1d43a34bd19252) (w 0x86410b813097a7 0x295e0bb8a5697ab 0xa8c15280231781 0xa8615084f29783)) (q (w 0x29a2279c0bb01ad 0xbe225ac4b50962 0x1c4c1cf42f98bde 0xebc22f4bd794d2) (w 0x2f660d98a02875f 0x13da5edc61111c5 0x157c4b14bdd8a6a 0x1e464ec879097bf)))) (q (q (q (w 0xa8c19f82090445 0x23544c0828917b2 0x232427686c31342 0x88e26e81850d8a) (w 0x74a3bfc77f09d9 0x2f860c281b30446 0x2f8e4fc80270555 0x75a5f2c3970a31)) (q (w 0x1a045984be780be 0x13e401b84f69663 0x2fae071810c97d3 0x2fb6226802513e1) (w 0x2fbe47389a5058d 0x13b25f8c48f0899 0x221a5f9c2070412 0x11e43f680fb08d2))) (q (q (w 0xbf418186d68fdb 0x1fb63f688ae910f 0xb0a457c92706a5 0xa3442e49278442) (w 0x125c1564bf58516 0x1863488060855b 0x189a348c14d06ad 0xb1a249c6130926)) (q (w 0x179415b4bf78366 0x1a3c51b4bf98baa 0x6cc4a1468f9432 0x2ff60d58a2097f7) (w 0x258a5ffc33b0ca9 0x24ca600c55b0ab2 0x275c0ec49e393c6 0x300e38d850c93af))))) (q (q (q (q (w 0x193a602c28f058d 0x1dda603c4b90b1a 0xe1c2774c098cfa 0x181c40c4c0b830e) (w 0x14360d9850c9033 0x101620285890b61 0x2952606c6d712ed 0x2b52607ca610362)) (q (w 0x16a44b18c11867e 0x3d407c86808b53 0x305620d89629827 0x135260bc6111265) (w 0x5345b44c1992ee 0x1b6c3a4849c96d3 0x1afa3a4c3e70db7 0x1b520f8c1bb03e2))) (q (q (w 0x126a60dc33d066e 0x129c5954c1d8872 0x3944aa4b2b8cc6 0x30862e38508983f) (w 0xc32611c5871266 0x2faa612c67d0df6 0x126454f4c2780e2 0x3f407f8a54953f)) (q (w 0x2cd60a78b349853 0x1b52615c0d514a9 0x3fc3404c2d8302 0x30c621f844c985f) (w 0x2afe1c28abf0899 0x1c5e38b838b0f69 0x1d2c24e83cb073d 0x127607c8c130e3e)))) (q (q (q (w 0x2cc23a5cb8508b9 0x304c5d947b58fba 0x30d60d5851a9867 0x30de324860f0c9d) (w 0x75a61cc373087d 0xcec3284c3b84b6 0x30fe1f3843e987b 0x4ea620c021087d)) (q (w 0x141432a4c43822a 0xc0c0c482aa988b 0x31261a889a4988f 0xb2c0728321100d) (w 0x6cc4f9843e900f 0x6bc4b149f39882 0xbac4884c4b8732 0x201e0b18806989b))) (q (q (w 0x1f7a627c6811765 0x8c0ec47df803a 0x152c4884c51803a 0x10242d54c538a9a) (w 0x9245304c558806 0x5fc18182aa98af 0x102430b83cc98b3 0x255a62dc6550ca6)) (q (w 0x1f7427949578306 0x2aea62ec04509e7 0x5fc2804abb867e 0x152280c1850512) (w 0xb9c3294c5f8126 0x80c0e94c618c32 0x318e19d82c5061a 0x1f9a632c40309a9))))))) (q (q (q (q (q (q (w 0xfac2b54c6788ee 0x94e1298c5687d7 0x13ea2b5c4a7111d 0x75262bc56d0a6a) (w 0x2984129821f00c2 0x74c634c7dd14aa 0x2442635c7dd10ba 0x114230dca610c36)) (q (w 0x24261fc44f187e 0xba463442298452 0xb141a942038406 0x31b616582b498d3) (w 0x31be021803d03a9 0x1b6a0acc15909b1 0xbc5b344d99752 0x101423f84d896cf))) (q (q (w 0xa7614e8910880b 0x286223fc20f06cd 0x27e2101c1850406 0x13da26cc0250fba) (w 0x147c27b4a198bce 0x31c62bd81a29753 0x7f25d4c4e11751 0x1fb447c41fd8fda)) (q (w 0x29163f68a4491f3 0x2922341c7ed0d05 0x1fb45024a498fda 0x27ae3f689ea940b) (w 0x1cea399c7ed0e65 0x1fb4519473b8fda 0x241e3f689069467 0x1e7a17ac7ed05e9)))) (q (q (q (w 0x1fb4006479f8fda 0xcb63f6832c801b 0x218a42ac7ed10a9 0x1fb400948638fda) (w 0x5e3f680168027 0x2bb233dc7ed0cf5 0x1fb40374aed8fda 0x1d963f6876480df)) (q (w 0x2b5a13cc7ed04f1 0x1fb43b54ad78fda 0xbce3f682f28ed7 0x2c5218ac7ed0629) (w 0x1fb44a64b158fda 0x2ba63f68ae8929b 0x1b2a59fc7ed167d 0x1fb452b46cb8fda))) (q (q (w 0x73c55382528fdb 0x94e3ee8a5500c2 0x313206bc7dd01ad 0x8242b34a57851e) (w 0x167e300859e954f 0x31363348321120d 0xcb251fc67d147d 0x19fc6164c73957a)) (q (w 0x31d63008aa2985b 0x31de47c894d06cd 0x31e6006801709bd 0xb5459f819503d9) (w 0x252e2ea894a98f7 0x31d263ec3050c5d 0x2a8a63ac1990a7a 0x14945a24aa38a7a))))) (q (q (q (q (w 0x2f0410083528a4b 0xc0c36a42018546 0x34c41e4b4585fa 0x15b427d483d8fca) (w 0x5d415d4c7f8a6e 0x15ec321417982f2 0x1fbc06988449903 0x20fc06987e6908b)) (q (w 0x10a41d188c6907f 0x18040cc85249907 0x9a413a81fc8a4b 0x1a1e0b18686990b) (w 0x214643c11503f9 0x322650281310256 0x2852645c42309a1 0x54c60f4c8d8bba))) (q (q (w 0x4c41338a04983f 0x323e2178087016e 0xf12551c1991545 0x3ac3a34c9187e2) (w 0x1b41e24c9381ba 0x325e0138c3e992b 0x62618181890545 0x2f065e082fd0da9)) (q (w 0x2f2263cc01318f1 0x100c1e64c99870e 0x135436783e11826 0xdd425b810301a2) (w 0x100e263847a87c3 0x4fa23dc11518ed 0x31de23d8c1391f2 0x27b627c82fb13d9)))) (q (q (q (w 0x17fc19189d112d9 0x14f44a681ec93a3 0x7f24a6c1991732 0x9c447c4b998c3e) (w 0x2e3e5c783711937 0x1a020ddc2270375 0x27b264ec0cb01a2 0x27b630082b51456)) (q (w 0x2afa64fc58b0ca1 0x3286464891909ba 0xe6449986170db5 0x2dc10981a89947) (w 0x5b41a94ca594be 0x32a62c585ac994f 0x19520c6c2070319 0x316a0ddca030376))) (q (q (w 0x1a0452a8a610682 0xf9c6308027040e 0xa2422882a7054a 0x99439d4cab8fba) (w 0x15462a88516995b 0x16c2657c3830789 0xf8422e4a7194e2 0xf8621c8a0f0eae)) (q (w 0x27d2658c54503c9 0x14bc5824cb38cb6 0x32de0ca897e996b 0x145a1fbc3f70729) (w 0x3ec3f84cb98b2e 0x7b265ec4771977 0xae265fc54304d2 0xa5406e8113170e)))))) (q (q (q (q (q (w 0x9a40de81ea970f 0x1b6e1c286da9983 0x307e4018c1f1975 0x1f3a661c14b0f9d) (w 0x14dc27c4cc5816a 0x15ec0fe4cc78ada 0x332e4bf81fc9993 0x332a5afc53116bd)) (q (w 0x8bc1978b6b144e 0x14f45b5c1e903da 0x24ea665c19900fa 0x99c0f54ccd91d2) (w 0x22dc61783cc999f 0x334e23c8c1e99a3 0x2daa66ac70d0f25 0x307a4cec199133a))) (q (q (w 0xe1c57a4b6b88ea 0x24ec20487b71662 0x2bd625b84971436 0x239c48882c11181) (w 0x19943f787250f4a 0x5c426d8af50fb6 0x17e421c87e9196a 0x3fc07e8611096e)) (q (w 0xb0624b84e50b0a 0x1edc46c8a9b1259 0x2342496c6111276 0x9fc52485c30782) (w 0x1fbc49687db0cca 0x1614160858f0b0e 0x12dc27280fd01fe 0x307c2a287dd0872)))) (q (q (q (w 0x1f943f984970fce 0x2d7a160cb6b19a6 0xe54463492d80da 0x8d44e58709079e) (w 0x70431083ab0a32 0x324c4b348c780da 0xcbc45f88c70e8e 0x17e422486050c2a)) (q (w 0x112c5e548c78a8a 0x232437c84ef0c2e 0xa1c3f7897b0f6e 0xad415c861502fa) (w 0x10e4063832f1296 0xcec26e84b70bf2 0xe942138c9489df 0xe545bd8c93074b))) (q (q (w 0x185454185d31296 0xcbc45f85450cb2 0xe1c07e8cd09277 0x278422784510922) (w 0x1edc3dc89191942 0x13bc49d87ef12f6 0x1f9c21c84490676 0x13be46387e9096e)) (q (w 0x123c199814706c5 0x191406388f712a6 0x2d5c2ef894b103a 0x13bc3ed83230cba) (w 0x15142fc81cb096e 0x334c3ee87e50582 0x7f2160cb6b183e 0xae415a82930322))))) (q (q (q (q (w 0xeac2db851889df 0xb02463c1c10c42 0x31c4f642c181f6 0x1edc48c88d9089e) (w 0xcec30884b71182 0x1a0a47bc4970872 0x2a8c5158683877e 0x15144cc85f90332)) (q (w 0x254e2ae8bde9277 0x15143f988f70fc9 0x24ea47bc4750332 0x6642fc82bb0bca) (w 0x23de07d88f68577 0x1b403a80dd0e8d 0xaec3ea87db129a 0x307c66988f701f6))) (q (q (w 0x324c3ce42bb8582 0x1b403a80fb0e8e 0x151416082bb133a 0x113215dccd3183e) (w 0xaec4a748f7931e 0x253607d87d89277 0x1f6215dc2bb1276 0x89c328493b929e)) (q (w 0x171c3d7862692cf 0xe1422688f7132e 0x2b2459b45638ac6 0x22a24c7c1cb0f9e) (w 0x8422849ed8a32 0x16145f288a89457 0x244c1688cba9537 0x244c4a681cb0576)))) (q (q (q (w 0x23ba15dc1cb0576 0x1d0450787710f7a 0xe6425e858d08ba 0x15bc1c684fa8b1b) (w 0xdac2bd88f88e83 0x62c4c548ef8c86 0x253626389029227 0x62c3ae833d194d)) (q (w 0x1ce434682ab188e 0x114442487050f6e 0x2a8e1278ca88ebb 0x11444c8829d0e5d) (w 0x2bd623a8cbc853b 0x2cbe39c828d165d 0x14f40cd839309f5 0x2cde089886c8337))) (q (q (w 0x27c009838d0789 0x1464368b7100a2 0x27e386868d0401 0x1fca3c5c9150f15) (w 0x178427e491581f6 0x13a463e4b5f8baa 0x260446c8b790546 0x2dae1448497060a)) (q (w 0x1344396814f0849 0x22dc2588b7709a6 0x33421c8cd101fe 0x2e14268442581aa) (w 0x19b2258c4b5143a 0x18a25b8caf5069a 0x236437c82a309ce 0x1f40f544e79302)))))))))) (q (q (q (w 0xd4c4e682450356 0xcec27387050dda 0x10e444782890c22 0x33344e444e7860a) (w 0x2de61828629896e 0x150427384970576 0x2bd41a682bb0cde 0x28da273cb7105b6)) (q (w 0x3ec3f24935926a 0x2f962738af517bf 0xaec5b587b71679 0x139c5f282ad0fce) (w 0x11e45b844e78576 0x139e2738b71922a 0x2bd45f2c90317bd 0x7a411781c895eb))) (q (w 0x27c3df4c1f83da 0xcec59e804318fb 0x216406682891286 0x72c021c497060a) (w 0x2bd415d84e30fba 0x273cb7109ce 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1008886589873487968),(20,128450877253388956818538501),(24,56497321889531513163214907316200185938),(27,887308094182588581),(32,7261835529744121292993717613133828),(33,2535548817783977121014225756921896),(35,1468220762757849127),(38,9076843046387410083975),(40,41210773955402871371991225102681276456),(48,19948161548430509430849540),(49,19948751844240868136501252),(55,8043699247229109936261),(79,589385676195812714953657517110199597547526),(81,113260906021007),(82,75869098218849482701185192),(88,7674638250120938897544),(94,1531277205727518788),(95,1531274456545263635),(96,12081062043),(107,1918569481602930360324),(131,33853944789819434383802372),(136,1080994217999442092),(140,75564874335441879278280851),(141,8043649713130834190482),(144,15237573608719688286258),(146,66800826099900788803485832),(154,8228238752157246062732),(158,8191219155523746390158),(172,9445818456959444811935),(182,210014908588079),(183,1585320401323024416),(184,9187550532977523703905),(185,224307217989731),(188,1098979476296196244),(196,11363649248705133297709),(198,10773348932546904498180),(199,10773348927599370608644),(205,129757741392005),(209,810742502202318980),(210,1026915284316102788),(211,1026919682362613892),(212,1026919682631049348),(221,7748648080279106338557021928095750),(226,95668787273862),(227,126455515512999),(228,126455515504774),(248,262474118076930293647676858374),(252,16020111946448387969286152),(253,73752887558569537844977832),(254,102266259734690),(256,3568538476257635046128936893837132156448686086),(257,3457018417709000596643585675214408867712647172),(272,11363649242107861958661),(273,1337625720956297257),(274,170427658133519),(276,1216014784571498502),(278,128452426897000134244352014),(286,1396172513696170031),(297,6287809435231200363431465351954436),(305,277330607695589446404865884176),(316,1085473625552068770),(332,102266662445202),(334,2474704065155258334920596617863188),(336,107598382897322867665838101),(342,4612122914324849532953),(343,604186074354943536045479108789),(346,846777897163456660),(349,761166616981053492),(351,633901771793477300343650123929),(352,68915560935097436474105941),(353,32038969451239472898449412),(361,9187325324955051303060),(372,170428396429350),(374,4612122919274463871008),(376,4612100385331395133472),(377,633883637721715640168799756436),(378,105015844151461),(379,9076897086833086128283),(380,9224394458436411547802),(391,37480611392548597437677612),(392,436899197338763296),(394,9445602261633315627153),(397,633901773785923822537653264552),(405,10330415389651463372805),(406,5192923325110599020957758645354656),(420,12886466718),(421,5071211541165059919798140304507026),(433,29319919527918514005606420),(444,138554573168781),(445,887298196832829572),(446,896305396087570564),(447,981902380739747986),(448,124804368744580),(452,10920936384940078211079),(453,1459221259950268420),(458,1026937276964839556),(462,1468220762757849094),(463,1468229558850871302),(466,8892375592454162030727),(471,9076838537839242788999),(475,8117414157133750108307),(486,15053020595190753755202),(488,923326993851793540),(490,932334193106534532),(492,986377388634980484),(493,80273342496875),(496,1062184593820167800035664404501),(498,9445872508951535780027),(501,13429788191944442880044),(507,68916594024833607231815812),(508,12544240884268098854917),(513,1117010369560379489),(514,7464233777429623036575461338005552),(515,4058747622509366460457),(517,77380144848956866029813934),(530,263428911932808623537284940158877972628905187263029269),(533,8892371093253319286929),(534,136355616866513),(543,30225949706249592599789572),(547,131957436039342),(555,125359158239381),(573,3914970574576477838236887897333915),(575,71635976111166526131118240),(576,126035018123768025208995866),(579,67707742001203571661725838),(582,9224371956933029675167),(585,1711436585126027349),(589,15385147574503101579341),(590,20605102978158366778567086397154598916),(591,168797668150216573936684183442075429158916),(600,36176090920655234754074150310798284891184748314630),(602,119687567288493311217205314),(614,1612420065151172646),(620,32040223973969267557703701),(623,756685010740740136),(626,309518259008063673663643885592),(627,77682781830419691069939777),(629,4612235513113841639501),(631,604171565474004528048507207828),(633,234200376172134404),(637,1062977070777794724),(640,51509734935509093717681610144325091332),(645,105563317526592),(646,1612349146650951721),(647,7674638263316085088398),(648,131955757547545),(649,963862685744357416),(652,1071984270166769830),(654,8523422683936004055175),(658,1040457421158785193),(679,1135037413527748780),(680,609139043437913678974176051366),(681,623996137740766995190251774107),(689,4612140932572992127053),(690,9076883578782177681577),(691,13429734148748914294828),(692,13429788193594314162220),(693,1139536064882180192),(696,73753367372096930460377261),(702,945853788954198163),(703,1080994217999302828),(704,1135039063399170220),(705,131407076188334),(710,463918595878543422),(713,13503521126143398363182),(718,131957436235982),(719,1031430429688086681),(720,131407076245678),(723,136902083272768),(724,519970234150792705786515481399957096087596),(727,15680241429891399680048),(745,140754468692149),(769,544758000333941088814342766726),(778,9335174032860353331369),(781,8377615646859404097766704512614444),(784,1040432680804884615),(788,4612122918174616723516),(790,1711436585126035516),(803,1153060608667254972),(805,11363577188362316300313),(806,2398355975300804935697),(825,3449113),(826,4612122919274463854624),(827,1769950938648330244),(828,1445708812874547232),(829,626470506219192748801013309585),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,636377351706831180216216756393),(834,3579082729299630407712),(835,10805780544),(836,124825649438156246720233486),(837,37782695435645196773670965),(838,3547445),(839,33249260523574189116170278),(840,11806353092076257017881),(841,3318029),(843,3350799),(845,3481873),(846,3547409),(850,2548009),(852,3514649),(853,3547417),(855,1026918033095172228),(856,1117015317564457119),(859,3318049),(861,3252517),(867,76473745654672370307825840),(868,3481897),(869,981897982156251301),(870,3547433),(871,1585320401255964704),(872,136902083264576),(873,8117553784115428581524),(874,1819512527466643500),(875,1842030525603495980),(876,14499618272979467206722),(877,20605184120177088693891282883716882498),(880,2531609),(881,1531274456545517588),(884,136902083084313),(885,19647332235247982129479712),(887,3137847),(890,3547447),(891,14942340130748496445506),(892,1878068121400131634),(895,6896281739058667973788143892611076),(896,1026900988382969956),(900,131957436063918),(902,3547457),(903,1153060606586691772),(904,30528992813381748808515604),(905,3252551),(906,3318085),(907,555397317540356105267894880936708150935556),(909,2941239),(910,954843394345042004),(912,864771401797632064),(913,1134987379439861884),(914,14020088513050473963612),(915,1080944183911415920),(916,963850593599782998),(917,1035908187637710950),(920,999903581552451726),(921,869298644079460514),(923,3481957),(925,106115557081250),(927,4501514521223411515440),(928,1085495068914720932),(929,34155954856778657585217574),(931,684627416702812184),(932,307041169819187842248950194242),(933,846849518089057877544720277510),(934,107605761626495690282967060),(937,13209264933140576059430),(939,3514721),(940,15385039458423552778281),(942,1360489753617170144185781189860499247757164550),(944,4612194984565821636688),(945,63472786966907651102848931733105393708),(946,77378373727310567179542673),(947,73753035317191154129739940),(949,477902286077402023408285507729),(951,3449191),(952,3481959),(959,32644723813277031559643172),(960,3006791),(961,51177427936563469212387987541813526534),(962,15053047628335000698926),(965,3023157),(966,3481969),(967,136354073264332),(968,1661881595122647120),(970,117660697501782),(971,633901773896676373164203933900),(972,3137893),(973,76473745654667421699965096),(974,8449437547607555735699),(975,1139516821281816738),(976,1026940575633997924),(977,34156139337704901708029969),(979,1391671665264181284),(980,9002857885867424759941),(982,3800484180132679155720),(985,3137877),(986,3763487110841554223108),(993,12953329680),(994,14020088513049064480837),(1001,262469584900308688262932873220),(1006,67),(1007,1333088032240345093),(1014,1040433780048076967),(1019,1531305793096949828),(1020,37783433282889047305846804),(1027,8412706195644597207193),(1028,1333156202162733064),(1029,9335097462319832539309),(1031,262468981064678267941168398340),(1033,27808430103891370167140360),(1034,1032498819066746063026261762116),(1035,1080994217999442085),(1036,130857387729111),(1038,633901773785977887723682726069),(1039,2892073),(1042,1612350795918647366),(1052,563000535318757408),(1054,8264952076524132671509),(1055,8412526029114077519893),(1057,12987070831177568526368),(1058,8855247886883912065045),(1060,15384967400829514850324),(1066,633901773675207329297907171490),(1068,4612100396326377136148),(1070,2150190453584585897409895756611588),(1072,633901773084911518939671339176),(1073,869296994543485073),(1074,218257487503364),(1076,7121289990348714803263),(1078,136349240836228),(1079,1724945734069534770),(1083,981901280825409620),(1091,15089914069593136472110),(1098,1008926177124515936),(1103,3791296842547965798877896812522907600360095748),(1111,1391648023146627120),(1115,12618036870511105556559),(1116,238048428572710),(1117,2892057),(1118,101167217877125),(1119,846777897163497605),(1120,210015110283326),(1121,779213455983067284),(1122,210013029818430),(1123,77682376285845571971129479),(1124,3416421),(1125,1607847196761096240),(1126,108313439240333),(1127,1387155418501259289),(1128,8560158544446727987336),(1129,3383639),(1130,3383607),(1131,77380144857937673180225672),(1132,3416445),(1133,1589839396126556220),(1134,37783433354953239219109968),(1135,4612172460519766794272),(1136,131401304367238),(1137,1720442135448969278),(1138,12544348973408069525524),(1139,3383679),(1140,3137917),(1141,9445872513900143747292),(1142,37783433377478385121067088),(1143,348491185633614269421189515397243635761311),(1144,101715093749800),(1145,16443154556),(1146,9335174030110769250488),(1147,32644723813301223768604740),(1148,869299742987010207),(1149,1253460),(1150,136899398893592),(1151,688152),(1152,16644251744),(1153,1253472),(1154,786456),(1155,633898145016036472503902929055),(1156,14942340134597927993410),(1157,2892087),(1158,194071990485086),(1159,1724931989905735712),(1160,1860053722890649650),(1161,30528513261094473681764357),(1162,138548666662999),(1163,968365188880334983),(1164,3416405),(1165,2892117),(1166,128103306002456),(1167,29319919527919614859722784),(1168,9076843046387410722982),(1169,62870636662092569238446216),(1170,1445708813008764960),(1171,419245490366227132707577839303655550033940),(1172,101709120864280),(1173,210015110414430),(1174,1040432680335081607),(1175,3449173),(1176,1535756613347213332),(1177,1720442135448969310),(1178,4501501006575768682534),(1179,210015110414398),(1180,210014908956737),(1181,12080021528),(1182,3137857),(1183,4058707070319363227680),(1184,4501500985682430394400),(1186,176475777417254),(1187,1121523316177813670),(1188,855771350710821006),(1189,1112492474403037332),(1190,1843353),(1191,12080848948),(1192,175926222913568),(1193,2535581007852476998544656895000622),(1194,815244452025278612),(1195,1387137825039876101),(1196,14610298741271156064322),(1197,3023207),(1198,9445872508951536042172),(1199,1153060608666992819),(1200,16980549716),(1201,262470492037476332793191841836),(1202,16980549684),(1203,1720442132025958439),(1204,67077121941551),(1205,968383332164452484),(1206,9445872513898734166197),(1207,3800466176181476532265),(1208,1612350795918647337),(1209,1153060609606779061),(1210,210013231210558),(1211,123314603042287727034376258),(1212,92369782513704),(1213,1720437186975481918),(1214,16644317337),(1215,9335097462319832473764),(1216,3416373),(1217,1153060607593439420),(1218,1153060609002676412),(1219,2793781),(1220,25692699239112873404039188),(1221,3136315825087020564500),(1222,1253462),(1223,74962293191678570259578896),(1224,30528992889958886600376340),(1225,13134568224770857803817),(1226,279804976653788186213557207060),(1227,3514709),(1228,9445854497302006636713),(1229,72846340790327503502999688),(1230,76473118411300978417803400),(1231,1153060607592603709),(1232,3383655),(1233,1153060605445120093),(1234,210013029646387),(1235,33551491928950896100589612),(1236,1531270607113969684),(1237,4169459608299785142320),(1238,1116998822943662096),(1239,344406301646204036991230573809203959464081),(1240,77380144857964063808397509),(1241,210022760693822),(1242,16644759636),(1243,13577312605488041033805),(1244,8892199939422498898056),(1245,9445872482560236716185),(1246,3121461),(1247,279803768539737910165746728992),(1248,1391681012522254396),(1249,12987070831176964505632),(1250,292766964684947476),(1251,210027525054511),(1252,208915598639164),(1253,131957436039345),(1254,170428664791078),(1255,292761466791313440),(1256,77380587498735597457416340),(1257,9076883579334148350118),(1258,279804976653788186214161260582),(1259,1445681871416754184),(1260,1932097572764876880),(1261,1540284404713799750),(1262,1860039978257104966),(1263,1387154318989631508),(1264,3449175),(1265,36876406926329292692013126),(1266,549490835746865190),(1267,61147003104704680988997221355635703874),(1268,1711498158918287452),(1269,623995533130310267332200071364),(1270,9150657044827889516646),(1271,1914091971422290000),(1272,391849454954782724),(1273,6003848288554936940074609743642630),(1274,9445872513900345041084),(1275,169328817643556),(1276,262473514794756239832709087236),(1277,3579082729299831734292),(1278,139102919516319),(1279,76473561146694288360972484),(1280,1657386790648406055),(1281,170428463489062),(1282,139100905914530),(1283,13134545706772720951337),(1284,4501442454832206561312),(1285,1724931989905834064),(1286,29319919527907518889558048),(1287,3514711),(1288,2810167),(1289,1098981675520925843),(1290,9224227824150620029087),(1291,9076843046387409870919),(1292,9261364533069216522436),(1293,4612122915425703477313),(1294,1540282755446382662),(1295,208915598770268),(1296,170428664815654),(1297,9445872513900143747260),(1298,106113677852696),(1299,1022420481855627428),(1300,19647332235247982129446932),(1301,12544168821172140580869),(1302,7674638256169192398983),(1303,9224227824150620053663),(1304,170981440864318),(1305,633901471333153050184327495884),(1306,1031425481885761669),(1307,1612349146651205670),(1308,9187541525778134745284),(1309,8117414159882596286597),(1310,136903559659604),(1311,32038895677780574549164076),(1312,4612194975767178092576),(1313,40546159957512829663711936759556907028),(1314,9445602261634255175839),(1315,11400650838089163833364),(1316,633901471333153050184327233708),(1317,10921269684298993442854),(1318,8855121781692070961176),(1319,97318054715526),(1320,12987016787982039646225),(1321,8781650092015765151889),(1322,1787965337157812228),(1323,1860040527677202491),(1324,117658348167263),(1325,8117414171977224282252),(1326,1387155418031357977),(1327,936845490254913669),(1328,1783483730447679532),(1329,37783433354950489835978772),(1330,15200680126069894455316),(1331,4058747620860099018790),(1332,14610298737421724516418),(1333,9076870068535266418886),(1334,77380144655275690485457056),(1335,15385147558010427047996),(1336,1589832798251384880),(1337,34156139337732940059901969),(1338,77380587498732848476881044),(1339,89464680070542517336350758),(1340,7010550965916021244049),(1341,11363577184513824161817),(1342,9261364533069014925476),(1343,227055459901478),(1344,1265547233580154912),(1345,1139547611097309365),(1346,1531332180906229780),(1347,6494033124651959435400),(1348,1751936540138848260),(1349,1878051627853299732),(1350,125355601207437),(1351,208915598762076),(1352,14508622630536774728974344),(1353,1540284404713824326),(1354,12987016787981436035104),(1355,202317723689008),(1356,3137817),(1357,9150629986940402581575),(1358,118209647992979),(1359,12987070831176427241489),(1360,1711436585461653596),(1361,1657386792527601711),(1362,139104865722574),(1363,13429734148748914294845),(1364,126041880375618785197236244),(1365,195720251220004),(1366,1878069770868924493),(1367,36876406926330942429200416),(1368,10330559509787811454981),(1369,1513271053555212304),(1370,210022760923230),(1371,307042983687456031321362907180),(1372,25636462686),(1373,25636356155),(1374,1098981675520925859),(1375,107606942186589563183054925),(1376,11363649242107862130708),(1377,8892375587506359509128),(1378,14094897806459651350560),(1379,1441220604597854240),(1380,136348636086288),(1381,76473782561666368001245357),(1382,1531274456545304595),(1383,484580867991042345405566264820243863289892),(1384,574473094822490826252609454212),(1385,1720442134375030846),(1386,210014103388219),(1387,8043748802220791185540),(1388,2271899778577775274351287710793772),(1389,7707949547534089733677800754200668),(1390,210014103625815),(1391,14905446628855839596585),(1392,995413179688255574),(1393,981902380337037398),(1394,9150521906050125414545),(1395,1135043459968409693),(1396,76473561164703735578198178),(1397,12986944723789791100945),(1398,348491185552484634634799332257669102141602),(1399,9150670559477277343948),(1400,9445602263833815416977),(1401,74357498236003469619675302),(1402,786519),(1403,1098984424299995299),(1404,8080520668986331005068),(1405,74357498236005667501834374),(1406,29319919527918515347783700),(1407,562165247648998981496703378317034425663532),(1408,4501501003276764282912),(1409,72845455265533977341075596),(1410,9445854496202495418552),(1411,9003074085041173471396),(1412,9335174032860353700024),(1413,1121526065091354820),(1414,1121523316177797229),(1415,1657421977235603564),(1416,1121527164602982497),(1417,9445854496202428293304),(1418,77378373745327715944513681),(1419,1603340847884836900),(1420,9224493560170953719986),(1421,169328817643540),(1422,1878051627853299780),(1423,1121523316177100897),(1424,25692699239116721896177684),(1425,9076870068535266394319),(1426,8301967182757513920671),(1427,1071984270166999255),(1428,70126147096801536703266948),(1429,139104060448961),(1430,77380587633871627314798765),(1431,1535760461839106067),(1432,30830486412040401280090116),(1433,9187347846801680384148),(1434,11806353092076256960529),(1435,1116980129165262980),(1436,609139043437913678975786860679),(1437,76473561187228334476247204),(1438,1720443783642538049),(1439,477901681466873220910678270105),(1440,8191286718314249969799),(1441,139104395829441),(1442,14905446628856040955950),(1443,175926223011888),(1444,9445872510601273245907),(1445,1071984270166909094),(1446,1135039063399170237),(1447,37782916774054983438344217),(1448,4058720597062372016160),(1449,7674768869354546274440),(1450,8892253978219376681096),(1451,9445854497302006735029),(1452,9445818463007429746864),(1453,77380144848956864486310063),(1454,990898033041555609),(1455,1112516666678870180),(1456,11363577188362718978073),(1457,9335174032860353716408),(1458,887310292400414868),(1459,98967322140813),(1460,96718677692073663508422681),(1461,126035128835760413234176053),(1462,12618036870511105581135),(1463,32039854985043497655459884),(1465,4612181467719021535264),(1466,1139543212715376833),(1467,15089819494550180372486),(1468,4612122918174616723509),(1469,981897982155882520),(1470,14020088513049064284205),(1471,828750302635262097),(1472,1153060608667312321),(1473,131956831281231),(1474,1468229559052197894),(1475,846777897163415699),(1476,1603411766250586148),(1477,7121298999747529801873),(1478,10330361346455935025169),(1479,5192774760216294470220711923540121),(1480,1130538761300140230),(1481,40546159957512829663820024801894563925),(1482,14093875484396838723671),(1483,1720443784515035223),(1484,1139548706112372898),(1485,131957302001805),(1486,828755250907390100),(1487,1585320401323090000),(1488,9445872513900344942780),(1489,9261364524271848161428),(1490,62870599741582824055120008),(1491,1878054926790836274),(1492,9003096605238333579460),(1493,1080994217999302833),(1494,11806353092076122800153),(1495,1391662868097286164),(1496,4612122914324513988628),(1497,123314344747336099095494722),(1498,633901773527669423098173849748),(1499,252559716987521837668862312452),(1500,262463237744553761983627837444),(1501,210469454010749894714980565017),(1502,8412679160296561352741),(1503,596758434119235748101247860910),(1504,36906350801662212663832040549811604140545234059270),(1505,1720435536634175550),(1506,29319845718424221030547476),(1507,29319808824936074953621524),(1508,262470492037476332790507159556),(1509,7768425352015874300990411751727170),(1510,1139532215585275928),(1511,122113314174702019414401056),(1512,93094113860532469279948820),(1513,6235684124330732601368),(1514,1067474069577007252),(1515,262474119257666047147430658054),(1516,1396172513494868009),(1517,1720443784716410942),(1518,9003096605238199337156),(1519,123155503644759),(1520,463926290513526825),(1521,419245490346004150271289601012829079904276),(1522,15033172055),(1523,10920688686960707051537),(1524,604186074354943536044875022504),(1525,828750302635163781),(1526,841827035218026043280617537557),(1527,1860157076715061286),(1528,1531345375045763140),(1529,1603336999258267693),(1530,2150190453584401461496005454520324),(1531,1396172513494843433),(1532,1112492474403037348),(1533,4612149942519683522601),(1534,170435510018101),(1535,210014103650369),(1536,2292182188181463838263381710028846),(1537,1400679964164538406),(1538,170428463538214),(1539,1720442134777831503),(1540,1643872141999194156),(1541,13134536697925339521029),(1542,2292174757820739162940200808988716),(1543,2150098843603384418182525842767876),(1544,25636487227),(1545,67102504206532578171412634),(1546,18777495616067495222851165422361100332),(1547,1720443784716410974),(1548,8276094662233603991441755060322336),(1549,1819512527936544812),(1550,15385147574503235821645),(1551,70126183868677649702387846),(1552,1612356293946564646),(1553,14094924823110016024614),(1554,37480611406061045989883948),(1555,828755250907390085),(1556,218258897125380),(1557,119989023840511190087385094),(1558,17614319630945720442027993338986151940),(1559,1842020080779673604),(1560,56494218289625949693239314183582957572),(1561,2150175606465433851069546549682180),(1562,9076843046387410583591),(1563,945862663575195233759448121438),(1564,3689691126247949647876),(1565,10920981434130827100168),(1566,210014909087809),(1567,6896266878942124250284575321800708),(1568,30225949706249592599814150),(1569,855786744276312206),(1570,14093776394757528338471),(1571,11363649248705133256724),(1572,14093735846417292222497),(1573,144296839210555928168030771995941166981159),(1574,596755108134178589692453453983),(1575,2150175606465360032561454028734468),(1576,1333091880732368901),(1577,227056332455986),(1578,1657386792527716423),(1579,1139543212245418148),(1580,11363487112520941248532),(1581,1010274528383776625181474701374),(1582,319784162456412164),(1583,7305658338148032249991),(1584,210013029638203),(1585,782467569914088106890665205796),(1586,12986944728737727963168),(1587,125359425880088),(1588,1441187618913386535),(1589,402911936794567094396327479338964495679492),(1590,7121289988698641997972),(1591,162730472669191),(1592,76473302878739515617616004),(1593,42540427918930686869812682946327675040),(1594,8449491592453157101716),(1595,4503172833692137689321152686850207),(1596,981897982156013608),(1597,38552257027463477718431273704848826504),(1598,521329202811625022260982595623845955256326),(1599,9335137994714465509540),(1600,77380587633871626844995757),(1601,8523328114940160647304),(1602,1085469776657326242),(1603,783720904035393691),(1604,626464157218677832465725423761),(1605,12987016787982040137745),(1606,9224475523229704216735),(1607,5131994385304842168997379719700616),(1608,8744801638765108428936),(1611,56494218272293881969218881507607855110),(1612,17614319690375003757757909580850020358),(1613,7121303497298836471967),(1614,15089819494548301324294),(1615,1720442135448633391),(1616,15385048483766427336781),(1617,4259611131750837436435789586578192525781688386),(1618,564563528698373956861389054088),(1621,34897143137204547602364158858664452321071687942150),(1622,869298643810984098),(1623,1044949476047913029),(1624,9187307307807158878372),(1625,9335178538109449806012),(1626,9445854496202427924649),(1627,9335097462319832473769),(1628,74357830281905344559308966),(1629,16644243543),(1631,8892159402078050222216),(1632,72846340749790159054110855),(1633,1116971878934913049),(1634,74961075454363176883257360),(1635,76473561187226685007012004),(1636,9335119980315284979874),(1637,76473007528172902856016025),(1639,70124486727690471911596168),(1640,465523892308116344900996899985042148835332),(1642,3023169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2673847,get4 s2673847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2673847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31da4a1cb6f0ca1 0x258a5b8c27106c2 0x11ec0964c778b12 0x142a1b0c27106c2) (w 0x2f7c2738cbb0cce 0xbec434450b9206 0x239c3d7862b1182 0x31c227872f132e)) (q (w 0x58c3088439173a 0x131c33584b704fe 0x24a43f888b5092e 0x139c429850b0396) (w 0x30242b3486981f6 0x324e23c87da9813 0x169e27385a710d1 0x298a64ac5891661))) (q (q (w 0x10e43088b970b4a 0x239c3a884d1092e 0x329e227872f1232 0x30c2654c4790fdd) (w 0x1d442ae85571232 0x329a618c4d111ba 0x2c32653c4970872 0x161c5c24b0d8706)) (q (w 0x108c0a8868516e6 0x30c425b84970872 0x2ddc33b871f0d66 0x329c06680d501fe) (w 0x125c6548611096e 0x142c27382bb0872 0x1f7443485a70cca 0x1fcc23c886889cf)))) (q (q (q (w 0x11e43f944e789ce 0x169e25b8ca68a17 0x21a60a5842309ad 0x1fc2273c0fb09cd) (w 0x125c5bc4c319202 0x295438c84b096f3 0x1d4421280ff0cee 0x10e45b585630e7a)) (q (w 0x125c42c80d5019a 0x1d2c2684425860a 0x214c5bc8c308963 0x1d2e07d82bb116a) (w 0x24a440d8a451005 0x2de613f834d0396 0x246e227891b09a1 0x169c06381631739))) (q (q (w 0x1fc41a681cb1252 0x139c5bc88b11862 0x1d2e07d874b116a 0xe5c1e24b7988ea) (w 0x334409087a4994f 0x1cf406680d50c5e 0x13742b188590aae 0x125c144842516d6)) (q (w 0x10e423c87e50fd2 0xaec18287dd0e96 0x1c7c25a84b08243 0x35407f868114aa) (w 0x216439e8751019a 0x1f9424b8b6b0ac6 0x10e4090850308f2 0xaec18287dd0e96))))) (q (q (q (q (w 0x109623c87e48243 0x1f743a581cb0086 0x2de407d81210576 0x10c649874a8087) (w 0x142c3a5404381f6 0x10e07d80430243 0x161425ac49709c9 0x32d42ec817109cb)) (q (w 0xb5c2a284790fd2 0x12d62c384b48a17 0x170c52483c111ad 0x1514271827f09ca) (w 0x139c02182d7120a 0x12d43f744e58e96 0x2414285847909ca 0x12d63a5804309ce))) (q (q (w 0x13960ba817703c9 0x1f9a25ac0fb0969 0x29143e8450b88f2 0x150427284790ac7) (w 0x10c273827f05ae 0x307438b44e58e96 0x1edc1cc8b771232 0x1fa460b89e301fe)) (q (w 0x32a42d380d508f2 0x12dc28585f7196a 0x139c15d84390c22 0x12d43a5804305ae) (w 0x3ec48284e50fba 0x2f22021c0fb0242 0xfda090c39b0732 0x321402983c5022a)))) (q (q (q (w 0x7b40f48a050b76 0x2ff21fbc543197e 0x9d436f81eb11aa 0xfdc0be81a9054e) (w 0x309c06380db10da 0xa244018153173a 0x11241a686710a86 0x206c02182bb0536)) (q (w 0x6a64a684e300fa 0x2784110861719a1 0x1ee43468ca10df2 0x10e44bd87bf0f6e) (w 0x3f426e8289096e 0x12d621185b087ef 0x9f44d087cf0f0e 0xb141b38a37048a))) (q (q (w 0x22a42c383f70666 0x309c06d886d0a3a 0x10c15d829b0652 0x2e7406384e310d6) (w 0x214c33088b102c6 0x10c4a688990352 0x30fc013845081b7 0x6a64c08919054e)) (q (w 0xe5c2c2850513d9 0x2a4c162c6550356 0x1cf43db82c709cb 0x2e7406381a90dda) (w 0x3fc07e880302a6 0x10e442982890676 0x226425b853d10d6 0xd82273c8a3129a)))))) (q (q (q (q (q (w 0x13141e984a3011a 0x2dc423d89490826 0x31ec138827d06ba 0x200c0b18c270652) (w 0x2534273881b08b6 0xaec06d88a30a7a 0xd5a06dc07d0086 0x6a21aec14f04be)) (q (w 0xd8621c828901fa 0x2d206dc0db0fe1 0x1e3450044e78136 0x28840dd8bb70f76) (w 0x147633b86bf0676 0x246422886db089d 0x18be1c28c988b77 0x25ec1e68ba70f6d))) (q (q (w 0x2a6a36dc4dd0b1a 0x25ec38bc6550356 0x1cf43db8a21143a 0x1d2e0d4853d0dda) (w 0x16ca42cc3871225 0x158412b87350f1a 0x25dc1e68a61089a 0x3345bb8a551766)) (q (w 0x280417e856181aa 0x25dc14482c7013e 0x1cd43c687390dea 0x235e5bb8bb3089a) (w 0x235c19a83390ac1 0x158625b8904866b 0x6ec397850513b9 0x10e45e5844d0caa)))) (q (q (q (w 0x15a4150835291af 0x7bc10f870d1192 0x6ec5db87bf0f6e 0x235c24a8bb30b1a) (w 0x188c0e584391442 0x2ddc3be833b0086 0x35407f86770d7e 0x316a150c2bb019a)) (q (w 0x1efc2268a93092a 0x1bcc37a8919141e 0x2f22b4c4390dda 0x15a415089750f66) (w 0xaec07f8b770676 0x6ec50889da8543 0xf345e5858d18b6 0x1df615d81cb0872))) (q (q (w 0x1f3c4c782811949 0x10b44f2814f0356 0x1df423e86170622 0x1afc15083850896) (w 0xcec07f8b770cee 0x21ac14d88b10a86 0xa24401815300fa 0x36c49487f1120a)) (q (w 0x35406685610396 0xd72489c4e30576 0x186a492c14f124a 0x62425884dd036e) (w 0x1a344698751058e 0x1ce439789190dea 0x108c49244b18512 0x244c2d186708c37))))) (q (q (q (q (w 0x1fc448284c705aa 0x14140dd491381b6 0x234c4738a930caa 0x4f42168050924b) (w 0x87430e8113098a 0x2f04324812b0802 0xbec181848f1766 0x1b7c3978201089a)) (q (w 0x15a451089250e06 0x200c21c84c710d6 0x116c14480ff0bf6 0x2882028c8a30ada) (w 0x1d6c3a786f5124a 0x112c21f83df09a2 0x72c2b6819b00a2 0x2ddc451853d018e))) (q (q (w 0x3fc33b86bf0cfe 0x19c4066886b01aa 0xcec4018153098e 0xb5402182bb1226) (w 0x1fc406d81cb1252 0x2492028c561120a 0x1bd433b8a210d7e 0x262c39c872f0316)) (q (w 0x3fc19d843908a2 0x53c4c7419b81fa 0x87c153893f02fa 0x24945db86df0b22) (w 0xa240e58a210356 0x19dc35f833b0a86 0x32ac549420190d6 0x260448c8a0f0f7e)))) (q (q (q (w 0x80437686f30dea 0x10e41e6877d0b1a 0x1afc34083850676 0xaec0cd83870cee) (w 0x3f443580ff0396 0x1afe258844e8403 0x295438f82010922 0x10e40cd83870d02)) (q (w 0xcec43582bb0396 0x2882100c0fd01fe 0x1bb439e87b709ca 0xcec07f820106c2) (w 0xaec482886b0a86 0x15840e580db1252 0x2f1c60c405180a2 0x10e418183510dae))) (q (q (w 0x131c028867089cb 0x1fc406d82d5120a 0x198c25b889880a3 0xa743ae40db90a6) (w 0xa3431785cf0b96 0x29842ac8aa2853b 0x8843408a55079a 0x1ce418182fd0d1a)) (q (w 0x156631784511642 0x18be2288749089d 0x30ca028c0fb00a1 0x10e4228844f070e) (w 0x16ce12785b28e93 0xa742dd87890ab1 0x88461984d28ab3 0x1ce448c868d0ea2))))))) (q (q (q (q (q (q (w 0x16ee0a680d30e92 0xbf427485b30da9 0xa9453d84510cfe 0x24643c68c470442) (w 0x1d6c3a887550d1a 0x10e42dd841b09aa 0x3e407a814d01a6 0x40422d840289d3)) (q (w 0x3d462044038892 0x173c15445b381f2 0x62c22889871322 0x2e3c40145bb870e) (w 0x206c3aec1630652 0x2762489c8531252 0x25d40a787bd1566 0xe14225877d0622))) (q (q (w 0x2ddc396833b0542 0x33406a867f0d82 0x32843db42a18576 0x1b6e21c897b0db6) (w 0x112c4bb85690a39 0x35406681cb0922 0x1cb615d8b770676 0x1e3a492c4ab191d)) (q (w 0xe14641877d08fa 0x28824a4c86b0706 0x11342b484b111ae 0x22a439689251292) (w 0x186c3e780770db6 0x295438f86c10542 0xcec07f8b770cfe 0x33406a897d0512)))) (q (q (q (w 0x10c0e58439018e 0x235e15d881b10d6 0x16245e186ef0a39 0x72c2488bb312ee) (w 0x2526340833b0576 0x12c622784b10ef9 0x80445883f71292 0x19dc34086c10e32)) (q (w 0xe141c3867f14aa 0x66c19d80ff01fa 0x21ac15d81cb0872 0x24a43ae420191ae) (w 0x1584482820110a6 0x14440d80430396 0xb1450e42018fe2 0x1bb439e87b7139a))) (q (q (w 0x2e74063853d0352 0xa24451886b0872 0x24e2162c33b02a6 0x257430782fb18fa) (w 0x1d7619d828911d6 0x10644bd872d09a1 0x27c5d2875b0f7e 0x10c0e582fb140a)) (q (w 0x54c100881b10d6 0x3f407f82891006 0x158430d87cf00ee 0x1fc419d82bb120a) (w 0x7f42148ba48efb 0x187c30e857b0f1e 0x24943be86450c8e 0x54c2fd881b018e))))) (q (q (q (q (w 0x186c3e780771006 0x3fc07e875d1162 0x21ac02882011146 0x24142b081cb0086) (w 0x1d2c3f8833b0576 0x10c0e5875d1162 0x804451805110d6 0xcec14484390ac2)) (q (w 0x1d2e15d80fd01fe 0xc745028c8516b5 0xf946428b58863b 0x1df629b856d063a) (w 0xcd43db86170901 0x22a41c1810f12f6 0x7f428c83c505ca 0x2140ee8411081a))) (q (q (w 0x2e9405780b5027a 0x2954356853d0852 0xd3443581cb01aa 0x3fc07e82c502a6) (w 0x1fc403b8401091e 0x22c430d87cf0136 0x14410088a30efa 0x1e3c19d85611036)) (q (w 0x10c3a584ab0946 0x241415d88030872 0x134420f8afe821f 0x239c3a8830312ea) (w 0x1ce43978919013e 0x1df4458810f089e 0x123c25584a30f1e 0xcec07f80fd0e96)))) (q (q (q (w 0x206c43580430396 0x158410088a300a2 0x10e415d89050512 0x10c0e587f11226) (w 0x243c327405180a2 0x172c14e85890836 0x3e421c8bc709d2 0x43e069814d096e)) (q (w 0x24644248c970555 0xd6438281dd9302 0xe3450c86408403 0x2bf214ec5fb0af2) (w 0x3ec02842c5891e 0xcd61038c2480a3 0x1ec0f642e785ce 0x10c32d8424881b))) (q (q (w 0x12dc212c0fb00a2 0x13a60a78a508903 0x1ab6211825f14e2 0x1bb23a5c47900a1) (w 0x6a43db48d79516 0x10e44bd83f7121f 0x6ea489c33b0512 0x11342b4872f11ce)) (q (w 0x13422b4c33b0872 0x11f44bb851d1216 0x15a41c18c8316f6 0x2ddc0e587e90e5a) (w 0x3fc06a867f0d82 0x1ec49280fd0fba 0x186c3e087d102aa 0x14432c87ef0ad3)))))) (q (q (q (q (q (w 0x1094063833b0902 0x10c3a587d50576 0xbf411e86d48e5b 0x1efc04f86f50606) (w 0x1cb404fc97b0db6 0x72c06a8b770cfe 0x3fc14487dd0902 0x1fbc19d82bb01fa)) (q (w 0x10c02886590e96 0x1b0438c84b08db7 0x19dc3408a551292 0x10e442c83850cfe) (w 0x1fbc36d89130676 0x10c02886590e96 0x12043ee80ff01fa 0x26ca258c2bb084a))) (q (q (w 0x1f9c0d48b110f6e 0x12c40cd472d8fba 0x1b6c48987e90e5a 0x10e419d874b0fde) (w 0x10c02886590396 0xa243ee8481084a 0x324c07e80ff0576 0x3ec02180510cba)) (q (w 0x15945028aec884b 0xaec06985608903 0xaec06989048963 0x1df45e6875c8ac3) (w 0x1fbc07f82a10a16 0x10c0e5874b0faa 0x1f74066842500a2 0x158425882bb01a6)))) (q (q (q (w 0x12c419d85688543 0x1f5406382a10ac2 0x10c15d80d30e96 0x3fc5bb867f013e) (w 0x12c415082890676 0x72c06680d50fba 0x1a040b9409f8576 0x1fbc16d8cb48543)) (q (w 0x158623c87e88963 0x12041e5848f1795 0x12dc1cb8b3118b6 0x1ef40dd44818d02) (w 0x276c3a28a0f0dea 0x19fc1c286c10902 0x1f5439688590336 0x15843028cb505b6))) (q (q (w 0xa242fa81cb0872 0x3fc19d84b701f6 0xf320ddc54101fa 0xe1438c8bb30d7e) (w 0x66c33b868114aa 0xcec25b843910b2 0x2872240c0fd01fe 0x1cf43db8a21188a)) (q (w 0x163424083610dda 0x1f7404f81cb0872 0x2bd407f833b096e 0x6ec25843618576) (w 0x2bd407d83610ac2 0x1442fa82bb0fba 0x6ee04f84250086 0x27ec1b0cbcb18b5))))) (q (q (q (q (w 0x252434083850796 0x1cb442c819b0902 0x244c2b08cb505b6 0x12dc07d80ff01fa) (w 0xa2419d87dd15ea 0x72c21c809f0376 0x10c02885f50576 0x44c1a54043884a)) (q (w 0x23e41b5409f8182 0x1f5419487d102ae 0x6ee2f08cb70337 0x3141e2806d17a5) (w 0x8fc08f81230b06 0x109c1b483710b86 0x9c42b1411f84fe 0x23dc1c1811f0afe))) (q (q (w 0x123c5e684ab0aaa 0x137419486450c86 0x178c2f281bb0a16 0x1f6c2a2860d0bbe) (w 0x10e42b084790faa 0x10940e58929196a 0x326c1b5411f8bea 0x5c20ddc157148a)) (q (w 0x3ec08f4171956a 0xb6e23c87d6823f 0xe1c1a5c9a10081 0x88c15387110dbe) (w 0x1096144818509ba 0x27cc4cb8495089d 0x10e41528b210dce 0x60c28044b18512)))) (q (q (q (w 0xda412281d30a03 0xccc19f84b105f6 0x6a437686c517b2 0xa2421c80fd01fe) (w 0x94a258c4250366 0x88c0ea80410e36 0x6cc144818517c2 0x177c640819a8ac7)) (q (w 0x17d43f3891d0c1a 0x1a945ec419b8652 0xdac02b833303ae 0x26ec0b1810d048a) (w 0x3542b183290336 0x3f407f84b1018e 0x24143ee82db0366 0x8c442a419b823e))) (q (q (w 0x1402258c36b03af 0x1ce439786f514ae 0x15a6498844e8acb 0xa9c0c182a10ac9) (w 0xa2439c868d054a 0x1fa42968b048543 0x66e2fa819b08f2 0x2bb42aa8c550fdd)) (q (w 0x1254194864717ae 0x113c1cb848f0922 0x234c3c6899713b6 0x10e436f86e50dce) (w 0x15963f487d50fba 0xa9c1508183187d 0x3f407f856517a2 0x24a414487dd0872)))))))) (q (q (q (q (q (q (q (w 0x18142fa852d120a 0x15960cd82d90fd2 0x10045e68aed1769 0x1f543ee83971662) (w 0x15544c945838fd2 0x1636247844b0c8e 0x2bb424583a316f5 0x2ed409586451686)) (q (w 0x2e02245c3290faa 0xe8c28d84db1712 0x80c0d5848b179a 0x1b3434688c90546) (w 0x11743a2873d0dea 0xa2427181850b06 0x55c07f83290fd2 0x27c60942038fa2))) (q (q (w 0x2f34251857b0822 0xca43ea86450c86 0x2f3442a409f82ae 0x251c200836d0476) (w 0x195c1cb8b310666 0x1be439e87b713b6 0x13842c2809f0c1e 0x80c3f381731622)) (q (w 0x3fc3e88b7702ae 0x1f7421c845b0892 0x241425b87d50512 0x1fa430285f50a5a) (w 0xca406680d5018e 0xe8c28d409f8536 0x24a404f856482e7 0xa8a04fc19b05b2)))) (q (q (q (w 0x2f6419f850118c6 0xa2437a86cd0d1a 0x10fc1ef84d08407 0x1f7421c848f089a) (w 0x308c3f7443f896e 0x1dd43df843f0f36 0x12dc10187390eb6 0x1f9c14d81b30c46)) (q (w 0x35454486fb0ac6 0x241406680ff0fba 0x94c4cb8a2a887f 0xa9c0e981d50dce) (w 0x1b145ec833f0a02 0xa243ee81a90dda 0x3f4129c4250366 0x10e407f843f0917))) (q (q (w 0x66c49482d9013e 0x105409e409f823e 0x251a09ec59b0822 0x8ec11f8241090e) (w 0x27c649419b888e 0xa3409089e2813f 0x11464a443f8b96 0x160e30c8c4a8acb)) (q (w 0x1da43af86cd0695 0xa2426e818509da 0x13b6255857e8697 0x190c29c853f102d) (w 0x2ccc4a585eb16ae 0xb3419189d1056a 0x4822f1c5f50fb2 0x178a090c9db15ba))))) (q (q (q (q (w 0x178e04f80c708f2 0xcb443081470589 0x18344828539096e 0xb343ea85f50872) (w 0x51c53942c58646 0x1d9447787c1149a 0x155448287ef0fa2 0x25b43218a23091e)) (q (w 0xc8c16285df0636 0x1f543eb87d9059a 0x47c2f184790bea 0x3f4090409f813e) (w 0x324a08fc5870872 0x4f40cd409f813e 0x27c32e8c928243 0x1eec605811e813f))) (q (q (w 0x1dc44648ca1141e 0x10e44b8876d0ee6 0x3ec04f411f89ba 0x4f60a58b8c813f) (w 0x66e0a58a511176 0x2642162c8f906d9 0x11d4415431b8b9e 0x1a3439b874c8bc7)) (q (w 0x113c32bc7390e6a 0x1b0608988c28d7f 0x156c51b828b10b9 0x1cbc32b89a11222) (w 0x267c3a646db89ba 0x3ec3f546f98556 0x27e04f84790e37 0xf12396c5950a31)))) (q (q (q (w 0x1404153474b872a 0x1d7e2ca85c28ebb 0x187c3c7842d04f2 0xbe23b2c81b0c3a) (w 0x165413c8515022a 0x23e43c7836d0746 0x190c32285750946 0x58c5a188030eca)) (q (w 0xbe63f8881b0652 0x1e3c21685950b79 0x9e231dc4a30c76 0x1eee1b68773942a) (w 0x18ec5ba857511f2 0xca40b18b431006 0xbe42ee85d71036 0xbe604f85290fe2))) (q (q (w 0x234c0a8874f1915 0x19dc50e891f0d66 0x12dc3ee84391662 0x3545d782208c77) (w 0x3fc07e863a8d67 0x1acc3c784010c77 0xa2424784a30956 0x1fc41658847102f)) (q (w 0x2ed242ec09f0872 0xca40b1885d0216 0x27c45887f109c6 0x27c45482f9120a) (w 0x27c21c88168217 0x1f745d9863a85f3 0x205e3ee80d516ee 0x276c22883871661)))))) (q (q (q (q (q (w 0x1b7c37388d3132e 0xa243ee8817054e 0x7f242ec439030a 0xf44398809d813a) (w 0x1e3c262808b0112 0x4c408a8113022e 0x2982262c81b0256 0xd0412a83871852)) (q (w 0x2f0c2d88451067e 0x1b9c473878d132e 0x31c15386df0dca 0x10042c4841b098a) (w 0xbe407f80fd10ba 0x200c3f887dd08b6 0x20d40c282891132 0x230e04f843900a2))) (q (q (w 0xd6c1b2835f1162 0x211c08586610cc6 0x42e04f87f10596 0xe3401b87651659) (w 0x17ec2b684f709f2 0x113a3b2c52309c2 0x1e3c20088170542 0x10e424784a30956)) (q (w 0x27c02888350fba 0xdb4117817291ef 0x187c47c81fd0f1e 0x191c322857b0c3a) (w 0x3fc07e88f7053a 0x17ec423881b0652 0x200c0ae852309c2 0x42c45187651162)))) (q (q (q (w 0x1fc402888a90596 0x18e40984173813e 0x18e627e84f7005e 0x31c40b84010989) (w 0x200c26387f108b6 0xe5c61a81d4898b 0x11444ed81830042 0xa84362873d187e)) (q (w 0x3f447b84c50352 0x20d43ee843901fe 0x22c4270828900a2 0x27c45488a30a46) (w 0x19841ad836506be 0x1fc4165884702e6 0x1cc20b9c10b013e 0x1e3c1b68233097e))) (q (q (w 0x187430f88f903fa 0x2cac32285790af6 0x17ec40d8329094e 0x200c119c16b0cc6) (w 0x42c45181731132 0x170a085c09f0fe2 0x10b42ca88f90ee6 0xbe445885290aea)) (q (w 0xca440188a91036 0x27c25584a30f1e 0x175419486430c8a 0x211c08585e50bbe) (w 0x5ce04f87f10596 0x5cc44c832913e9 0x27c08585df0baa 0xc00088f682e7))))) (q (q (q (q (w 0x1e3c200848f0c76 0x22c42bc80018946 0xca451186430c8a 0x211c08585df0baa) (w 0x5cc45187f10596 0x8cc44c4003813e 0x200c0b988a30006 0x2001c09f0fe2)) (q (w 0x2f5a000c09f0956 0x1254248817398aa 0x1cf43c4844f13b6 0x131407e81a90542) (w 0x1f7400086490aaa 0x14441a828901fe 0x22644618439013e 0x198c1ad835f1162))) (q (q (w 0x200c0ae80030cc2 0x211c08585d50bbe 0xe04f87f10596 0x22c410782f90c8d) (w 0x206c401890711f2 0x1fc40b1836b1376 0x42e001809f0652 0xcb4119c15d1005)) (q (w 0x1fc4028810b108e 0x138c001809f1036 0x12c44dd410b920a 0x1fc400086870652) (w 0x22c42fd80031036 0x42c451829b0eca 0x42e04f80511152 0x211c15fc163057d)))) (q (q (q (w 0x206c3f8810b05f3 0xafa085c09f0006 0x42c48242bf9036 0xa9c0638b7e8217) (w 0x1efc12e868d0f9e 0x230c1998bc31356 0x21742c4841b0652 0x22c4001818501fa)) (q (w 0x3fc33188990cc2 0x200c0ae80db0512 0x1fc40858051106a 0x840ec432d813e) (w 0x114461f86c50306 0x3f426282a10352 0xa2407f8367048a 0x1fc4401815d0872))) (q (q (w 0xd6e3ee8051106a 0x4c432980c7121d 0x3f432482130c1e 0xccc47c857b12fe) (w 0x1384291832906b6 0xcb445180010bf6 0xa2440180ff02ba 0x206c3f887dd0872)) (q (w 0x22c406d80031152 0x42c33188990cc2 0x1cc5f54001813e 0xe1c18d86b28427) (w 0xf2c1b0431b81aa 0x3545bb8b31078e 0xe4c0718638865b 0x2ec2b240e38bf6))))))) (q (q (q (q (q (q (w 0x113c1c389db0b62 0x246440a88d30f1a 0x13443a8874f0eaa 0x123c403435b8872) (w 0xd6e211835a86bf 0x4321b0c245135a 0x22f41b2c86d00d6 0xd6a1e3c0e51426)) (q (w 0xf1c59f435b84ba 0x5a419188031036 0xd7c1b0835b0f9e 0x14441a84e303f6) (w 0x146a0b4c3231132 0x21b40fe83ab0386 0x284c07185e50526 0x148c405859f02c6))) (q (q (w 0xc8c0b488a309c2 0x1f740008965108e 0xc454881b0fe2 0x198c33088b101b6) (w 0x13f2000c09f0216 0xe2fd84f718e2 0x31c071cb7f0f9d 0x5a6035886c8217)) (q (w 0xae408681a1052a 0x68427e41c3856a 0x2d6436541fb8726 0x13dc30e8279071a) (w 0x17ec59d435b89f2 0xf942f3835a86bf 0xd6e2b685fb1446 0x21b0c75109a1)))) (q (q (q (w 0x158a000c09f115a 0x109407f87df019a 0xb2c42382230366 0x22b402888350fe2) (w 0x26ec1228be0878f 0x22b402888350fe2 0x8cc63943cb878e 0xf1c1e58965108e)) (q (w 0x228c45680510fe2 0x102258c81b06b6 0x232436487711816 0x61426e86ed0de2) (w 0x8cc1b544bf8512 0x131625f8bd90666 0x12c429a83c71145 0x14d41e588a2878f))) (q (q (w 0x1fc41e382f90962 0x1efc61142f99036 0x1bec1018775078f 0x3f412980d51512) (w 0x188c48284b70797 0x14441a81b30fba 0xb2c42380ff115a 0xbe445884390fe2)) (q (w 0xccc30789e485f3 0x24141b588ef096e 0x206c3f8880302ba 0x131445185fb0512) (w 0x14441a87f10366 0x1fc2258c2f9115a 0x12c442382f9057e 0xf2a15fc09f0002))))) (q (q (q (q (w 0xb2c42381b301fe 0x20d43f887dd0872 0x15f217cc8ad00a2 0xc594886d0bde) (w 0x2d941e1807300d6 0x3f412980c7021a 0x47c07f88031146 0x20d43f887dd0872)) (q (w 0x58c14d88ad00a2 0xbe433188990fe2 0x94e31186611162 0xf0e4d088e71845) (w 0x228c0ae80e50385 0x14441a811f1006 0x94c4b28847115a 0x1fc43ee862305f2))) (q (q (w 0x198c44c86611162 0x404f82bf01b6 0x10e407f848a8003 0x6194800081b7) (w 0x232422789a30e99 0x146a0e1c9811232 0xa6c17042538aa2 0x3ec00042bf8396)) (q (w 0x1e3c2148ae48003 0x4c408b8113010e 0xd0c51742e18256 0xf2e2fd88a285f3) (w 0x233a1adc53506b5 0x1ae40c6ca5d031a 0x12c637082aa8917 0x27fa262c3a30e59)))) (q (q (q (w 0x109c3af4551871a 0x27c00088528ac7 0x11e416e8b048003 0x15f662d89da813f) (w 0x1a0439e87b7070a 0x10e442c81c31316 0x3f407f84b70676 0x275a31cc1850002)) (q (w 0x1f3c02b8b3504b2 0x18e40638b7f021a 0xb7c401818502a6 0x27c45688470fe2) (w 0x41a6833b120a 0xe8c57646398fba 0x206c30e86330f1e 0xd3404f46338bbe))) (q (q (w 0x18cc322463b8002 0x2bf424789850c8e 0x421c84b7029a 0x18cc4fa468781a6) (w 0x128457746338ae6 0x18cc32385bd094a 0x211c34388990866 0x7f2219c6390c76)) (q (w 0x318436a44a18aea 0x28841518189035a 0x283c37a868d0f7a 0x15a419689db0e8a) (w 0xcec0c286b30cfe 0x10e414484b701fe 0x27c451418981fa 0x41a68433065b)))))) (q (q (q (q (q (w 0x31943a444338a52 0x1d5c4ed8ab90fba 0x1b9c46988e7132e 0x61406982ab0dbe) (w 0x18ea252c4b70872 0x53425246338a52 0x11742578158894b 0x123c2528899093a)) (q (w 0x113c4018387070a 0x1b9c469899708a2 0x10e406982ab0dbe 0x443585030c46) (w 0x9bc4914159830a 0x53c3e78079086a 0x54c144833b0dd6 0x1fc46188803140a))) (q (q (w 0x206c423818502b2 0xcb417d80010c66 0x14a4000834d0866 0x234c473857c82b3) (w 0x216415386810dbe 0xcec07e82890872 0x1cc0b4432d896e 0x31c095810d0226)) (q (w 0x5a624a8153065a 0x62407f8803091e 0x22b4281834d05be 0x100c3f8818510d6) (w 0x211c451865f1132 0x10ce0ac86590002 0x12540a7810b0659 0x6240a980ff0dd6)))) (q (q (q (w 0xb7c40182890676 0x100c3f8843305f6 0x211c4518899030a 0x196432f88ad10d6) (w 0x140c000834d02b2 0x5662ca8b228217 0xcb43c780c70da5 0x123c24a898502a6)) (q (w 0x1fc4482818901fe 0x22b428180fb1006 0x25940c2800110d6 0x17542ec85f502b2) (w 0x8bc2df44338a52 0x18f450285971972 0x17642ea85290866 0x200a219c5f51036))) (q (q (w 0xb7c0c480ff02d2 0x18dc44c84030fe2 0x614219865f0c6a 0x2594456886b1146) (w 0xd34281810b0bea 0x11e416e410b8002 0x34c0a68afc82d3 0xcec25f8bd885bb)) (q (w 0x622219c7e90807 0xd2c0c4c7dd114a 0x142c21c86bf01aa 0x19142aa848f05ba) (w 0x19642fa84390c86 0x183224ec001096e 0x12742ef816982d2 0x19642fa8001069a))))) (q (q (q (q (w 0x17d46598890893b 0x123c35f80d50696 0x17d432186450aaa 0x177c322856b0cb2) (w 0x10e429f849d02d2 0x17d40858001069a 0x3ec49d449d8cb2 0x16f224ec49d097f)) (q (w 0x11e4219456b8b32 0x129600082fb094a 0x129625280fb0a15 0x224407d84770865) (w 0x10ce00084030002 0x10cc44780fb18cd 0x10ce24e810b094a 0x12fa24ec93d1349))) (q (q (w 0x100c45444338866 0x42c21988471146 0x82c2e2410b8002 0x2fa427c83b90867) (w 0x2fa410884f8894b 0x17ec2ef85e11446 0x15f629986590ada 0x129629984a51471)) (q (w 0x15f4000834d02d1 0x42c29985fb0cb2 0x2fa421984f88afb 0x190c25185e7085a) (w 0x14d42b685fb0c8e 0x10b42b5878e8867 0x179c47584ab0946 0x10cc1988a0517d2)))) (q (q (q (w 0x14d440d856d0bf6 0x1922219c57d0216 0x276a2b5c61d0946 0x1edc5ec8a030e2e) (w 0xcec25b86ed0e7a 0x21b436081a28b7f 0x2d94039806b18ae 0x6a40638153021a)) (q (w 0x200c3f880fd0b7e 0xb7c14480fb01fe 0x14d4219865f1132 0x138c2be886b108e) (w 0x41a684390216 0x1ce07d82da80d7 0x269a035c06b106a 0x42e329864f066e))) (q (q (w 0x27342c281ab0a31 0x276c4d28655072e 0x1cbc37a88d311ce 0x10ce19d84b70e72) (w 0x1a342becc590f05 0x18ce28f8b068b7f 0x1f9401f80f50ab1 0x11e453b818503b2)) (q (w 0x223c42d889304b6 0x12dc25e84bb112e 0x4311843908ba 0x1cbc46987390d9a) (w 0x18d616e87e68ab3 0x2bf231bc4390d7d 0x1cbc47384b71892 0x30d231cc439089e))))))))) (q (q (q (q (q (q (q (q (w 0x18e444b8a770a5a 0x18dc2aa86430bce 0x17d40c282ab0ad2 0x1ce434686cd0c0a) (w 0x41cb8439089e 0x11e425b86348c77 0x113c2ac863b111e 0x2dea2acc0010872)) (q (w 0x11e441f463588f2 0x76401f80608c77 0x1d140a786cd14ee 0x6143ee845d0d0a) (w 0x2cc201fc25b096e 0xfe3ee803f008a 0xfc31ec4791079 0x18d4200863b1952))) (q (q (w 0x10e406980d5019a 0x1f9a32fc5030002 0x223c23c825b175a 0x1a3415581851142) (w 0x156439c82fb0e1a 0x421c865f089e 0xaac31c85688ab3 0x10e422787390d1a)) (q (w 0xf0c56e85828cbf 0x226c2c3841f1266 0x134432f81851142 0x27ec25b83751572) (w 0x24643a8872f11ce 0x113c39c868d18b2 0x1b6a2c1c0010872 0x15a42c385cb051a)))) (q (q (q (w 0x224c44881850636 0x160c44b888f10b6 0x62218dc439089e 0x100c44841898806) (w 0x40c4c1890ad3 0x80c3df897a8b07 0x19fc37e84b70676 0x2284447889b01fe)) (q (w 0x43118583113a 0x160e3ee80cd01aa 0xc6a343c429015d 0x128c25585590b06) (w 0x5a218dc06b091e 0x18142fa834d0a5a 0x2ac461f41698002 0x1efc3db86ab1232))) (q (q (w 0x179c30781708ab3 0x160e21288a682e3 0x276c54b893302e5 0x1e243db87dd18de) (w 0x96c0e186c50e7a 0x12dc24a84910b06 0x5ce0c280010872 0x70c2c1c7890b59)) (q (w 0x225c448825b0b0e 0x1554307863702e6 0x421c86470c8a 0x2ae4022832c82e7) (w 0x239c46984b713b6 0x11441c287dd0dbe 0x61415586e7132e 0x101465146378872))))) (q (q (q (q (w 0x224c448825b104a 0x11441c28637112e 0x1e344cb87dd089e 0x1b9437389a111ce) (w 0x5cc17d82ab0dbe 0x17d43118439030a 0x183c39f41738002 0x101632386450aaa)) (q (w 0x5fc022868d0f05 0x113c32f89fb0e72 0x2db44fc46378872 0x212446981d9004e) (w 0x1e243c380570d9a 0xfc42d680af0f26 0x19043cb855507fa 0x1f2c12d885f113a))) (q (q (w 0x12dc00085870d5a 0xe6c2df43f19142 0x183c32789e30f7e 0x18dc24a849107e2) (w 0xbec502821d0132 0x20043e58155080a 0x96c25b85870d5a 0x217c450888f1136)) (q (w 0x5a40b9889d1022 0x42fa806b0872 0x1b3463741698636 0x16345d9876916ee) (w 0x10142a48589007e 0x33406a8439096e 0x96c0c280d30fba 0x1e442d841738002)))) (q (q (q (w 0x96c01f841b0b12 0x1c145a3403f896e 0xbec01f844b0eb2 0x32a412d863d02e6) (w 0x421c85030c76 0x33406a80d30bea 0xfc620188a6807f 0x96c0b985870809)) (q (w 0x1820b9c4b70002 0x1d4463781d909d2 0x5cc17d87590d8a 0x1f7406680d5096e) (w 0x412d818501a6 0x62422583f10ad2 0xfc31d80010bea 0xfe035831b02d2))) (q (q (w 0x191c0e185550b05 0xfe23a803e80c3 0x1f5a0b4c8cb162d 0x208c4188479021e) (w 0x178c419882d0002 0x5ce06982da821f 0xfe035803f021d 0x2aaa087c41d09a9)) (q (w 0xcb20c4cab90f32 0x61432f849501fe 0x16c42c48bd68387 0x1b243c689db18de) (w 0x133c36f86e511a6 0x61412d89950556 0x2db419b8ace8637 0x1b944698aff0e6e)))))) (q (q (q (q (q (w 0x156c21f82a70dbe 0x1a3c0b48387035e 0x10e426e85871322 0x125425b818904b6) (w 0x6be0c2865f0922 0x12dc0c281890385 0x3ec28580010fba 0x17c0a48a908387)) (q (w 0x6b433f8b44865b 0x288407e8c6f06a6 0x260446a86c90e0a 0xcec15386df0dca) (w 0x61421c828910b2 0x223c42d889304b6 0x196c00081c3112e 0x280a0e1c03f00d6))) (q (q (w 0xce40d68a770d4a 0x26043828c6887e3 0x19fc5a282a313aa 0xa240c2825b01fe) (w 0x11e442243f187e2 0x10162c58c768807 0x35425b818907e1 0x6260c287dd019a)) (q (w 0x224c00087dd07e1 0x420181890cb6 0x70c31d80cd01aa 0x14720c4c03f00d6) (w 0x2f0c3df83f70dea 0x3fc07e841b0b12 0x10e442c833b0902 0x20cc41188310002)))) (q (q (q (w 0x116c4158513105a 0xfc32d818902e6 0x8744b1403f80d6 0x1c120b9c1fd0802) (w 0x8041ac83731092 0x70e30f8cc88313 0x10e407c80f50311 0x5c408588a68313)) (q (w 0xbec18186450c1e 0x276a085c8670bea 0x1cf43a8876318ca 0x6240ee824704a2) (w 0x22ac43385590216 0xb7424a848f178e 0x53407a80f90872 0x306a085c4b70002))) (q (q (w 0x193c3298b830dee 0x5342ac8ab902e2 0xbec18186450c1e 0x3e407a825b0312) (w 0x42c5e3848f092a 0x17d421c814d05ba 0x42e3ee8001096e 0x16142c38b110fd1)) (q (w 0x1fac06d87e88403 0x1bd4629850081b7 0x18e439c872f008a 0x123c227865f13f6) (w 0x10e417d82fd0c8a 0x36a1b9c7dd0002 0xd34085809f08f2 0x14e400084e30bea))))) (q (q (q (q (w 0x15ec0b98c7881b7 0x1914323861d0c3e 0x20c417d830305fa 0xcdc60a410b900a) (w 0x1c143a8835509aa 0x6240ee824f04ae 0x3e407a829d0216 0xb745e3848f092a)) (q (w 0x12dc2718439029a 0xb6c41887dd0002 0x17d429c80db1066 0x24e4307837281b7) (w 0x6a438287b706a6 0xa2419d80ff01fa 0x1f7400084b70872 0x6d41cd87428217))) (q (q (w 0xfc06d8af482e7 0x80c3df40db80d6 0x1fac10087e90caa 0x19fc37e84790fba) (w 0x188c04f833b01fe 0x33406a85f5069a 0x425b80d30fba 0x288204fc4030a72)) (q (w 0x162c0d686550dde 0x27c16d41b5968a 0x1bbc4bd409f81a6 0x27c482420397b2) (w 0xfc03580db01a6 0x195458f88a6813f 0x6a437687b717b2 0xa2419d80ff01fa)))) (q (q (q (w 0x12dc27180010872 0xfac2d740db8fba 0x2bf43bb89770eaa 0x19f436b84e5178e) (w 0x188c21c833d06a2 0xbf418187dd096e 0x484588429d8002 0x1edc2678a8a86e7)) (q (w 0x161c4bd89ab127e 0x2ecc57e43eb84b6 0xa741a886d70b12 0x1b5c5d9844e86a3) (w 0xbf40d682a10b12 0x288455c86550606 0x1c1437687b706a6 0x3fc10180fd0352))) (q (q (w 0x36c12d82890676 0x12dc27180010872 0x16cc22840db8fba 0x10e4350872f0212) (w 0x26941818a2887e3 0xa721fbc8e715fe 0x1f74181834f18ee 0xa76000833d066e)) (q (w 0x95c3a886d71831 0xcf414e818903ba 0x3d41f883f7066e 0xb745e3849501f2) (w 0x12dc0008439029a 0x1edc4bd40f58fba 0x3fc1b981a9105e 0xcec3fa897901fa))))))) (q (q (q (q (q (q (w 0x20cc07a87d70512 0x10e422d80db1062 0x12dc32d84e3069a 0xd4206dc7dd0002) (w 0x1f7425b84390606 0x3d6000833d066e 0x30fc1c1801b0005 0x224415084e108a2)) (q (w 0xcec07f820301fa 0x20ac27180010872 0x3e629c889310b6 0x1bb45ec82a10c5d) (w 0xcec07e80ff0352 0x3e425e84bb0512 0x225c415885b1126 0x4311843901b6))) (q (q (w 0x6d206dc65b09c6 0x1f7406680d50cfe 0x21bc55c40f9896e 0x3fc07c854d0a96) (w 0x12dc0008439053e 0x19544bd856481f3 0x1c0c46988e713b6 0x35421c80f906a6)) (q (w 0x96c25b87dd019a 0xb6c000833b0002 0x241406d80d30806 0xfc04f80db01a6) (w 0x302c627403f80d6 0x3f445b80ff089e 0x1c1446989191192 0x137421c83530e06)))) (q (q (q (w 0xfe01f84be813f 0x281432281c30c8d 0x3e61278b4481b7 0x2f8a0c4c6cd18a1) (w 0x234c4c08849116e 0x2f1c1ac87030e0a 0x21c1ff41a98872 0x15e41c684ab085e)) (q (w 0x70e0bf82a2836b 0xc0c17e840500c1 0x1254248831b05f6 0x10e40c2865f091e) (w 0x24fa030c00104b6 0x77625b89bf142e 0x80e1d18429195d 0x18445185fb0215))) (q (q (w 0x96c43588ad0a06 0xd3426386711162 0x2db44f340618002 0x6a4469878d099e) (w 0x125424886df0dca 0xcf407a86370afa 0x161c0d7817307d6 0x10e425b80611152)) (q (w 0x96c43588ad0c46 0x32ea030c0011162 0x20d40308903007e 0x18601f806b108e) (w 0x38a07ac49d1451 0x54c16f833b0c36 0x34c3f880c71006 0x22c4030834d096e))))) (q (q (q (q (w 0xfc000884700d6 0x211c03080d3120a 0x12241bf4061807e 0x22bc152406b8186) (w 0x1d02061c2890676 0x14a426240e38a6a 0x5ce2fd8cc68217 0x5620d4c60103f5)) (q (w 0xddc40741598a52 0x7ee1028ab6835f 0x332a14ec60715e5 0x2af4277429f859e) (w 0x36e2fd80da8543 0x300216ec54712a5 0x55c23d42df8a8e 0x1060c280408637))) (q (q (w 0xb821a7c5fb11dd 0x17dc25242e182aa 0xd4e5558ace86a3 0x284a1b9c1af113d) (w 0x15fa1bfc5ff065e 0xfd41df83bd1982 0x69455e829303fa 0x13d43018007042a)) (q (w 0x17ac32485f108b2 0xad42ff84a90572 0x2d8a0d2c32f01da 0xabc51143bd8c0a) (w 0xe3436543f18ada 0x2c2c319861d07ef 0x2c242b683f102b2 0x14b430285f50cb2)))) (q (q (q (w 0x8d40fe440389c2 0x18d221fc5c50b7a 0x112e32c8a830ba6 0x96c4bb85891355) (w 0x2ecc200844b0fde 0x114424883870d02 0x12dc3f58439089e 0x96c0ee444b8002)) (q (w 0x100c09087ef028e 0x112c3f384e11622 0x10cc07f80fd0fa2 0x14b423a84790fca) (w 0xd3421c845b0c0a 0x486000833b0fba 0x1b5414782eb13c9 0x1dfc0c381810cfe))) (q (q (w 0x16f41228555013e 0x101c2c2858f0d8e 0xcec25b80ff01fa 0x13740d986590002) (w 0x1f9c5bd84270fca 0x174c23c87e90fd6 0x11d429f86591506 0xfc07d81210fba)) (q (w 0x109c405843e813f 0x190c1f28b7b0bce 0x17d41978a830ba6 0x196429f84790faa) (w 0x3ec04f81818ada 0x47c3f2409f807e 0x1fa43f587e70fde 0x10e425b83ea823f)))))) (q (q (q (q (q (w 0x1efc2e788b883bb 0xa3e2c3897b14ce 0x1fa43f781dd1209 0x27c000833b08f2) (w 0x1cc01f80fb0242 0x26440d68c2c80e7 0x171c30c89cd1816 0x187c250409f8b96)) (q (w 0x48650286450c8e 0x77621385990b85 0x10a175c8410575 0x423c80438fd6) (w 0x102039c07301f6 0xdc2201c9a10d92 0x182203c6431756 0x10fe03988ad00a2))) (q (q (w 0x1922225c5e70c91 0x114424783831432 0xe0c653447b95fa 0x1ce43a2845108ba) (w 0x161c3da44818872 0x1cc65d44898b12 0x100400d8c4e893b 0x15cc170878f011a)) (q (w 0x17ac32485b90aea 0x2a3408b82bd14ea 0x22b424781310256 0xb8619785ff10d6) (w 0x14145c287810b25 0x13441638409044e 0x239c3a889a50caa 0x1ce439789190dea)))) (q (q (q (w 0x54c17089fb089e 0x3f407f880301ca 0xcec21f8439096e 0x1cc45884e3093a) (w 0x1cc24e89010002 0xa84660886c8943 0x39419788bf1426 0x1284167854300fa)) (q (w 0x1cc21f85ff1162 0x27c49c42cf893a 0xe1c37a88e70e6e 0x1ed439c872f0e6a) (w 0x2a944fd844f0802 0x3941978bb5091e 0xfac07e80ff02a6 0x10e444c8671096e))) (q (q (w 0xcec21f886b115a 0x200c2d184e3093a 0x1cc00082cf069a 0x27c23b849c813f) (w 0x22b40288073106a 0x2a1427b409f80e6 0xb3e21c84e10866 0x1924473860f1271)) (q (w 0x2f1423d848f0e5e 0x425b833b0872 0x11443d989a488f7 0xf1437a8383058e) (w 0x53c3e780790902 0x6cc4b7839708f6 0xcec21c82cf1152 0x127440d829f106a))))) (q (q (q (q (w 0x10b400084b70a6a 0x228c2b685ff0ad6 0x1cc21f832f013e 0xb1e24e8101120a) (w 0x10cc3c7820308a1 0x22a42e981b50a46 0x1e4338843907d6 0x22c425b861b0f9e)) (q (w 0x228c14f8835058e 0xd3440d843f013e 0x1cc44c80010676 0x1ce24e8477093a) (w 0x158a04fc183054d 0x80e294810b149e 0x3207ac0f506a9 0x27c214fc0070406))) (q (q (w 0xf12163c0d10fba 0xe8c08582030096 0x12e213829f072a 0x1fa2085c29b058d) (w 0x61c00e804b0f5a 0x174c06b8b7b070e 0x196414d84491506 0x2ec3f387d70a7e)) (q (w 0x12e085818101fe 0x5544d7838717e1 0x47c21980d7065e 0xa6c06384390fce) (w 0x1f043e880ff0176 0x12dc3eb833b0c36 0x35a085c7ef0002 0x80432a87bf0312)))) (q (q (q (w 0x12dc3f7825b0536 0x35e07f80bb0676 0x35c08f852d0215 0x1f742fa80fb0fae) (w 0xfc5ef80010096 0x26ba01fc47900e6 0x3184187404b865e 0x1a441aa824704a2)) (q (w 0x1c2c3de833b029a 0x188c3f880d307c2 0x12dc41a88ad00e6 0x14a421940d78002) (w 0x7422687ad1152 0x13cc1708387030e 0x20d4063843902a6 0x2ec030829b0202))) (q (q (w 0x440180ff00e6 0xfc44c80d71146 0x123c58e86c48217 0x13cc025838718a2) (w 0x96c30d87cf02b6 0x10e4451810b1162 0xa6c0808073018e 0x12dc19d80ff0bfe)) (q (w 0x20d406b80611006 0x12e01f88990002 0x1e3c0ac85df0061 0x1384219855109ee) (w 0x403980c70872 0xc62b6856b0a6a 0x75436188d517dd 0x7401888a90366)))))))) (q (q (q (q (w 0xcbc0a984f30046 0x17fc14d810100e6 0x200c25b833b01fe 0x15459b40318002) (w 0x8c411784870276 0x2bc05a8085050a 0x6d43c7809b0852 0x174c3e7815300f2)) (q (w 0xc445886710c36 0x200c02584f30036 0x18414d833b01fe 0x41a680d70202) (w 0xfc41a8899096e 0xd72018c07308b6 0xfe0a784230cf2 0xc2025c09b0d0d))) (q (q (w 0x131c482405588ea 0xc6080803100c3 0xc601880551975 0x8f202acc2111c5) (w 0x1e619d858f1462 0x10a06bc2eb0061 0xc403980d701a6 0xdea000c4790002)) (q (w 0x1e744ce839300da 0x1c6c160404398ea 0x17d416881790086 0x42a28073018e) (w 0x1b5a000c4790062 0xa82021c257049e 0x1440184073865e 0x1ca000c001115a)))) (w 0x6140fc40318bfe 0x260446486f880e7 0xd7830a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,626467786025566774630070681732),(2,8412530502476195242009),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1008886589873487968),(20,128450877253388956818538501),(24,9334881263145949929620),(27,887308094182588581),(31,4169401060404111065105),(32,886454532439467931273647169540),(33,15089945617330784911409),(35,1468220762757849127),(37,7637672709877039988872),(38,9076843046387410083975),(40,1116985623434682453),(42,115465624150921100168511526),(48,1843224),(49,19948751844240868136501252),(53,117661972979867),(55,8043699247229109936261),(57,250079908047615781915729231880),(60,463922443028152367),(78,6862963503626974257287),(79,11363433067675876753413),(81,113260906021007),(82,75869098218849482701185192),(88,7674638250120938897544),(94,1531277205727518788),(95,1531274456545263635),(96,12081062043),(97,292766964685078548),(107,1032519373351505834276999733268),(109,9445872502353861918882),(113,132506520756388),(122,28412155116929533650141204),(124,122105677222655503727239217),(131,33853944789819434383802372),(135,12986944728737727643665),(136,1080994217999442092),(140,75564874335441879278280851),(141,8043649713130834190482),(144,77380587606848379209236642),(146,66800826099900788803485832),(154,8228238752157246062732),(158,10330613552982870097937),(172,1108018014988288207),(180,34156213174254881670037540),(182,210014908588079),(183,1585320401323024416),(184,115461677160245954446368862),(185,9335137994716478775460),(198,762659319474357767117593583620),(199,10773348927599370608644),(205,34155733495824480477544465),(209,810742502202318980),(210,139102516609205),(211,1026919682362613892),(212,1044961022799421573),(215,32039670540121858879045636),(218,139103590523025),(221,77378373745326615426252959),(225,11363464594523139973161),(226,95668787273862),(227,126455515512999),(228,126455515504774),(235,633901773675207330947912835234),(238,9445818460806728515759),(248,262474118076930293647676858374),(253,37480832969660160073408558),(254,102266259734690),(265,101165808427141),(272,11363649242107861958661),(273,1337625720956297257),(274,170427658133519),(276,1216014784571498502),(278,128452426897000134244352014),(281,136352395174041),(286,1396172513696170031),(297,74357793388417197140197542),(305,277330607695589446404865884176),(316,1085473625552068770),(327,508963389050437670),(332,102266662445202),(334,8560329703775375245478),(336,73751411801025943365296276),(342,4612122914324849532953),(343,604186074354943536045479108789),(346,846777897163456660),(349,761166616981053492),(351,1116994422614433833),(353,32038969451239472898449412),(354,633883637721679606424112726175),(361,9187325324955051303060),(365,136900472274968),(366,309519165997544756919495245870),(367,279807395833728110513388732462),(371,37480611406062145702838309),(372,170428396429350),(374,4612122919274463871008),(376,4612100385331395133472),(377,633883637721715640168799756436),(378,105015844151461),(379,9076897086833086128283),(380,9224241334949502165151),(392,436899197338763296),(394,9445602261633315627153),(397,477901681466855204862901346459),(398,5192923329041194570882719658877090),(405,10330415389651463372805),(406,19646815640836177815306257),(410,37480611406061045989883941),(420,12886466718),(421,3984960646211776618500),(423,42540427933786269572692149901135708319),(424,633900564638779330363789836456),(425,59152937974807478921969944492704645156),(429,77380587593330981445533858),(430,11806425167262682431505),(431,9335137996365948010660),(432,1873550777609060432),(433,29319919527918514005606420),(434,74960189938586196898889860),(441,462804790350093481308189430282135533568004),(444,138554573168781),(445,887298196832829572),(446,896305396087570564),(447,139100570427539),(448,124804368744580),(452,10920936384940078211079),(453,1459221259950268420),(458,1026937276964839556),(462,1468220762757849094),(463,1468229558850871302),(466,8892375592454162030727),(471,9076838537839242788999),(475,8117414157133750108307),(478,1139547611097522360),(481,1860048775423967270),(483,15939599230480971186214),(485,139104865919076),(486,15053020595190753755202),(488,923326993851793540),(490,932334193106534532),(492,986377388634980484),(493,80273342496875),(498,9445872508951535780027),(504,42540427933790804815601318963568910517),(507,1031444175261311141),(508,12544240884268098854917),(513,1052373858783932616013489971204),(514,279808000481105357465559973932),(515,348491185633614272747026863485177120096416),(517,77380144848956866029813934),(518,8560118009301034107025),(530,3800484189479333339156),(533,8892371093253319286929),(534,136355616866513),(547,131957436039342),(549,9335151509363719110844),(555,125359158239381),(575,71635976111166526131118240),(580,4169464099250867585028),(581,960734561463297069618152284164),(582,9224371956933029675167),(585,1711436585126027349),(589,15385147574503101579341),(591,168797668150216573936684183442075429158916),(600,1265544484197007380),(602,13577312605487772336145),(614,1612420065151172646),(620,32040223973969267557703701),(623,756685010740740136),(627,62871780364728738858016904),(629,4612235513113841639501),(630,9335133495515032559788),(637,1062977070777794724),(640,6287809440369762416709180925820934),(646,1612349146650951721),(647,7674638263316085088398),(648,131955757547545),(652,1071984270166769830),(658,1040457421158785193),(679,1135037413527748780),(680,9335151507164830122189),(681,623996137740766995190251774107),(688,136904633532440),(689,9445818460808339382448),(691,13429734148748914294828),(693,1139544861982810300),(696,73753367372096930460377261),(703,1080994217999302828),(704,1135039063399170220),(718,131957436235982),(719,1031430429688086681),(720,131407076245678),(723,4612194978517433884692),(724,519970234150792705786515481399957096087596),(727,15680241429891399680048),(733,30528513261090075635253253),(745,140754468692149),(778,9335174032860353331369),(781,4169401061503622692881),(784,1040432680804884615),(788,4612122918174616723516),(790,1711436585126035516),(793,9003096605238333579428),(803,1153060608667254972),(805,11363577188362316300313),(806,2398355975300804935697),(811,12581165902558564524052),(825,3449113),(826,4612122919274463854624),(827,1769950938648330244),(828,1445708812874547232),(829,626470506219192748801013309585),(830,1751958533056086060),(831,1823994134176776196),(832,1842008532686258180),(833,636377351706831180216216756393),(834,3579082729299630407712),(836,124825649438156246720233486),(837,37782695435645196773670965),(838,3547445),(840,11806353092076257017881),(841,3318029),(843,3350799),(845,3481873),(846,3547409),(852,3514649),(853,3547417),(855,1026918033095172228),(856,1117015317564457119),(859,3318049),(861,3252517),(868,3481897),(870,3547433),(871,1585320401255964704),(872,136902083264576),(874,1819512527466643500),(875,1842030525603495980),(876,14499618272979467206722),(880,2531609),(881,1531274456545517588),(884,136902083084313),(887,3137847),(890,3547447),(891,14942340130748496445506),(895,6896281739058667973788143892611076),(896,1026900988382969956),(900,131957436063918),(902,3547457),(903,1153060606586691772),(904,30528992813381748808515604),(905,3252551),(906,3318085),(910,954843394345042004),(912,864771401797632064),(913,1134987379439861884),(914,14020088513050473963612),(915,1080944183911415920),(916,963850593599782998),(917,1035908187637710950),(921,869298644079460514),(923,3481957),(925,106115557081250),(931,684627416702812184),(933,574473094822490829554969542788),(937,13209264933140576059430),(939,3514721),(942,422001312409900257559334009408367641116678),(944,4612194984565821636688),(947,73753035317191154129739940),(949,477902286077402023408285507729),(951,3449191),(952,3481959),(958,77380587593330982384902306),(962,15053047628335000698926),(965,3023157),(966,3481969),(967,136354073264332),(970,117660697501782),(973,76473745654667421699965096),(975,1139516821281816738),(976,1026940575633997924),(977,34156139337704901708029969),(979,1391671665264181284),(980,9002857885867424759941),(989,42540367064263657467487033707833065631),(993,12953329680),(994,14020088513049064480837),(1001,262469584900308688262932873220),(1006,67),(1007,1333088032240345093),(1014,1040433780048076967),(1019,1531305793096949828),(1020,37783433282889047305846804),(1028,1333156202162733064),(1033,27808430103891370167140360),(1036,130857387729111),(1038,633901773785977887723682726069),(1039,2892073),(1042,1612350795918647366),(1052,563000535318757408),(1057,12987070831177568526368),(1066,633901773675207329297907171490),(1072,633901773084911518939671339176),(1073,869296994543485073),(1074,218257487503364),(1076,12987016787981905371153),(1078,136349240836228),(1083,981901280825409620),(1091,15089914069593136472110),(1098,1008926177124515936),(1117,2892057),(1119,846777897163497605),(1120,210015110283326),(1122,210013029818430),(1123,77682376285845571971129479),(1124,3416421),(1126,108313439240333),(1127,1387155418501259289),(1128,8560158544446727987336),(1129,3383639),(1130,3383607),(1131,1400670067352027156),(1132,3416445),(1133,1589839396126556220),(1134,37783433354953239219109968),(1135,4612172460519766794272),(1136,131401304367238),(1138,12544348973408069525524),(1139,3383679),(1140,3137917),(1141,9445872513900143747292),(1142,37783433377478385121067088),(1144,101715093749800),(1145,16443154556),(1146,9335174030110769250488),(1148,869299742987010207),(1149,1253460),(1150,136899398893592),(1151,688152),(1154,786456),(1155,633898145016036472503902929055),(1156,14942340134597927993410),(1158,194071990485086),(1160,1860053722890649650),(1162,138548666662999),(1163,968365188880334983),(1164,3416405),(1165,29319919527918515348176916),(1168,9076843046387410722982),(1171,419245490366227132707577839303655550033940),(1173,210015110414430),(1174,1040432680335081607),(1175,3449173),(1177,1720442135448969310),(1178,4501501006575768682534),(1179,210015110414398),(1182,3137857),(1183,4058707070319363227680),(1184,4501500985682430394400),(1185,7748182559213894889247706624573484),(1186,176475777417254),(1187,1121523316177813670),(1189,1112492474403037332),(1191,12080848948),(1192,175926222913568),(1194,815244452025278612),(1195,1387137825039876101),(1196,14610298741271156064322),(1197,3023207),(1198,9445872508951536042172),(1199,1153060608666992819),(1200,16980549716),(1201,262470492037476332793191841836),(1202,16980549684),(1203,1720442132025958439),(1204,67077121941551),(1205,968383332164452484),(1208,1612350795918647337),(1209,1153060609606779061),(1210,210013231210558),(1211,123314603042287727034376258),(1215,9335097462319832473764),(1216,3416373),(1217,1153060607593439420),(1218,1153060609002676412),(1220,25692699239112873404039188),(1222,1253462),(1227,3514709),(1228,9445854497302006636713),(1229,72846340790327503502999688),(1230,76473118411300978417803400),(1232,3383655),(1235,33551491928950896100589612),(1236,1531270607113969684),(1238,1116998822943662096),(1240,77380144857964063808397509),(1242,16644759636),(1243,13577312605488041033805),(1244,8892199939422498898056),(1246,3121461),(1248,1391681012522254396),(1249,12987070831176964505632),(1250,292766964684947476),(1251,210027525054511),(1252,208915598639164),(1253,131957436039345),(1254,170428664791078),(1255,292761466791313440),(1257,9076883579334148350118),(1263,1387154318989631508),(1264,3449175),(1265,36876406926329292692013126),(1266,549490835746865190),(1267,61147003104704680988997221355635703874),(1268,1711498158918287452),(1269,623995533130310267332200071364),(1271,1914091971422290000),(1275,169328817643556),(1278,139102919516319),(1281,170428463489062),(1282,139100905914530),(1283,13134545706772720951337),(1284,4501442454832206561312),(1285,1724931989905834064),(1286,29319919527907518889558048),(1289,1098981675520925843),(1293,4612122915425703477313),(1295,208915598770268),(1296,170428664815654),(1297,9445872513900143747260),(1298,106113677852696),(1299,1022420481855627428),(1300,19647332235247982129446932),(1302,7674638256169192398983),(1305,633901471333153050184327495884),(1306,1031425481885761669),(1307,1612349146651205670),(1308,9187541525778134745284),(1309,8117414159882596286597),(1310,136903559659604),(1311,32038895677780574549164076),(1312,4612194975767178092576),(1313,40546159957512829663711936759556907028),(1314,9445602261634255175839),(1315,11400650838089163833364),(1317,10921269684298993442854),(1321,8781650092015765151889),(1322,1787965337157812228),(1324,117658348167263),(1325,8117414171977224282252),(1326,1387155418031357977),(1327,936845490254913669),(1328,1783483730447679532),(1329,37783433354950489835978772),(1330,15200680126069894455316),(1332,14610298737421724516418),(1333,9076870068535266418886),(1334,77380144655275690485457056),(1335,15385147558010427047996),(1338,77380587498732848476881044),(1340,7010550965916021244049),(1341,11363577184513824161817),(1342,9261364533069014925476),(1343,227055459901478),(1344,1265547233580154912),(1347,6494033124651959435400),(1348,1751936540138848260),(1349,1878051627853299732),(1350,125355601207437),(1351,208915598762076),(1352,14508622630536774728974344),(1353,1540284404713824326),(1354,12987016787981436035104),(1356,3137817),(1358,118209647992979),(1359,12987070831176427241489),(1360,1711436585461653596),(1362,139104865722574),(1363,13429734148748914294845),(1364,126041880375618785197236244),(1366,1878069770868924493),(1367,36876406926330942429200416),(1368,10330559509787811454981),(1373,25636356155),(1375,107606942186589563183054925),(1376,11363649242107862130708),(1377,8892375587506359509128),(1378,14094897806459651350560),(1379,1441220604597854240),(1380,136348636086288),(1381,76473782561666368001245357),(1382,1531274456545304595),(1384,574473094822490826252609454212),(1385,1720442134375030846),(1386,210014103388219),(1387,8043748802220791185540),(1388,2271899778577775274351287710793772),(1389,7707949547534089733677800754200668),(1391,14905446628855839596585),(1392,995413179688255574),(1393,981902380337037398),(1394,9150521906050125414545),(1395,1135043459968409693),(1396,76473561164703735578198178),(1397,12986944723789791100945),(1400,9445602263833815416977),(1403,1098984424299995299),(1404,8080520668986331005068),(1405,74357498236005667501834374),(1406,29319919527918515347783700),(1408,4501501003276764282912),(1409,72845455265533977341075596),(1413,1121526065091354820),(1414,1121523316177084485),(1415,1657421977235603564),(1416,1121527164602982497),(1417,9445854496202428293304),(1418,77378373745327715944513681),(1419,1603340847884836900),(1420,9224493560170953719986),(1421,169328817643540),(1426,8301967182757513920671),(1427,1071984270166999255),(1431,1535760461839106067),(1433,9187347846801680384148),(1436,609139043437913678975786860679),(1438,1720443783642538049),(1439,477901681466873220910678270105),(1440,8191286718314249969799),(1441,139104395829441),(1442,14905446628856040955950),(1444,9445872510601273245907),(1445,1071984270166909094),(1446,1135039063399170237),(1447,37782916774054983438344217),(1448,4058720597062372016160),(1449,7674768869354546274440),(1450,8892253978219376681096),(1451,9445854497302006735029),(1453,77380144848956864486310063),(1454,990898033041555609),(1455,1112516666678870180),(1456,11363577188362718978073),(1459,98967322140813),(1460,96718677692073663508422681),(1463,32039854985043497655459884),(1465,4612181467719021535264),(1467,15089819494550180372486),(1470,14020088513049064284205),(1474,1468229559052197894),(1475,846777897163415699),(1477,7121298999747529801873),(1478,10330361346455935025169),(1480,1130538761300140230),(1481,40546159957512829663820024801894563925),(1482,14093875484396838723671),(1483,1720443784515035223),(1484,1139548706112372898),(1485,131957302001805),(1486,828755250907390100),(1487,1585320401323090000),(1488,9445872513900344942780),(1489,9261364524271848161428),(1492,9003096605238333579460),(1496,4612122914324513988628),(1497,123314344747336099095494722),(1499,252559716987521837668862312452),(1500,262463237744553761983627837444),(1501,210469454010749894714980565017),(1502,8412679160296561352741),(1503,596758434119235748101247860910),(1508,262470492037476332790507159556),(1511,122113314174702019414401056),(1514,1067474069577007252),(1516,1396172513494868009),(1517,1720443784716410942),(1518,9003096605238199337156),(1520,463926290513526825),(1522,15033172055),(1523,10920688686960707051537),(1526,841827035218026043280617537557),(1529,1603336999258267693),(1530,2150190453584401461496005454520324),(1531,1396172513494843433),(1532,1112492474403037348),(1533,4612149942519683522601),(1535,210014103650369),(1537,1400679964164538406),(1538,170428463538214),(1539,1720442134777831503),(1540,277331515939669825596911108140),(1542,2292174757820739162940200808988716),(1543,2150098843603384418182525842767876),(1544,25636487227),(1545,67102504206532578171412634),(1547,1720443784716410974),(1549,1819512527936544812),(1550,15385147574503235821645),(1551,70126183868677649702387846),(1556,218258897125380),(1557,119989023840511190087385094),(1559,1842020080779673604),(1563,945862663575195233759448121438),(1564,3689691126247949647876),(1565,10920981434130827100168),(1566,210014909087809),(1569,855786744276312206),(1574,596755108134178589692453453983),(1580,11363487112520941248532),(1582,319784162456412164),(1583,7305658338148032249991),(1584,210013029638203),(1589,402911936794567094396327479338964495679492),(1590,7121289988698641997972),(1599,9335137994714465509540),(1602,1085469776657326242),(1603,783720904035393691),(1604,626464157218677832465725423761),(1606,9224475523229704216735),(1608,8744801638765108428936),(1609,136902083084312),(1614,15089819494548301324294),(1615,1720442135448633391),(1622,869298643810984098),(1624,9187307307807158878372),(1626,9445854496202427924649),(1627,9335097462319832473769),(1633,1116971878934913049),(1634,74961075454363176883257360),(1639,70124486727690471911596168),(1642,3023169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2673847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd42085c9811551 0x47e27086590ada 0x21520a9c06718bd 0xdb20adc36d04d6) (w 0x5e6194812104da 0x3e61aa80f906ad 0x26c0a141819836 0xdac0eb8370830f)) (q (w 0x75e11881fc8313 0x7e616b865d1969 0x7f2100c2571835 0x8041ac42038422) (w 0x7bc5a2420186aa 0x317a0c0c1810402 0x37c1db420180ca 0x846643814081bf))) (q (q (w 0x30e18182570185 0xa7e1ba837708b9 0x1f4a0b3c1670311 0x198c0b342c182fe) (w 0xb020b3c4a70652 0x2d2422c42c18fba 0x2a2434f80d8858f 0x55464440d98fba)) (q (w 0x2ee05d80d8859f 0x36607d800111fd 0xb861a081ad1405 0x2ba175c3970401) (w 0x1b5c3c240af8126 0xd462fd8632861f 0x1b3434687df1581 0x6141a58b170ed2)))) (q (q (q (w 0x2e821a5c1b30512 0x4221bac5fd0652 0x2d6c0fe43778962 0x179c30f8cb7190a) (w 0x4ba1c9c5370ada 0x179c157411b8236 0x23ac47a895d0f36 0x1e7a157c5330ada)) (q (w 0x91c1ab43b784da 0xfae191886087c3 0xf82219c5290ac5 0x9bc0fe433d867a) (w 0xf0e0d983c287c3 0xa7e14f80fd185d 0x139a195c05d0655 0x284121443f8852))) (q (q (w 0x12bc1e142438b32 0x11763078c9e8787 0x11ee32c866110a5 0x986130867d0db9) (w 0x113a240c59514d5 0x6b4607448793be 0xd040db8934893b 0x12962eb8c8c8943)) (q (w 0x145c28a80530389 0x716189827880a7 0xc4e2ba83270c8d 0x129e445800112c1) (w 0x1b8a258c7a71581 0x246406b8ac1091e 0x23225dc6a31302 0xb6096812b005a))))) (q (q (q (q (w 0x4ae571800110ed 0x12fe25c85890ca9 0x344084802108a5 0x1d4448c875b0d56) (w 0x42401e86fe898b 0x19c432344cf87f2 0xc9e19388f889cb 0x46630f83170231)) (q (w 0x6ba0e1c3090385 0x114c227803d0042 0x107c4db403d8212 0x139e29084fc862f) (w 0xfb61e783ed177d 0xa82274c5411335 0x20a2277c2c90e66 0x13d641d84f3800a))) (q (q (w 0xe9c0bb817b0a35 0x206a0bbc80d0c0e 0xd420bdc7d508f2 0x33461543518ada) (w 0xf0e1e186c289ef 0x1ca2282c34105b9 0x11c283450b88c2 0x5443640478a12)) (q (w 0x1ca2283c0110016 0x141c07d851388d2 0x2e00a80110016 0xa2436f84030dc9) (w 0x2e005817a8023 0x123200ac1491719 0x34433f417b8bbe 0x8ec22344038196)))) (q (q (q (w 0xf1a246c51b0a2a 0xf1e37886f50ee2 0x141e1b582f506e1 0x2bea28ec46910d9) (w 0x17dc4f5454b8a5a 0x11d43c745598a72 0x2c1ec83d107aa 0x113c2ab86568ab7)) (q (w 0x1c8c2ac84970e02 0x4ac3a3843901a6 0x168c23784790e3a 0x1474571837b0702) (w 0xf441ea855b112a 0x156e436800b07b2 0x1422b1c46f10d9 0xe042d187a10ab2))) (q (q (w 0x156c26f837b07b6 0x158c0958ae30e3a 0xf541e883d90a3a 0xf6c02845658016) (w 0xf6428e871d15c6 0x14600583d507a2 0x22543a38497169d 0x155c028847508f2)) (q (w 0x10e42ad84df0aca 0x4ac391871d15c6 0xf441ec851d0ac6 0x1c72028c00b07aa) (w 0x2b8c1ed846f0576 0xf441ea83d90a3a 0x14643680510016 0x25c439586050a95)))))) (q (q (q (q (q (w 0x184439287a51342 0x1c0402884df06fa 0xf64311878f0ab2 0x2c1bd83d107aa) (w 0x2252028c5a30702 0x11bc38e849708ea 0x2c1ec83d107aa 0x1e3a028c86d00a2)) (q (w 0x144391812b08de 0xf441ea83d90a3a 0x19c05740518016 0x172c2e887f8815f) (w 0xae2154ca470552 0xaee2ff85eb0c62 0x102a1bdc3ad0901 0x82e0f9820b042a))) (q (q (w 0x6ea1bec25b03a5 0x1c420ddca45195a 0x23e41b3438189ba 0xe060c28380875b) (w 0xf6e2fb84e109cd 0x1a421e5c5f50795 0x242436a4247848e 0x14dc2e244df867a)) (q (w 0x12dc33a44e78ade 0x2b5c1d0800c8a97 0x158e11f81fc8ab7 0x1b644ac86171265) (w 0x15fa2b2c7190e26 0x1dbc3a94569879e 0x85c2b1457d8dea 0x85e17785c50b86)))) (q (q (q (w 0x158e24b843915f9 0x15fe24b88db09a1 0x2f9a17bc06b05ed 0xd0451f458384ba) (w 0x15f43dc458b867e 0x11a2bec6510f7e 0x268447385658aca 0x164e08b81408b1b)) (q (w 0x9b6483826d0e75 0x20ea2d6ca4502ae 0x253c23487d901f6 0x17dc58945b1908e) (w 0x154e03585528b67 0x2ea21bdc60706f5 0x5ec22f45b98ade 0x16fe0128c5c82f7))) (q (q (w 0x19122c5c33b0b15 0x2c9c2f486490b6a 0xfcc1e245c38bda 0x148c11d851a8bc7) (w 0x111c30383a709c2 0x2241ff459d8b3a 0x147c1bd438f871e 0x3440d7844c86f7)) (q (w 0x16ae4ad85aa8bd3 0x9ac431873b14b5 0x17fe11f844684d7 0x180e16a815d1739) (w 0x75e177820d03ad 0x310a057c42f015d 0x185e0aa88630686 0x1744317c5cd0e21))))) (q (q (q (q (w 0x18042b8463188a2 0x18d602887268ae3 0x222201cc0eb0071 0x18d231bc8291876) (w 0x1f8a06ec0dd01d6 0x20a231cc7e10002 0x222a31dc8270002 0x2c2a31ec87b0002)) (q (w 0x1341d5838d1922 0x190627085210c0a 0x68415c829500a1 0x114a32fc2b50c02) (w 0x8ac49545e98bd2 0x4540a046639182 0x129e2fa84a68283 0x15420fcc5f503f1))) (q (q (w 0xb5c27445518bf6 0x4661a1811889d3 0x2921a1c51f0901 0x2c3be40a58bae) (w 0xd6e330835a8903 0xaba1c9c00b0725 0x75c10b42af8bee 0x85e2a4830e83af)) (q (w 0xfb2020c2890081 0x594135430f87ea 0x96612c832c84d7 0x5e2196c5fb07e1) (w 0x2a3c26c41798cc2 0x16e21f6c44d089e 0x8bc02943f1871a 0x28ca029c5c10a2e)))) (q (q (q (w 0x3431a44d99362 0x16e63328b568a2f 0x19d6440800110e5 0x12dc2c381031601) (w 0x19f607b8c9c8207 0x15dc1ff46878212 0x148c490408b8116 0x31b21ffc60709c2)) (q (w 0x29f451140e981d2 0x15de2fd86610ada 0x4b2057c087015d 0x23e439d868f810a) (w 0x74388469f868a 0x27dc0ea80110042 0x137414481b30446 0xec40294011830a))) (q (q (w 0x138430385150332 0x180428f8ba90c66 0x14e13e840c803b 0xec60a4825f12a1) (w 0x260456080cf0081 0x1bc43b886c90dda 0x7ac46887ec8083 0x11e448a440d8592)) (q (w 0x11e445a4515916a 0xe1c469829e8c67 0x2ddc56089890dbe 0x614144843901fe) (w 0x1a962e88bf6853f 0x86610c83fd0a9d 0x270a1fec4b70cc5 0x9ec1f0454f829a))))))) (q (q (q (q (q (q (w 0x198e20186d487c3 0xf5e1e783d70959 0x125c356c4390899 0x1ac06085f28d67) (w 0x3062fd8aca80d7 0x28b22f9c5dd0c91 0x30e235cc283086a 0x19741b546bf804a)) (q (w 0x7141b743238646 0xdd20e2c66506d6 0x1f121bac5fd1746 0x67c15a43e787ce) (w 0x17f61a288f90e66 0x147e270851f0ae1 0x502057c155015d 0x506431827711f2))) (q (q (w 0x16c2136c26d1489 0x145444645718642 0x1b1e07d87fc8d83 0x199453681c511f2) (w 0x23e423487d1059a 0xb343328a6d038a 0x7162fc82cd15ee 0x1fbc288c4690a21)) (q (w 0x11e42d881c50d97 0x1b4e02f8262838b 0x113a36dc3f90dfd 0x11e436546dd892e) (w 0x1bae23488888d97 0x26e427482370405 0xdc417781d70782 0xb5c13f800b06de)))) (q (q (q (w 0x2ec20ebc53f0cca 0x25a4161420381a6 0x184452184e11106 0x5f45de81830bee) (w 0x2c6c52e81c30602 0x221424b80d30a7e 0xbbe14481d71052 0x1724141843515b5)) (q (w 0x1ec409e844f0f8e 0x1b9c34686a9132e 0x125c07d882905de 0x1f740eb853f0cca) (w 0x19ec3e342ef81a6 0x1b9c354813d0ffa 0x34c1ad8bbd14ba 0x18ec1948001101a))) (q (q (w 0x75c29f82ef0d82 0xf0607d887085df 0x714365846f05de 0xb8417486d285df) (w 0x440ea8547040a 0xd2c5f082230082 0x460d98289030a 0x8162ee85d70f75)) (q (w 0x106144804117b1 0x2562177c46905dd 0x26f45be44e990ca 0x1a3404f45d78386) (w 0x13dc47287391852 0x159a31dc28901fe 0x125c48d8a6307c6 0x30741f183608cf7))))) (q (q (q (q (w 0xdca1b0c4970ace 0x1eac20e8421125e 0x237c31388dd02a2 0x19ec06680d506c2) (w 0x3fc31d86b50ef2 0x1f7430884b70bae 0x1b0424b82890872 0x112423487e30c72)) (q (w 0x7143eb87eb069a 0x1b2c23c82ef03ae 0x31aa1b0c2ef11fe 0x279407e80d5067e) (w 0x6140d984250446 0x24345cf42238512 0x1a2c1cf8b850812 0x175c07f871f0446))) (q (q (w 0x125c3ee8289053e 0x18e436084b70c22 0x23fc22484690fc6 0x1fac0eb87d706c2) (w 0x1b2c0e2847905de 0x75e07d887e838b 0x714482847508d2 0x88e11b81c8838b)) (q (w 0x71423480fb0f29 0x85e4d38216853f 0x2ee2177c4b70ac5 0xc24180822b008a) (w 0x2dcc06680d51412 0xbbc34286110a96 0x8ae24b8439096e 0x11e40e2829f1449)))) (q (q (q (w 0x6dc4e3822c838b 0x8961a082250b1e 0x41a116c1c51161 0x5bc267410787d2) (w 0x4fc209813a82df 0x6760ce80e88277 0x1fea14fc55b08bd 0x2e5a177c7fd0002)) (q (w 0xecc57d436191ce 0x8540078a39073f 0x181401981a301e2 0x111a007c52109c2) (w 0x105428740338cca 0x7ce0f98709088e 0x14921f4c65d16ad 0x2d82204c4e10d06))) (q (q (w 0x2d145e7441385fa 0x11a4360441d867a 0x152e23487e2884b 0x1fbc45982ad10f1) (w 0x8b611688508ac7 0x1222002c0050b61 0x1165498b97008a 0x2302244c2ad0009)) (q (w 0x16e22b3cb69127a 0x14522dcc6050a4e 0x7922ebc00111ca 0x13e231dc1bf04ca) (w 0x1ab447f45b58b6a 0xe0c32787b71232 0x1f9c5888b0b0b0a 0x12dc2aa85570c4a)))))) (q (q (q (q (q (w 0x9402246258c22 0x239c49780fd089a 0x963d287ab11a6 0x10e424b85a70c4e) (w 0x116308846f0fc2 0x11e43f046258c4a 0x1e942d283608cf7 0x114312862b0afe)) (q (w 0x11630884b7038a 0x169c21c84970049 0xd861818404804b 0xc1448c8bed11c9) (w 0x1f7459e86290f6e 0xa72202c4970872 0x18b22bfca210356 0x169646c8a6f161a))) (q (q (w 0x9624b80251541 0xfae32e82cd07d5 0x152a08dc11b0261 0x1f6a312c47901b2) (w 0x18943f98497008a 0x11e42a5890508f2 0x101447e404591fe 0x11e43f18045120a)) (q (w 0x152e3b383da808b 0x16c2169c2d30b61 0x11a402240e581ca 0x18962348638808b) (w 0x1892022c0450849 0x116237804508f2 0x145e00b80130a2d 0x137a312ca951791)))) (q (q (q (w 0x304432a869104a2 0x1a8435488e70e16 0x137e0a6833b0fba 0x152a314c0fb0089) (w 0x26622a5c52109c2 0x14842d886050812 0x11d4314887e8813 0x2ee2341c4690c5b)) (q (w 0xcf407980f71562 0x1c343558ac70d0b 0x14bc4cc468b8fba 0x70431a46ad8c0a) (w 0x13bc12980ef01c2 0x18ec3998a270016 0xf3c3a540e18016 0x11a443f40ef8e12))) (q (q (w 0x17bc026840c84a7 0x2ccc31a81f704ca 0xc840768a1309de 0x14bc07081970016) (w 0x18142fc82cd0b72 0x6642da8b10809b 0x266434185f909c2 0x38629786050b62)) (q (w 0x11bc02284690781 0x11423484f281db 0x2e621e0c6830b62 0x2c28f832d0b2e) (w 0xb441e084e11622 0x1bac29383bd0cb2 0x3b434185b10002 0xc1c34587be865b))))) (q (q (q (q (w 0xcec30888390ca2 0x2c4407085851052 0x1094022814d092e 0x1bac34180ed065a) (w 0x231c39440e1910a 0x20e417d88bf1426 0x38427982d11332 0x16c42fc86050dd6)) (q (w 0x3b41968425092e 0x14b40228683029a 0x714374862908d2 0x3bc01940e1808a) (w 0x1b41d5851904ca 0x22fc02881c10c42 0x17e41908a13009a 0x266416880e10b46))) (q (q (w 0x19bc29786050b62 0x16c44cc8683098e 0x188c204852f0c0a 0x1942019c0e10b46) (w 0x1ebc3de86270a0a 0x2212026c6110fba 0x2ac40d740ed88d2 0x236433983ed01ee)) (q (w 0x306c34887050e0e 0x3be0a687dd0dee 0x107c2ae85af0ea9 0x2ac4432432d952a) (w 0x304402643cf8fba 0x38439788e7132e 0x1a0c1e08b110b0a 0x3ba026c6290066)))) (q (q (q (w 0x53412d8a41065a 0x55c2fe814281df 0xe0c22987fd018e 0x2ce44a38559009e) (w 0x284c31a83ab0c82 0x3bc42582cd0642 0x11a40d48829009a 0x2c2d885f90c0a)) (q (w 0x11431180e10b46 0x161429084e109c6 0x1a0c01983c11622 0x20a2026c62901da) (w 0x20242a540ef88d2 0x6c457d840f0a2e 0x17e4302803b00b2 0x148427085a30b62))) (q (q (w 0xcc07783c11622 0x1b14026847d0c52 0x6c634180e1008a 0x1b7406580d106e5) (w 0xc2c19c8246865b 0x19fa123c6fd0daa 0x1f7412383ed81e6 0x10362c28c108813)) (q (w 0x204204805d0051 0xf2443482470d26 0x1034123840302fa 0x157c58584f90706) (w 0x1ebc249862b0aaa 0x6c41968735132e 0x1f7438287510f6e 0x11407085b10bf2)))))))) (q (q (q (q (q (q (q (w 0x2c4429084e109c6 0x3bc07686830782 0x10ec1e486290066 0x124a014c04d0c26) (w 0x246446c80bd161a 0xf04341804d0052 0xe7a014c6290066 0xce44a2404d8076)) (q (w 0x127436a82470616 0x251a040c6fd0fba 0x7f411d81b18766 0x134201808105ca) (w 0x114c2e8843d01a2 0x13e41c1819f089a 0x18142aa855f1616 0x2c2d885f90fba))) (q (q (w 0x2c4429084e1008a 0x169448c80ef01da 0x38431480330782 0xce46c8a1f0d06) (w 0xcc3a884b909a1 0x1a0c07080290836 0x11bc23488708053 0xcc24b80288067)) (q (w 0x16a2014c6830c52 0x254425f8257049e 0xcec3678a9509ae 0x1d4438287dd029a) (w 0x14841e0404d8f6e 0x30e42f440818a5e 0x3cc07b8ab1152a 0x1c2c25c86730eae)))) (q (q (q (w 0x16144a8893f0e0e 0x3bc2718b1104b6 0x246419d814d0782 0x11a41f4884b009a) (w 0x3b430285b10102 0x38401484250002 0x333a11dc0450d06 0x1f742744247837e)) (q (w 0x31c2298363070a 0xfe4123832f0542 0x8ec03d899d1102 0xcec48c803f0f8e) (w 0x3b42fc860b009a 0xfa4425814d01c2 0x430285b10102 0x1a0c2348029084a))) (q (q (w 0x1ab411d404d808a 0x21f2026c5b1009a 0x13401980d908de 0x16cc1f5404d8052) (w 0x16c416681f90cba 0x2562040c04d091e 0x96c26f893f079e 0x212c2c2814d0676)) (q (w 0x3bc24a84691622 0x3ec07680330782 0x38402680450fba 0x1492040c0810d06) (w 0x192206cc99d077e 0x14642f389cb0ad2 0x18841d581910a36 0x22fc31a81c1125a))))) (q (q (q (q (w 0x17e4302832f06fe 0x13424780e10b46 0x16c429782d101b2 0xa601484250102) (w 0x7e44738bff1095 0x2452e80030dbe 0x7dc1ed829902fa 0x181424684470766)) (q (w 0x2c6425785850066 0x104457184850c3a 0x154407d862d1622 0x114234852d09c2) (w 0x23aa001c0290536 0x187424180030cb2 0x2c4407d841115c6 0x14b427085510c5a))) (q (q (w 0x6c2001c04508d2 0x15b41a88b0b03b6 0xa414d83bd023e 0x9040a287fc809b) (w 0x187403584470bfe 0x11bc2fa860515c6 0x15443168b1101f6 0x134001852d09c2)) (q (w 0xa414d804508d2 0xccc3ca8142809b 0x288450187fd1096 0x512035c6df11aa) (w 0x20650187fd0666 0x114424a85c91285 0x24643df80bd08a6 0xbdc04086ed0dea)))) (q (q (q (w 0xf6c4bf838303fa 0x233c53d820702fa 0x166c4a381ab00d6 0x13420083a3082a) (w 0x138458885850006 0x17d414487dd0c0a 0xcc06980ed08de 0x14b431680fb101a)) (q (w 0xe014804508d2 0x2194031824d14c1 0xbf408480f301ee 0x7e4425814d12a2) (w 0x2b041108207177a 0x1aa438188cf14f6 0x1bb437988d51302 0x220406982890fba))) (q (q (w 0x136022802901f6 0x19cc3ab8bb302dd 0x1c1c38584b91232 0x89c4a8893f0e0a) (w 0x3dc5db8681043e 0x53419d89cd01e6 0x8845de81f91096 0x1f742818a7b1582)) (q (w 0x3ec44080d30512 0x7c2031c0450052 0x42418189c7039e 0x27341aa82fd12a2) (w 0x1ae144814d0676 0x191432181ff09d9 0x256455d817114c2 0xca41c3838510ca)))))) (q (q (q (q (q (w 0x3bc5de82e10c62 0x7140fc865d0b46 0x140c07b806b1096 0x14b406985f50fba) (w 0x1aa436f88e71102 0x260438286e7132e 0x18b4001804d00c6 0x3ec076803308d2)) (q (w 0x145a001c0450052 0x2622026c4a30956 0x28a2031c18b0c5e 0xab4438406b85fa) (w 0x172439281c48103 0x122424b86dd1096 0x265c3d880fb10fe 0x34c52e86e70d1a))) (q (q (w 0x10942348475008a 0xa40c284e30006 0x36607d8032817b 0x1f1a05ec045017a) (w 0x2974434817d00a6 0xb5c346875100a7 0x212c39c8919038a 0x125c15680d30dba)) (q (w 0x11443f88711052 0x11a423784750a5a 0x3860148003084a 0x3b605e804501f6) (w 0x1ebc346875700a5 0x71416b87250f62 0x20a424b82ad1096 0xa4022887f10e2)))) (q (q (q (w 0x11a423784750a5a 0x172405e8003084a 0x14e02280fb01da 0xc6c1b3813b1395) (w 0xbec0ca87fd11f2 0x168c1018a430f2a 0x172442581c505ae 0xab406985f709c2)) (q (w 0x20a40708b11092e 0x5dc43f88711102 0x14b402280290c52 0x1094234846f08ea) (w 0x49a05ec0530006 0x1ff45b3800f0aa6 0x181430887951486 0x72c296829b0202))) (q (q (w 0x17dc0698497017a 0xbec029888109c2 0x21fc156884b0406 0xa4001842508ea) (w 0x11a42378871008a 0x9b2001c04501f6 0x21a2007c1570cca 0x2bc2014c13d1176)) (q (w 0x55c57c404584fa 0x2f616885b080a7 0x23b43d2841f0b19 0x13742c385570e4a) (w 0x16ac2b240e18c22 0x301c07084990992 0x155c30884dd182e 0x125c08185a681c3))))) (q (q (q (q (w 0x161c07040ed8c22 0x1e46068b5081c3 0xdf203cc33b0b0e 0xb342d841038366) (w 0x5be2d181c4823f 0x3bc23780ed104d 0x5c6001882f05b6 0x20aa0bbca0b182d)) (q (w 0x5bc419847502e2 0x11bc000882682df 0x5bc41b80ef81de 0x5c619082f882df) (w 0x280a0d8c0c70b4d 0x23a455041f98dea 0x62c38840e181c2 0xa0c5a9418b870e))) (q (q (w 0x44c09d422782ca 0x8ee3d485b08277 0x6e60db81b90cc5 0x2d2a120c67d0799) (w 0xedc1b542478a52 0xfe4432426d86de 0xa8623a88348533 0x4760a2811d0285)) (q (w 0x1f5a0a2c2950b61 0x11a4414847301f6 0x5bc2028820852b 0x20a441b8295104e) (w 0xc1441c416f88d2 0xb363308312852b 0x1a7a165c2cb0b61 0x23e413b850f026e)))) (q (q (q (w 0x6460c885b084ef 0x16c215bc2b70b61 0xc7c2d842b98572 0xaf615e85b085a3) (w 0x16c215ac2b50b61 0xa6c07842db917e 0x3ae07585b081e3 0x16c2158c2b10b61)) (q (w 0xacc2d842e58c02 0xb2616485b08567 0x16c20cbc1970b61 0xc642d842938526) (w 0x6660cc85b085ef 0x16c20cfc19f0b61 0xa6c0d141a18342 0x69e14d81a68347))) (q (q (w 0x16c217cc32f0b61 0x25cc2d8430b91e6 0xc664cc85b08627 0x16c218dca270b61) (w 0x20742d8431f953a 0xcb653a85b08643 0x16c2179c2f30b61 0xa6c3cd432f946a)) (q (w 0xdbe5ae85b086a3 0x16c21bec5d30b61 0xa6c01b439f92aa 0xa6e5fc85b0806f) (w 0x16c21d1c59f0b61 0x252c2d843ab970e 0xef64ce85b0876f 0x16c20d2c1a50b61))))))) (q (q (q (q (q (q (w 0x6a42d8437f86fe 0xc601885b08353 0x16c21e0cc4d0b61 0xaec2d843c998da) (w 0x29605285b08577 0x16c201cc0390b61 0x197c2d840dd81ba 0x7600e85b087b7)) (q (w 0x16c2074c0e90b61 0x6742d843238646 0x5c60b885b0833b 0xfa61c389a90441) (w 0x7c22885d114f5 0xc43a40218042 0x161c02343eb90f6 0x17241f3404789ba))) (q (q (w 0x113c229843d1872 0x10362d687fc8813 0xb0a207c8cf023d 0x1734284441185c2) (w 0x20a44ab811e884b 0x179c51c443b85ae 0x111e2998a230ada 0x113a174c2e90821)) (q (w 0x1bc448c8771084a 0x22242c382e90dda 0x10ec0be8bbd0aee 0x103c0698a5d040e) (w 0x221424784a910e2 0x20a40d9811f10ae 0xca4001888305ae 0xa9c608833485d3)))) (q (q (q (w 0x221437a87bf054a 0x36c10e86230512 0x111c4448587101a 0x191c2aa834b1102) (w 0xd3416b8829023e 0xca400188830cba 0x1f1c3d1887e866b 0x55c280815b164a)) (q (w 0xcfc3fe80f301ee 0x20344428a030666 0xca4323855510ae 0x34c1ba887082b7) (w 0x2b8c0ad8335018e 0x111c06d85791112 0x155430e834b1102 0x203417486470c8a))) (q (q (w 0xb5c41481b3023e 0x129c32e80031106 0x34c01940db8652 0xca19ac11f05d3) (w 0x161c28485cd08a2 0xc44183511112 0x1dc437689190706 0x114c438434b8de2)) (q (w 0xd2c24784a906eb 0xb5c41481b3023e 0xcd41c180031106 0xe0444086ed1232) (w 0x20a408f8289066a 0xc441838305ae 0x95402e84108697 0x1b24207c1d303aa))))) (q (q (q (q (w 0xcfc28082ab0dca 0x280c42b888505f6 0x6cc1a580f701e6 0xe0444083511112) (w 0xe0c08f8289066a 0xb5c41480031106 0x7f40ad8ae2884b 0x19142bd861d0c3e)) (q (w 0x2224212870f0c8e 0x129c32e880d06a2 0xe0c19a83811102 0x6cc08f82890696) (w 0xc44182d71052 0x2974254887082b7 0xe441ba4425823e 0x220421286e7132e))) (q (q (w 0xa241c183350702 0x220c16b8829023e 0x56e0ad848f0006 0x56c19ac33f0a01) (w 0xd2c50180f301ee 0x6cc08f8857110a 0xc44182d71052 0x1bb44c080da82b7)) (q (w 0x56c06d434b82b6 0x1b2420781c481b7 0x3dc28080db0dca 0xd2c501833f01e6) (w 0x6cc08f8857110a 0xc44182d71052 0x17419f82c281b7 0x74c0ea82550496)))) (q (q (q (w 0x1b2442b8885038a 0x1b7c46a8a030dca 0xb5c41481b3023e 0x3dc19a80031106) (w 0x1b7c46a8a0301e6 0x6cc08f8857110a 0xc44182d71052 0xa9c06782c282b7)) (q (w 0x280c1708335067e 0x3dc07981b30512 0x236407b840883ab 0x125c0ea86ed1232) (w 0x29740c1847510fe 0x2214237887101a6 0x70c001888310ae 0x22340ad82d71052))) (q (q (w 0x138c08f828901b6 0x27e067809e81b7 0x56c08f8a5d1479 0x56c06d8bbc82b7) (w 0x160206dc11f05ae 0x13e41fa8b4d08fe 0x55c29c85e116be 0x18442be87fd0666)) (q (w 0x5f40d980db0c46 0x168c0e58bbd0bee 0x56e00188830b0e 0x5fc501833f0821) (w 0xccc2be41c38306 0xc44185870366 0x754587836883ab 0x171c19486430aaa)))))) (q (q (q (q (q (w 0x1bc43b8878d0a12 0x56c446865d0386 0x215c44285df0b0e 0x2ef42fb81b301b6) (w 0x56e00188830396 0x25dc16e849911d9 0x12cc25c86d712c6 0x15f44b483c7067e)) (q (w 0x21fc30885870386 0x221432e8667111a 0x220c0bf81b310ae 0x14e4306417f8006) (w 0x17dc0ad80db02fe 0x10320adc1cb177a 0x20340ad88890cca 0x2974019415b81b6))) (q (q (w 0x34c51e415b82b6 0x4f4370815a82ff 0xc540dd87c71052 0x182423a887f0ffa) (w 0x56e0bf80db101a 0x5fe40681bb0ff9 0x6ee0db824f139d 0x24245d984c51529)) (q (w 0x221c33f80790972 0x3dc0618b4505fa 0xc440698bbb01e6 0x5340dd803300f3) (w 0x215c442847510fe 0x220a061c33b0512 0xaf20e1c3eb0002 0x33120eac29305ee)))) (q (q (q (w 0xd6a125c4190846 0x428a424f8652 0xb0e2ce881884ab 0x7d43e789ad150d) (w 0x260448c848685af 0xe342b78bdc85ef 0xd2e1828ae0866b 0x36e06d82d90fc5)) (q (w 0x19841368327120d 0x6cc19d857c84db 0x125c07042d98b0e 0x5860b083c081c3) (w 0x23fa193c34b1095 0x1184445844901f6 0x222a1adc46f0697 0x10a428b437581f6))) (q (q (w 0x7345fa82a68703 0xabe32c82ae8723 0x172c17d864b05f1 0xf21e0c64f186e) (w 0x5ba01ec45307be 0x952077c83501de 0x1fdc15e416f880a 0x3bc150882a878f)) (q (w 0xa8630f817081df 0x3ba1f4c0d507d1 0x44432242d585aa 0x2e6c09641118c86) (w 0x239c4b38a0287eb 0x1072202c34111aa 0x13e2204c32b0cfe 0x1521ddc4ff0776))))) (q (q (q (q (w 0x1562c389a111ce 0x103607980f71511 0x1d6c206868d0915 0x7ea207c7dd09ae) (w 0x2464464810b157e 0x1744145825d0492 0x1cc54886a30b9e 0x140c280d3027a)) (q (w 0x188c33a814b00be 0x154361407390e2 0x105a081c33b0206 0xee425785990142) (w 0x282409582ef0766 0x183c30e81fd071a 0x288c1f28447091e 0x40c4448659055e))) (q (q (w 0x70c406817d033e 0x263431c814d0006 0x190a050c1cb0676 0x14cc32c84f90bce) (w 0x13d417c81038ada 0x41431b410b92ca 0x15438186c312a2 0xc441888904b6)) (q (w 0x72c19d898d0fc6 0x263417487e280ab 0x9bc0ee8ae28387 0x203432281210c3a) (w 0x292c2e24121930a 0x1b3434685550722 0x100426787390cae 0x48424784a315c6)))) (q (q (q (w 0x42400a87c7086a 0x220c4c28857110a 0x14fc01981c30006 0xbec18185f50cb2) (w 0x21fc4c687e3029a 0x70c01984bb08ea 0x82c01b41218cb2 0x17d40018103088e)) (q (w 0xc9c43840378cb2 0x260448c80d707d2 0x484067832b0d46 0x53417d80371102) (w 0x14fc3f1847510fe 0x263432c834d0396 0x33c02e8376806f 0x1b341c4840880bb))) (q (q (w 0xb1a06bc70d0d56 0x281c58b83830aaa 0x22045de80d70ed2 0x32443884a906a2) (w 0x215c44280c701a6 0x21fc0a680031106 0x19640e587e308ea 0xe2a064c5f5131a)) (q (w 0x12544c489a7146e 0xcdc12881cf0e2a 0x1b3c1468acd087a 0x10241aa8359083a) (w 0x26841bb805900ba 0x1c143ab89970dbe 0xaac37386a91302 0x215c4428033029a))))))))) (q (q (q (q (q (q (q (q (w 0x11d443f80031106 0x32401b898d0fc6 0x73426685bc80bb 0xbdc40983b90eda) (w 0xe0c22a84db10e2 0xabc27d84f9091e 0x1740be8bbd0ada 0x220c2fa80370192)) (q (w 0x21fc0a686590006 0x26343f181cb08ea 0x42c3f140378a7e 0x72c23a887f131a) (w 0xbe4050405d806e 0x26343f1800506b6 0xdc0d9847510fe 0xde02e80031106))) (q (q (w 0x321457181dd03f9 0x187430f85730aea 0x17d440686450c8e 0xdc07785410cb2) (w 0x239c112892680bb 0x1cbc39a86f50d1a 0x3dc36d82890e72 0x12ac2518ae30802)) (q (w 0x221406982fd0606 0x21c4001888310ae 0x123c4c687e308de 0x13c2050c2fb00ba) (w 0x1cd44ac8737070a 0x3dc25c86ff10ca 0x1cd439b84f08193 0x155406483f9070e)))) (q (q (q (w 0xcec1b1864302fa 0xedc2ef829b018e 0x137405080bd0632 0x19642fa8857110a) (w 0xdc0778541029a 0x11bc43880031106 0x11d443f898d0fc6 0x28617d805d091e)) (q (w 0x18741c9833515c5 0x2844408a230bce 0x3bc32c85f505f6 0xfdc51c40a1806e) (w 0x179c30e839302e6 0x3262b685410cb2 0x139c2f081e10c29 0xfcc1f78c7f1472))) (q (q (w 0x35e2b685410cb2 0x35c24084a315c5 0x3bc32c80c911d6 0xa245dd40c9806e) (w 0x177c18c80d78676 0x17d4406831d0c86 0x26343f1814d0cb2 0x3bc2a0847510fe)) (q (w 0x2842378871006e 0x1a8c4cb84ce8207 0x34c46782f70dce 0x115c1d287288217) (w 0xc641db82db06fe 0x40c31f810b017a 0x12ac2518ae30802 0x15040a68659110a))))) (q (q (q (q (w 0x11bc438803701de 0x11d443f898d0fc6 0x123c06488810142 0x17406b82f8806f) (w 0x11bc43880a1006e 0x21fc4c687e3029a 0x714425403788ea 0xa3a01bc5a3006e)) (q (w 0xc8c1a7833314b2 0x6cc0ad83b70246 0x1f8c29c860d0bbe 0x220c01b8889131a) (w 0x21fc194865d0006 0x36c40685f502ce 0x2c5430f840680bb 0x17403987c702ca))) (q (q (w 0x26343f184a90956 0xca432e80ef006e 0x20342fa816710fe 0x1e540c4405d81b6) (w 0x17d4406832900ba 0x15202ec0db0cba 0x3bc02e884b0366 0x15601b80031106)) (q (w 0x17602a85450631 0xbe419081990535 0x15405e803700ba 0x1e2418b896280bb) (w 0xd4c0b488c904ae 0x25d456a84bf05be 0x1f1a039c4dd0b0e 0x1dbc1d8882505d6)))) (q (q (q (w 0x1efc3dc80a18e1a 0x514440805100e6 0x8dc0be8199032e 0xc415a82b9043a) (w 0xc4418857110a 0x2f4444898d0fc6 0x196c43f83490676 0x15402e865d1096)) (q (w 0x372064c5f5006e 0x1f1c0d583970402 0x1dbc1d88a37104a 0x161c3df87b90e1a) (w 0x8dc65840d79112 0xadc14983470462 0x172c0dd807302fa 0x215c44280d70ca2))) (q (q (w 0xc44188890b0e 0x1f8c19d814d017a 0x40e4258349131a 0xef418d83bf09f9) (w 0x2204085c53b0332 0xdc2fa80c90206 0x21fc32e8055017a 0x42a064c05d0cb6)) (q (w 0x472081c0bd0bea 0x14403681e9009e 0x307a027c545017a 0x151402780070056) (w 0x1cc0be82b7028a 0x19542e584af0376 0x215c44280d70ca2 0xcec0a680bd0b0e)))))) (q (q (q (q (q (w 0xc441898d0fc6 0x6f4050404f9112 0x1cc02887bf0f72 0x8740be8197028a) (w 0x13c01882b50572 0x32436381031102 0x17d442b88850676 0x26343f180031106)) (q (w 0x15405e80371112 0x196c43f865d1096 0x152018c2f900ba 0x13e06d865d02fe) (w 0x1f8c00180c31105 0xcec03c4055931a 0x1760a682890376 0xc402780551095))) (q (q (w 0x3ba018c0371112 0xca415c403783da 0x664077404f92ca 0x3942b883c880ab) (w 0x1e6168819c80e7 0xbd2050c1a101d1 0xe8c1b8836b0526 0x1ce165816300e6)) (q (w 0x18f2061c6b304a9 0x2634165845b034a 0xb2c0ae83648193 0x9e4052817081af) (w 0x23e459f836b0cd6 0xb2c0ae80790142 0x3241e481750c06 0x1e41d580d680f3)))) (q (q (q (w 0x11404640798596 0x49c0178a8d07f6 0x141c17981f506de 0x58c1e482cb00e6) (w 0xbc23c866a805f 0x40d287fa808b 0x64c682cb008a 0x401786671005)) (q (w 0xbe16988028003 0x423b847900f1 0xbb40a3839e8003 0x8cc1b34045892e) (w 0x11c43fd80450666 0x116c52c82cb04fe 0x11e403c87ff131a 0x84c35740458002))) (q (q (w 0xb2c13c82930746 0x16fc549407382ea 0x24644f085d70d66 0xccc32987b70f72) (w 0x4040b1807306ce 0x1ce30882cb131a 0x11403984710ff5 0x1e43ff8a590792)) (q (w 0x263422d800108f2 0x18cc238863c808b 0x263422d8479008a 0x141c149802e808b) (w 0x1140b5866902c2 0xb2c1e481750002 0x3ba000c0e50ae2 0x3ac15e402f80d2))))) (q (q (q (q (w 0xcdc12886d6808b 0xcf4443835506b2 0x8e01180ba80d3 0x1f22039c0031105) (w 0x1f9203cc7c1029a 0x86a046c149029e 0x206a050c4e504f6 0x147439440a588de)) (q (w 0x296052871d04aa 0xf641ea84730f1d 0x1d1a05dc0a507a2 0x142c05d80c981f6) (w 0x2ec28e812a8177 0x2941ea83d107b2 0x150c07740a58e46 0x6623380188177))) (q (q (w 0x1e206bc2970231 0x286c12a4079811a 0x3960af86b8811b 0x952074c431044d) (w 0x151c6044025804a 0x42e2c784a08207 0x50208cc54715b1 0x3540c5411d82ae)) (q (w 0x48e11582548243 0xb02093c1570409 0x344010412b8306 0x50613880ee8043) (w 0x3ba0a2c27301dd 0x64c077414784ea 0x53e0c880ee8293 0x3ba0adc26501dd)))) (q (q (q (w 0x9fc077416184fa 0x5a629d80ee82cf 0x3ba0b5c54501dd 0x14f407741738a6e) (w 0x5fe29580ee82eb 0x3ba0c1c53101dd 0xa0407741898592 0x64613480ee8317)) (q (w 0x3ba0c9c26701dd 0x1ec077407780ee 0x1f603e80ee80f7 0x3ba038c07101dd) (w 0x1b4077406580ca 0x65e0cb80ee80db 0x3ba0ccc1bd01dd 0x704077419d837e))) (q (q (w 0x6560ca80ee834b 0x3ba03ac07501dd 0x76c07741bb83be 0x2f605e80ee837b) (w 0x3ba0dfc1e501dd 0x7ac07741c183c6 0x3be0f380ee8387 0x68a0e3c1cb038d)) (q (w 0x72c0d341a38396 0x7360e582e2834f 0x49a0e5c1cb0509 0x1ec561412791f2) (w 0x118438e41cf8176 0x77623c886c83b7 0x14415681c50e41 0x640ee8747014a))))))) (q (q (q (q (q (q (w 0x1460ed801990da 0x1ca4052c1dd0191 0x294289405180a2 0x5b413040a590da) (w 0x100c05f867e8193 0xce45408686817f 0x76e1d9845e82db 0x13e41c685e10d62)) (q (w 0x17540ed41dd89f6 0x13ec1c681dd0d62 0x22b400188a483bb 0x7860c4836883bf) (w 0x113c2e885cd0961 0x15820f1c1850cae 0x6440fe41e58006 0x11ec4ae41e7828e))) (q (q (w 0x7ae1828b1a83d3 0x12605b80490165 0x46008833b0081 0x6ac0b5817d01dd) (w 0x28845ec8a7b048a 0x1c3437a868d12a2 0xda020c2890676 0x27405240b3828e)) (q (w 0x4fc0a18113022a 0x51e23c8898813b 0x94456f8c1b1809 0x5260a480ee83db) (w 0x2920fac1910b41 0x3600b8013001a 0x65404281450435 0x15ec0ca84f88027)))) (q (q (q (w 0x1c402840178bf6 0x85401b402f805e 0x10c1e64051841e 0x21c04b85168087) (w 0x32024c049016a 0x97c25a40718136 0x4e2bd8012812f 0x117a059c14f0165)) (q (w 0xad42f880dd0752 0x17bc1e341fb856e 0xb9427d84f90706 0x297c02480188403) (w 0x10bc1c0401982c2 0x5845c540198032 0x82e10c85c4840b 0x2da0a3c1470fc9))) (q (q (w 0x83e0aa8085028a 0x1542109c8690f8d 0x117a10ac4e10a46 0x28ec15e421d92d6) (w 0x2c10e422781d6 0x8ae06e83da843b 0x10f448842318ae2 0x43f342338522)) (q (w 0x9263ee83ec846f 0x68a11bc2371099 0x1c405a41a3871e 0x62c038c15516aa) (w 0x15342a48c3c84a3 0x97e6308b6084af 0xd9a130c44b06bd 0x2eca132c16305aa))))) (q (q (q (q (w 0x99e25c84cb00d2 0x9a615282e7054d 0x25a035c28b00d5 0x10a04bc35d19aa) (w 0xd845a8893f0836 0x8207ac06b01ea 0x1c1443289811232 0x10c4b180f902da)) (q (w 0x12445d986f714d2 0xc0c069806b092a 0x86144814d1776 0x124401084b901e9) (w 0xcec0a680d3092a 0x1f3403d80408043 0x77c12b80970f7e 0x1f7419d80210a92))) (q (q (w 0x22b40104041829a 0x1063ee80410043 0x11a404bc46b0fe1 0x11a445840418082) (w 0x137409040418082 0xcd44f288a303e2 0x22b432485e70c1e 0x18a07ac5730512)) (q (w 0x3e61e58063870e 0x19fc200878f01ea 0x22b45a289631212 0xbec19d828910d6) (w 0x6dc60140f58606 0x1ac2090c9a7047a 0x181c22f88a3042a 0x22a41d385c300c6)))) (q (q (q (w 0x1a0438c839d0242 0x123c22d8bb30db2 0x21ac45684950922 0x87c0fc40638512) (w 0x164432a893f0f7e 0x1a02090c33b0972 0x4845d9806301f2 0xc0c4fe80bb01ea)) (q (w 0x200c07980f705f6 0x34c0a68bbb00d6 0x104234886b115a 0xa242478491092a) (w 0x26343f840418676 0x11a422d804100c7 0x3d62f585f28083 0x93456480710f9d))) (q (q (w 0x1f3a038c42d048a 0x3e62168ac904a2 0xa24346822110c9 0x1044da412181a6) (w 0x10422d803282db 0x33c274403382da 0xc1419d89c50ace 0xcc5734041829a)) (q (w 0x22c0d1403388d2 0x118c5fd83ea8117 0x33e0198497136a 0x281457481a70141) (w 0x21ec43580208143 0x282010c8b108c2 0x15cc043838f1606 0x1f3c0aa842b0f1e)))))) (q (q (q (q (q (w 0xd34271818504b2 0x28600589fd085a 0x228c1f883430019 0xe9c30389fd0142) (w 0x28606984c71006 0xe3c09681130149 0x1e3c2b98087015e 0x2be21a89fd02aa)) (q (w 0x96450287cf1006 0x2c9c0ac81850b2e 0x34c05085d90796 0x28600585290c0e) (w 0x15b41f8856b0019 0x8405088a882b3 0x33c45a846110f6 0x42050c48f0066))) (q (q (w 0x22c07140118b46 0x269c1e0408b871a 0x239c4c0825f18b2 0x2ecc03487030e0a) (w 0x15b4045878f0802 0x123c00888a30796 0x27f421680d3029a 0x21ac24884951006)) (q (w 0x118443d80a1115a 0x8401980cf116a 0xe4404786888023 0x2b7c4b18c1b00b2) (w 0xcac0848015134e 0x19cc34b841318b2 0x1c143838bb31302 0x99c25c89090e06)))) (q (q (q (w 0x21ac45680330022 0x34c24a8491029a 0x25c050846110f6 0x8bc0e3401188d2) (w 0x4e1988012802b 0x11a400884651131 0x55c47c81788023 0x279a010c00b059a)) (q (w 0x1a3413440338f16 0x13545a8875b0682 0x19411140698512 0x5f410281bf006e) (w 0x5844678a5d05f6 0x55c1a2836c80cb 0x23e2c380688117 0x28647c86b10139))) (q (q (w 0x26604c80d703f9 0x3042067c2390285 0x7c18681091532 0x233c52e818d040e) (w 0x7e37e86bd01a6 0x7fc00d88f90139 0x89460886d510ca 0x1b7c37288d511ce)) (q (w 0x55c1448587003e 0xcc00f401b8016 0x6c45488190b0a 0x132425c890912b2) (w 0x22b40088853095e 0x22c424a849110d6 0x1ac200fc80309c6 0x29a43e7801b036a))))) (q (q (q (q (w 0x23c20d84230dee 0x188c43588ad10a6 0x200c27188b101a6 0x67447c82108037) (w 0x167420a80170d62 0x2064270821507fe 0x5e005817502ae 0x28200fc4cb003d)) (q (w 0x4c0b081b500de 0x7c00d814b0f9e 0x55c4fe80171152 0x188c00888531006) (w 0x21ec24a84910fe2 0x2c234889908c2 0x2c9c2f6845e802f 0xe9c30384af0b0a))) (q (q (w 0x7e0ce829c8037 0x45425283f50c91 0x17242dd40338c3e 0x2dbc186865110ca) (w 0x7f2037cc1101a6 0x1bc0ff88f90066 0xe9c0c1801b003e 0x1dd43df80471152)) (q (w 0x256437e87130242 0x116c25784b91212 0x188c43588ad091e 0x22c419484950922) (w 0x214c40181571146 0x29a200fc00b0022 0x13542c4875b0242 0x262019c0d300d2)))) (q (q (q (w 0x584572824b041e 0x106421187cf1592 0x282023c00b02ae 0x4b4043806f810a) (w 0x2b2400c80090226 0x11c019814b0f9e 0x200c0ab89fd003e 0x188c43588ad091e)) (q (w 0x214c19484950922 0x228c44c88b10022 0x1fc400b887b0016 0x2192004c46908c2) (w 0x1a8c4c08017813e 0x12542658959079e 0x20c078401f8512 0x7dc06b826b059e))) (q (q (w 0x55c194876b06ce 0xac16b40338016 0x4b4089813701e2 0xd1447c82cf010a) (w 0x7c0cd87cf0066 0x123c15f880302ae 0x1fc4069886b115a 0x2c429887b0652)) (q (w 0x118400888b10012 0x82004c4691132 0x2c1668329024e 0x123c004847b1006) (w 0x2b9c008846910a6 0x1a3a004c4691132 0xeba008c32502ca 0x1194004401f8c0e)))))))) (q (q (q (q (q (q (w 0x55c0c3400988d6 0x246437f848a8043 0x12e407b840d0d1a 0x1a43ad8751098a) (w 0x29e2015c0d309ae 0x35c00881fd11f2 0x1f3c56480190226 0x27f4023802b0296)) (q (w 0x242c3880302ae 0x22c41a6886b115a 0x21ec44c800b0c46 0x4645487f108c2) (w 0x8447c807b05ad 0xac0a587cf0136 0x200c0ab80470986 0x21ac45680090b0e))) (q (q (w 0x21ec31188b1069a 0x22a43f8889908c2 0x460058011154a 0x1a3447382691189) (w 0x17243ad874f080a 0x1a6144891b09a2 0x34c034801b0055 0x111422f402b8306)) (q (w 0x52c3e78ac90032 0x181c43583a70056 0x1a4257880302ae 0x24456834d01a6) (w 0x22c440189fd008e 0x118443d88990c46 0x103a008c0110fe2 0x24244bb8a95098a)))) (q (q (q (w 0x663088b010966 0x239c10d855514c9 0x23e45ed8195010a 0x1f3c0b0836d0666) (w 0x1b5c36a80190296 0xbec18083091146 0x21ec069820301c2 0x22a42c3896908c2)) (q (w 0x21ac456800908b6 0x200c0ab86111162 0x2a8420740198016 0x270c3a884c511b2) (w 0x58410782c48057 0x106421187cf1592 0xbec40181570056 0x117a015c00b0406))) (q (q (w 0x2c9c05685ed0272 0x2140c183a71592 0x5841b688f903e6 0xbec015814b0f9e) (w 0x181c230887b0406 0x19ac40181570032 0x22c400888b50012 0x4600587f11132)) (q (w 0x15d405d84330815 0x22c1b6878f11f2 0xca40b3815713fa 0x445a1834d08f6) (w 0x2c6a00cc8030016 0x33c121402b9382 0x2c643802c80d3 0x20e03a8148805b))))) (q (q (q (q (w 0x724041813b0149 0xf5c034802d1682 0x1e3c01086b10176 0x59c358813f022e) (w 0x2192010c46102ae 0x83a041c4d3098a 0x2a7c20c87cf1592 0x23e443284c51386)) (q (w 0x20c48483dd0042 0x298436a82fb10d6 0xc0445489690612 0x2444c86110056) (w 0x118443d88ad116a 0x83c60940218016 0x2b2421a84c1022e 0x840a587cf01f2))) (q (q (w 0x6400888990fe2 0xe52010c00b02ae 0x17041e28bd5006a 0xdec2ca802d0376) (w 0xf5c21389d300d2 0xb61d3817f0c0e 0xebc05188e1048d 0xb400684430b26)) (q (w 0x181c0ab816706ce 0x1edc21b8a8a805b 0xbb400d865108be 0x6e1d386070c22) (w 0x1ec52f820f0139 0x6c199802d086a 0xbec0ab81670d62 0x2444c86110056)))) (q (q (q (w 0x2c43d817f116a 0x1b544848082805b 0x12bc00d403594c2 0xf7401a834105da) (w 0xc0443588ad005a 0x2264308802b0612 0x21ec0bf88b50012 0x110c260845e8037)) (q (w 0xe9c00d814b01f2 0x1fc4010860708c2 0x4600c80111132 0x66180830914c1) (w 0x1fc400880d31369 0x10dc46b40119006 0xe9c0c1845f0afe 0xd8c45484af0c0e))) (q (q (w 0x22b4004833b00ba 0x34c458814d10d6 0x214c3f8846110f6 0x134a00dc8990022) (w 0x1d6c0c08a951212 0x8635486ab0e16 0x135c01383df035d 0x1d6c52e844f08a6)) (q (w 0x1a8c35589811232 0x19e4348402d81a6 0x298453480710842 0xb4084805b10ca) (w 0x27f407b84b901f2 0x200c03583630606 0x2419d89c50622 0x34c0a6886b115a)))))) (q (q (q (q (q (w 0x118443d82ad116a 0x22643f8801b10a6 0x1b8c56040118022 0x295200dc9811232) (w 0x12e44ac803d165e 0x2a5426984d700b2 0x1a8c3a88ab10212 0xeb2016c0d305ee)) (q (w 0x26c214811d0a1e 0x5943c786b1057e 0xd600589fd0652 0x10bc13b82bf0065) (w 0x1f3c0b280350956 0x34c01488030016 0x2264458800910f6 0x1fc4008885308c2))) (q (q (w 0x2c15f83148067 0x1f3c019866b1006 0x2443d80d30052 0x214c23088991162) (w 0x72a019c7f10022 0x50c05a8085047e 0x26c21484170096 0x5543c786b10ab6)) (q (w 0x15540f140358016 0x12ac0da86471146 0x200c4fe80348097 0x42417d80570096) (w 0x22b43388021005a 0xab445a834d10d6 0x53406980290f9e 0x4400488b11132)))) (q (q (q (w 0xcc3f8846110f6 0x3dc079875c8043 0x1fc443588ad0512 0x55c15f826c805b) (w 0x12e408c40338016 0x210c26b86cf07be 0x23643ad84530c4e 0x184435186ab1232)) (q (w 0x2dc52f806e806b 0x15c21a828301d2 0x34c09e81090f9e 0xd2025c00b02ae) (w 0x2402586a30036 0xc2406985a310d6 0x27c08340358406 0x113c22986270ba2))) (q (q (w 0x34c4c0891911b2 0x140413181d88097 0x22b407b82e1020a 0x1bb436287f110d6) (w 0x168c3f880090096 0x2e401988b50c22 0x10d4429828315ca 0x265c14c404b8f9e)) (q (w 0xb417086e714c2 0x6c376886b115a 0x52c02587f101a6 0x80c1808309006a) (w 0x440048033116a 0x118443d88990042 0xb640188530fe2 0x772019caa5015d))))) (q (q (q (w 0x174421b8a7b02fa 0x244c08919089e 0x1a8c342403581a6 0xc0c43588ad0e0a) (w 0x34c0a689c505fa 0x14d42b680348097 0x34c025801b1146 0x200c00482ad116a)) (q (w 0x84230887b005a 0x119400888990fe2 0x4600581fc8013 0x291200dc00b11f1) (w 0x2c39d40218016 0xd60058862805b 0x2ba2025c00b0ab5 0x2c30b40578016))) (q (q (w 0x16e00583e080b3 0x47202ec00b053d 0x2c00740698016 0x1ae005824e801f) (w 0x272037c00b12d5 0x2c0f340718016 0x20e00d836a8017 0x20a004c46b0011)) (q (w 0x20e01081570282 0x22013c0270319 0x8cc397400988d2 0x2163ee80bf14aa) (w 0x1b5422983e71211 0x10144cb87b11256 0x1b7c373868d11ce 0x43c6110fba))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,2040039),(2,8412152194057900466201),(4,1761333),(5,132503634845736),(6,14631420108),(7,1121528811319918751),(8,12483674284),(9,1139536611417137192),(10,126455716831273),(11,119997251088368066493751321),(12,14610384314609596538926),(13,106115691282591),(14,72846562344937014544752692),(15,1040453574143393927),(16,1153027619828400287),(17,378322711275020294),(18,508962289740341333),(19,6247705145133938900292068507426841),(20,34155733486817281222803473),(21,4612235508163488948244),(22,12953559214),(23,689131016530862120),(24,139104932773974),(25,626472622171517556817992605841),(26,106115355779217),(27,8560118009300698333224),(28,7231862344207974834228),(30,56497869158019043824793587025449263124),(31,4169401060404111065105),(32,309517049934575516557490167833),(33,2292174755704676234238833057022001),(34,9002857882567748657204),(35,626472620400377873029344665640),(36,594277112988789785409853915271),(37,119861197504711),(38,139104328851662),(39,9334921797192131969076),(40,8744801627218558124072),(41,8080543202377630646412),(42,125905154768936),(43,9335151509363248971948),(44,869292045533061262),(45,132503634845841),(46,9076798003243573199052),(48,1843224),(49,16643702808),(50,51179983926258063825461147698253332505),(52,8191223660772573978766),(53,139104396026049),(54,9195020328),(55,118210855846020),(56,8191210147224980021380),(57,136903559790678),(58,9195003944),(59,84122371432488),(60,1008889889078911009),(61,9731907624),(62,10268778536),(64,529902414494705247877689942041),(65,9445602263833815277608),(66,8215358850745972588099440216162308),(67,420609776933041609161103093425636410490900),(70,436896998315573313),(75,16644759576),(82,9798992004),(88,7674638250120938897544),(89,72846340749789057327202344),(93,16175145000),(94,136901613223976),(96,9335178527112722612397),(97,1531277205459083332),(100,7748182559818357654923888069771280),(108,16710795289),(109,1121513967912951894),(110,131951395651636),(111,8117526762517664358547),(112,2535581006945672002919285360599106),(114,1085473623739867271),(117,10000310324),(118,37783101291041913840508953),(119,8560081975006121230376),(122,1139540462862303411),(129,33853944789819433645621292),(133,67077122334767),(135,12986944728737727643665),(136,633901773896676373164203671724),(140,277331515718263861816842534956),(141,544759510864026309691983413388),(143,136902151184436),(145,32040113279997874037760032),(146,66800826099900788803485832),(149,262469584605138265085242023954),(154,8228238752157246062732),(158,10330613552982870097937),(160,106114751766568),(162,97318390079528),(163,15033171992),(167,95118829191208),(169,891803996355960967),(172,76473561187227784720269500),(173,106114751782952),(179,132504104607784),(180,136904835899432),(181,16712015912),(183,53332153114689),(184,1126006022265364532),(185,132506789388328),(186,15638241320),(187,37783101291041914310328400),(189,67103500542410881387511967),(193,15638257704),(196,106115287646248),(197,132503030603816),(199,10773348927599370608644),(200,132503030849576),(201,97318524297256),(203,90718635196456),(204,96218475716648),(205,34155733495824480477544465),(207,125905692565556),(208,125905155432500),(210,127004801294376),(212,1044961022799028276),(216,5497692746047784935509),(218,139103590523025),(220,2150190459327278751536607739977749),(222,101716034101288),(224,6789194543930004275240),(225,8560118009300832550952),(226,16711688304),(230,1116998273120534569),(231,1085476375001964584),(234,1098981124422664244),(235,123159664394265),(237,1108007568553951429),(238,614089594669226572198767263903),(240,77378373754336014173110312),(242,16710942744),(244,9335137994716076277824),(245,1387177409069359124),(246,122112945239820544485171238),(250,8892407130296608497704),(253,4990076949781222689488938439311412),(256,6896603643066257636832965005320244),(257,4612122914324513988633),(261,633901471333126026386197577869),(265,871574470501428349508562632729),(267,2271904725501417417617634327117868),(268,138554371768461),(270,9076798001593969688708),(272,11363649242107861958661),(275,73752592410659409078820916),(276,1216014784571498502),(277,72543998632441403465932852),(278,16107044928),(280,72543998654959401602785332),(283,1026875694917255192),(285,9002857885867223064628),(288,262470492295739762522475143189),(292,222652782395396),(297,136904230830166),(298,8322211925),(299,25636462657),(304,5132053817309532422778026429218980),(306,7121298999746992742440),(329,12550823988),(330,563000535318700064),(333,1112492474402897972),(334,8560329703775375245478),(336,1139516821147476020),(340,37782326446705681499455508),(344,101715899752500),(345,134702590894132),(346,846777896022474804),(347,9002857885867223318580),(349,9482766002593492795444),(350,9002857882567748780084),(353,1080990919531618510),(364,549501283858915369),(366,309519165997544756919495245870),(368,170427859460137),(370,16443547700),(374,4612122919274463871008),(376,4612100385331395133472),(380,16980090932),(389,16442687540),(391,72846340956972236466946222),(392,436899197338763296),(393,1153060609606778932),(397,1022420481855488052),(399,118208171499572),(406,77380587498732847335899188),(407,1031425481684066356),(421,2031829),(429,213),(431,9335137996365948010660),(433,29319919527918514005606420),(441,462804790350093481308189430282135533568004),(442,16644751385),(444,138554573168781),(445,1085494519158989007),(446,140754468692020),(447,139100570148916),(458,1026937276964839556),(462,1468220762757849094),(477,9003074083391570321572),(481,1337691692459679785),(486,15053020595190753755202),(487,14647975849153043628057),(498,9445872508951535780027),(510,1720443783642538031),(513,14942245541958624911366),(514,227057338851375),(534,136355616866513),(537,1153054011261837488),(543,7637744768021773295752),(558,1720513053948624943),(589,15385147574503101579341),(591,168797668150216573936684183442075429158916),(607,1720437186572705854),(610,13023815693936053395461),(620,633901471333153050184327495877),(626,626472622134718654160500687036),(629,4612235513113841639501),(635,14647097636781151133702),(646,1612349146650951721),(648,136905304703001),(679,106390084249001693230407705),(689,623994323171112632275012427829),(693,1139544861982810300),(696,12953559092),(702,549499634591449126),(705,10920981420936486133777),(709,477416199211614252),(723,4612194978517433884692),(747,1531277205459083284),(753,8560284660081849057416),(781,4169401061503622692881),(786,3925084980185476497832361012339828235668865028),(798,139104865665236),(803,1153060608667254972),(806,2398355975300804935697),(825,3449113),(827,1769950938648330244),(829,136903425425432),(835,123622995615119364820508680),(837,8782592875430665097676256128008217),(838,3547445),(845,3481873),(846,3547409),(850,1396172514904227881),(852,3514649),(856,1117015317564457119),(859,3318049),(861,3252517),(863,3689691126248151072774),(870,3547433),(872,136902083264576),(874,1819512527466643500),(876,14499618272979467206722),(878,12544348973407935283220),(884,136902083084313),(887,3137847),(890,3547447),(902,3547457),(905,3252551),(939,3514721),(944,4612194984565821636688),(993,12953329680),(1006,67),(1036,130857387729111),(1039,2892073),(1052,563000535318757408),(1074,218257487503364),(1076,12987016787981905371153),(1124,3416421),(1126,108313439240333),(1132,3416445),(1139,3383679),(1140,3137917),(1144,101715093749800),(1149,1253460),(1151,688152),(1154,786456),(1156,14942340134597927993410),(1163,968365188880334983),(1164,3416405),(1165,29319919527918515348176916),(1175,3449173),(1179,210015110414398),(1184,4501500985682430394400),(1192,175926222913568),(1196,14610298741271156064322),(1199,1153060608666992819),(1201,262470492037476332793191841836),(1202,16980549684),(1204,67077121941551),(1210,210013231210558),(1217,1153060607593439420),(1222,1253462),(1232,3383655),(1238,1116998822943662096),(1242,16644759636),(1251,210027525054511),(1252,208915598639164),(1254,170428664791078),(1255,292761466791313440),(1265,36876406926329292692013126),(1266,549490835746865190),(1268,1711498158918287452),(1271,1914091971422290000),(1275,169328817643556),(1278,139102919516319),(1284,4501442454832206561312),(1286,29319919527907518889558048),(1310,136903559659604),(1313,40546159957512829663711936759556907028),(1321,8781650092015765151889),(1327,936845490254913669),(1328,1783483730447679532),(1329,37783433354950489835978772),(1341,11363577184513824161817),(1343,227055459901478),(1351,208915598762076),(1354,12987016787981436035104),(1359,12987070831176427241489),(1360,1711436585461653596),(1362,139104865722574),(1363,13429734148748914294845),(1366,1878069770868924493),(1367,36876406926330942429200416),(1368,10330559509787811454981),(1373,25636356155),(1378,14094897806459651350560),(1384,574473094822490826252609454212),(1385,1720442134375030846),(1394,9150521906050125414545),(1397,12986944723789791100945),(1406,29319919527918515347783700),(1438,1720443783642538049),(1441,139104395829441),(1465,4612181467719021535264),(1480,1130538761300140230),(1481,40546159957512829663820024801894563925),(1482,14093875484396838723671),(1483,1720443784515035223),(1499,252559716987521837668862312452),(1522,15033172055),(1529,1603336999258267693),(1533,4612149942519683522601),(1539,1720442134777831503),(1556,218258897125380),(1566,210014909087809),(1609,136902083084312),(1633,1116971878934913049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2673847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x643ee8289002d 0x5e30889690056 0x143460380f70739 0x5c36f89a111ce) (w 0x25a42c380190e26 0x18f200bc6110056 0xae00488b50696 0x278a045c00906e9)) (q (w 0x1fc2047c399097a 0x62c572408b8116 0x11c40454099886a 0x20c0ad802c813b) (w 0x50400840218042 0x4a419288cc805b 0x44c22080df08b2 0x110408980c50bba))) (q (q (w 0x39c086802f00ee 0x574247849710f6 0x6c4086402f8116 0x222c04e887b02c6) (w 0xac045807d0012 0x43406382a880ef 0x22c0ae88fb005e 0x2ec01b817d1006)) (q (w 0xac03b88b102ce 0x214c04588f100fa 0x22c24b88fa805f 0x27dc55d812a80ef) (w 0x1e9434688e7080a 0x184403b862b0f62 0x2444588ad096e 0x2444580fd0056)))) (q (q (q (w 0x1bbc170402f805e 0x6c038407787fa 0x27e47880208107 0x23ec2d380ff09ed) (w 0x19ac04f807714c2 0x22c426388ad10d6 0x22c42980091116 0xac18483010c46)) (q (w 0x279204fc803005e 0x9940e183330356 0x23c40b3807d0176 0x214c017809f05f6) (w 0x2444584b70116 0x1f6144802b0c22 0x1084081868d0441 0x246c5318c290e72))) (q (q (w 0x3fc0a884f70bae 0x21ec21c84970246 0x22c080886b013a 0x184425b809f0b46) (w 0x1b5435b8a610512 0x24445807d00ee 0xac18088ad0612 0x3fc011402f805e)) (q (w 0x5bc34681eb0546 0xac1828b3d0f7e 0xbc04581010512 0x22a011c0091116) (w 0x8e011889908ee 0x1faa015c09300b1 0x26343f1402f88f2 0x1de23a802280b3))))) (q (q (q (q (w 0x8a018c0311119 0x3ec33d407d88de 0x8c018825500fa 0x10a4006408b8012) (w 0x1d403680a4813b 0x206040887e80eb 0x1a343a880650425 0x36c00187391232)) (q (w 0x9a032c0230012 0x21c00c8a7b0d76 0x220c442858712d2 0x34c00480230006) (w 0xc241808289092e 0x114c2e480e10406 0x221442b80650dba 0x125c06980031106))) (q (q (w 0x24045807d10e2 0x5c011816b0046 0x21c442580d3092e 0x2443f88851106) (w 0x1f404580230006 0x2a841b9401781f6 0x107c1cd891911b2 0x3540bb89e30f6e)) (q (w 0x12dc0478b97019a 0x10e430885870b4e 0x19ec01781e5092e 0x1f74004805900fa) (w 0x660a380230116 0x3ec0404017802e 0x22c00b807d0012 0x6611680178032)))) (q (q (q (w 0x158c013c4790045 0x22c31188970032 0x5e03b801700fa 0x212c06d800f0ff9) (w 0x3e01180170012 0x53402084990529 0x8c018888510ae 0x21fa00cc009001e)) (q (w 0x21c4011801908da 0x11d404040198012 0x240118031001e 0x3e07d80190892) (w 0x2fec3ed401991fe 0x3c01180030fd2 0x24bc1c180c2805f 0xe5c03c87ab039e))) (q (q (w 0x125c04681231392 0xc143f587dd028e 0x5c2d181c50fb6 0x16400c82550046) (w 0x8c23a8009001e 0x16400c8255005e 0x5c2d181c50012 0x1dc0a3800f0046)) (q (w 0xb2004c027001e 0x10cc006400f82b6 0x66217809c802f 0xb0c20a84c30285) (w 0xdec0ac40239032 0x108c05540278bf6 0xb602f814b04ba 0x292017c4d90789)))))) (q (q (q (q (q (w 0x57c14180e514be 0x29403380488083 0x6401a804994be 0x10621a804080cb) (w 0x42024c0190091 0x3ec018407782b6 0x1f60ea801080f3 0x462040c31b09f1)) (q (w 0x112447f408787c6 0x1fc400088528117 0x8340288080811b 0x2402a803705ca) (w 0x2060b7887a80a3 0x24046806306b6 0x19e03380b080c7 0x3ac00684c30439))) (q (q (w 0x260c19685df0af2 0x27f417c831309ca 0x1f2006c009063e 0x26c21f8125046a) (w 0x554025801914a6 0x27f402684ab0026 0x2403d805505ca 0x135c25980868027)) (q (w 0x43a00ccac509a6 0x4f4432849f12b2 0x24150404d81ee 0x27f418f804880f7) (w 0x57c03d80350012 0x52c558804c80fb 0x1da026c4950922 0x1b4149803700a2)))) (q (q (q (w 0xb942b88231056e 0x240c4817500aa 0x15b417c8260806f 0xb942478497116a) (w 0x5cc02a835b10f6 0x27a410040518012 0x1b6004891911b2 0x271c0648421042d)) (q (w 0x1edc4a8854f187a 0x1b438286ed0ea2 0xc1c17683110972 0x20e419d82fb05fe) (w 0x243088055029a 0xad418d8b92810f 0x214c2b88189011b 0x21ec1728611010e))) (q (q (w 0x5cc02a88ad06b6 0x14600488b100a2 0xd7c2f681dd1005 0x95445a888b0ada) (w 0x21ec02a817300a2 0x14600488b106b6 0x9bc04a842d00cd 0x29432680570f9e)) (q (w 0xadc19780c7033e 0x192407a833b0576 0xbe41bf856b0c8e 0x123c24b88b50ada) (w 0x241ad887b05ca 0x1efc00c862680cf 0xc1c345875b0f62 0x660a686111072))))) (q (q (q (q (w 0x23600482e50119 0xd6c43d84e30031 0xd340e68067115a 0x22c43ee80510202) (w 0x904326408f80c6 0x16dc1f240958842 0x12c04d841700b6 0x1f3c0da803315ca)) (q (w 0x135c25784b9012a 0xcec18888ad09a6 0x10b40a6835b10f6 0xbe4172856d0ad6) (w 0x9240f640338012 0x1c3437a895101ee 0x6cc019875b098a 0x22b443d80271152))) (q (q (w 0xd6c40182f9029a 0x22d4445837f0012 0x734033808f04aa 0x22c41ad887b069a) (w 0x18c08087dd00a2 0x7a445a40278012 0xd6c43d848f092e 0x189c553862a8067)) (q (w 0x1dec1e786a311b2 0x1f3c54f89591212 0x12dc445831f0082 0x184445888ad09a6) (w 0x330a025c0091006 0x200c458804b0082 0x200c07d888b063e 0x15c4019805109c6)))) (q (q (q (w 0x21ec45a88b110a6 0x22a2020c00906b6 0x46400e849b0d4a 0x25d449b8ad30b0a) (w 0x222c2aa82090b16 0x184407d86270c56 0x15c401988ad09c6 0x21ec45a88b110a6)) (q (w 0x23643ad86f506b6 0x1043a788e70ea2 0x1f740318051004e 0x9c429806b0012) (w 0x34401401d9162 0x19c42478497116a 0x21ec07d888b098e 0x1ac4009402786b6))) (q (q (w 0x2402a800d036a 0x17b4022821c801b 0xc7c17285e10bde 0x2a5402140138012) (w 0x1c143a889510067 0xbec17f84b900da 0x22d4308883905da 0xfc40187cf001a)) (q (w 0x5d402a88ad004e 0x222c26385a30ce2 0x21ec19d831101f6 0x24429814d06b6) (w 0x342d18036801b 0x3600e80630fba 0x3cc25f8ab10c49 0xec47386730eae))))))) (q (q (q (q (q (q (w 0x8ac38187070e16 0xcec0e689510622 0x1f741a6814d04b6 0x168c456835b10f6) (w 0x240318101003a 0x244114845c804f 0x374041803b0182 0x2a403f811b01d6)) (q (w 0x239c34d86950156 0x1a9c25784b90db2 0x123c24884950d42 0x108c014813d0336) (w 0x1f3c0a5805f04ba 0x27f418f807b00fa 0xd6c43d880302ae 0x2417c85a3115a))) (q (q (w 0x19cc3aa804c8083 0x1fc01686990d36 0x742016c48f0236 0x2440f781ad031e) (w 0x1a5408d8aa50802 0x100c33b807f0d7a 0x1a7407b80ab0152 0xb4434875b0d9a)) (q (w 0x52c02f825d0846 0xc7c03d807d0f9e 0x344065880313fa 0x9c4298041018e) (w 0x95445a888b05f2 0xd6c43d87dd09c6 0x3400e85a3115a 0xbc2016c00900c6)))) (q (q (q (w 0x53419d802705f6 0xd6c43d849700c6 0x294015836c804f 0x15c40cf81a10036) (w 0xae0048155063e 0x4c0b884c100c9 0x55418f85710bce 0x1bc0a940138012)) (q (w 0x540ea80eb01ba 0x15f4199836d006a 0x148c45485870366 0x55401580131486) (w 0x200c44587cf063e 0x18c17285a70052 0x18441ad887b092e 0x742d186230cd6))) (q (q (w 0x9c4298571098e 0x56004800d005a 0x6a41c686b10439 0xa600482e509fa) (w 0xdb43b084231359 0xccc19f834105ba 0x2dcc2be84b90966 0x148c45485870366)) (q (w 0x17942f785f10052 0x125c17281d5057a 0x19ac308835b10f6 0x15c426385a30c46) (w 0xa60048157063e 0x108c45484af155d 0x6c3e7802300e2 0xa40cf81a10056))))) (q (q (q (q (w 0x168c311866b0c22 0x8e0048157098e 0x2b9402983790775 0x4c0ea89ad00ca) (w 0x8c0a587cf0056 0x222c401831f02ae 0x15c400a80fb018e 0x188c335802710a6)) (q (w 0x131c3ee82e5005a 0x18c006801d0b46 0xd6c33d400d8012 0x11e40b787da8027) (w 0x714006846900b2 0x1e200ac00d0026 0x54006801d88d2 0x3ec44280868047))) (q (q (w 0x3642998469092e 0x2a3c4748256804f 0x36401384970032 0x660e286e909c6) (w 0x62013c2fb0119 0x8c00680150fba 0x184401388388033 0x1540b4808c8047)) (q (w 0x6428840278012 0x3200ac00d002a 0x3f435f40138026 0x246424d839b0186) (w 0x12dc2d387b713c6 0x95421c8611172a 0x794271846900b2 0x4e00a800d0026)))) (q (q (q (w 0x96c16c85cb139d 0x207c2c140198366 0x364009402990d2 0x125c011402b801a) (w 0xac0a680fb0062 0x11a429c8055017a 0x8e004800d0026 0x8a015c2550061)) (q (w 0x54009814d0032 0x8e07d88828033 0x3400184690032 0xdc42540198026) (w 0x11a401585a301da 0x9c2b8884e805b 0xac24b8611005a 0x6406c800308d2))) (q (q (w 0x3405e8013002a 0x242b840278012 0x74c1e180688057 0x1f1c0be82450126) (w 0x11a404683670ffa 0x47c2b882310f86 0xa42be83330da2 0x161c00e84970c22)) (q (w 0x3642d181b301f6 0x8a00ec0090a72 0x9c001801d08d2 0x640098015001a) (w 0x3600482b68007 0xad2009c0090579 0x2415840158012 0x7600489648033)))))) (q (q (q (q (q (w 0xa4a011c0090565 0x2417c40278012 0xb6004830a8053 0xc7a01ac0090625) (w 0x2400240378012 0x106004823a800b 0xa6a021c00906f9 0x241bf40458012)) (q (w 0xe600480388097 0x3aa026c00901b9 0x240ea40518012 0x6004800080a7) (w 0x13a02ac0090311 0x240cb404f8012 0x16e004814e80b3 0x7ea02fc00903c1))) (q (q (w 0x2405940638012 0x19e004823680cb 0x2412004c009044d 0x11a444c40698006) (w 0x1a400181d70006 0xdd2035c4650007 0x1a4001806b08ea 0x1a6039888a8007)) (q (w 0x1cbc3a7803d09ad 0x144009403d8d42 0x1b64da888a80d7 0x64c088861f0021) (w 0x46001801d028a 0xa40aa80370092 0x27f4024407193fa 0x2b42024c03702aa)))) (q (q (q (w 0x172039c00300de 0x17942f8805d8d62 0x4c403980090112 0x6641874009806e) (w 0x454099800b122e 0x1cc1e2812f072a 0x1d405d806f014a 0x17203cc003006e)) (q (w 0x17942f880f50ae6 0x1e409a829c80bb 0x6f402c806f00e6 0x1d405d80090026) (w 0x15a004c42d006e 0x2c077821b0332 0xe542b986490c3e 0x1bc0528073078a))) (q (q (w 0xa405d801900a2 0x2200cc00300ea 0x10b400c802900ba 0x70a00cc03713fa) (w 0x15cc02b81910332 0x1bc05283c5072a 0x17400c804100ca 0xdc4fe8075085a)) (q (w 0x22c405d84491006 0x22d4014802d091e 0x2e4202bc003092e 0xe542b986490bbe) (w 0x64020806f078a 0x1d401480bb00ba 0xc4fe842d006e 0x2fcc0dc8bb68033))))) (q (q (q (q (w 0x239c53f8357138e 0x3dc38686f51192 0x1d443a784c50196 0xd8c2e386190eb6) (w 0xcec5068a0909a6 0x110c0bd4041829a 0x17942f881da80bb 0x1742168009078a)) (q (w 0x2601b80750176 0x298436a84c50109 0x106426e810b0a9e 0xe5400f83c51152) (w 0x22b422483d30886 0x20e417f83070c22 0xc01d88a3029a 0x10b42f184ac803f))) (q (q (w 0x1bc0528009003e 0xdc03a80bb0892 0x22d441c82fb1006 0xe2004c899029a) (w 0x117c0ed83b50416 0x4c00585e50be2 0x2ec004805900a6 0xbec401803700ea)) (q (w 0x22640a688b51072 0x7d42e240098006 0x1bc01c82190b7a 0x76c1d383b50742) (w 0x17542ed802308be 0x8e00180750176 0x30f42168585005d 0x1bc05288e7003e)))) (q (q (q (w 0x22b40638051007a 0x18444018037029a 0x2502017c003116a 0xf742c28963049a) (w 0x10b41e2839509b2 0x112403780a5003e 0xcec18888ad0fba 0x20e417f83070c22)) (q (w 0x7e00188b5029a 0x200c01b80230011 0xbc00f8059002a 0x19b445a883905f6) (w 0x12bc03a80bb029a 0x2643e780410972 0x15c40188b1006e 0x22643ee88ad1146))) (q (q (w 0x12ac1ca40098006 0x2ec0378019078a 0x10b400e803700ea 0x1a1a00cc00313fa) (w 0x2bac26b83cd014e 0x273c37986a90eae 0xa1c07781ab139a 0x14402980130016)) (q (w 0x74014801900b2 0x10425784b90012 0xdc03a80990f9e 0x1f7422480571006) (w 0x53418888a3115a 0x22c405d833b1132 0x12440140098006 0xcec30d87cf0022)))))))) (q (q (q (q (q (w 0x1aa005c0290b46 0x200c01b821d00b2 0x177c2f5800b095e 0xb40148983006a) (w 0x2e2478497116a 0xbec45a80110091 0xd5a008ca0d05da 0xbfc38687570066)) (q (w 0x2a8441c87b10f5e 0x1c445a40138676 0x1f3c00884b90026 0x19c4005803f1006) (w 0x22b43ee80090b46 0x22640a683111146 0x25c00280030676 0x214c001806d1132))) (q (q (w 0x6c1b340099116 0x702005c02b02ae 0x4602a814100b6 0xca40b3866100bd) (w 0x29402c80148027 0x7e02280628033 0x2a00cc04d0031 0x19ac0b380bb00ca)) (q (w 0x15401b802100ea 0x2d0c02180168043 0x70a00bc1670cc2 0x640d2801100ee) (w 0xdc03d801700ea 0x460c1832900aa 0x16c2ba895f0019 0x15433080130036)))) (q (q (q (w 0x200a006c329003a 0x222c44c80050042 0xc00480010fe2 0x3600688028027) (w 0x22a43aa858713dd 0x200c023801109aa 0x7424786490aaa 0x5e30783291162)) (q (w 0x16c007800b1005 0x31c0278015004e 0x118443d801715fa 0x2e2e480550652) (w 0x52c401807d0f9d 0x7a007c0010fe2 0x200c0ab808300b6 0x3c0058015895e))) (q (q (w 0x12c00c8007003a 0x3444c80550652 0x2e00480131116 0x11c0088aaf1151) (w 0x2264458800f1006 0x1c0058015001a 0x74445800d0032 0x2402a804b0652)) (q (w 0x22643f880050026 0x1600180090002 0x2ab427587510a9d 0x1374308810b12c6) (w 0x12003c2ff060e 0x12e4003400988d2 0x125c18882ed1072 0x215c19d846f10e2))))) (q (q (q (w 0x26343f1814d110a 0x1403488810062 0x1e004884b0006 0x215c03480e11479) (w 0xc44088850062 0x1400382528017 0x21fc0058005038a 0x1f82002c0050012)) (q (w 0x12003c47902de 0x2e045800981f6 0x2c42980810009 0x34003846f001b) (w 0x324a003c009000a 0x1e00680070012 0x3ec00380010fe1 0x2600381c5000a))) (q (w 0xd3403380250fc1 0x2c07d80030002 0x2f940028009000e 0xe2328001800a) (w 0x400184751115 0x3ec03080008007 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h108 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2673847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3973 u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1077 21),Z1958,(R u121 Z2981 121)⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4125,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1227,Z2299,Z3327⟩,⟨Z565,Z1507,Z2593,Z3613⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2803,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2026,(R Z3155 u127 127)⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,Z1305,Z2358,Z3432⟩,⟨(R u78 Z708 78),(R u78 Z1538 78),Z2675,Z3661⟩,⟨Z929,(R u100 Z1796 100),(R Z2858 u127 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R u121 Z2100 121),Z3205⟩,⟨(R u65 Z449 65),(R u27 (R u11 Z1353 11) 27),Z2421,Z3505⟩,⟨Z774,(R u63 (R u27 Z1571 27) 63),Z2691,Z3721⟩,⟨Z972,(R u108 (R u100 Z1862 100) 108),Z2908,Z3895⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4088,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1205,(R u108 (R u100 Z2251 100) 108),Z3305⟩,⟨Z495,(R Z1444 u91 91),(R u121 Z2516 121),Z3564⟩,⟨Z813,Z1647,Z2769,Z3776⟩,⟨Z1026,(R u37 Z1907 37),(R u121 Z2936 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u108 Z3084 108)⟩,⟨⟨(R u78 Z291 78),Z4129,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2320 101),Z3334⟩,⟨(R (R Z591 u28 28) u44 44),Z1518,(R (R Z2616 u52 52) u59 59),Z3617⟩,⟨Z901,(R Z1734 u36 36),(R u63 Z2814 63),Z3827⟩⟩,⟨⟨⟨Z61,Z4024,Z61,Z61⟩,(R u21 Z1143 21),(R u100 Z2044 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z378,(R Z4151 u60 60),Z378,Z378⟩,(R Z1313 u58 58),(R u78 Z2374 78),Z3437⟩,⟨(R u78 Z719 78),(R u78 Z1542 78),(R u100 Z2679 100),Z3668⟩,⟨Z934,(R u100 Z1800 100),Z2869,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,Z2117,Z3209⟩,⟨Z462,Z1431,Z2437,Z3512⟩,⟨Z794,(R (R Z1602 u91 91) u127 127),(R u37 (R u21 Z2716 21) 37),Z3746⟩,⟨(R Z988 u91 91),(R u37 Z1875 37),(R u57 Z2924 57),Z3909⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,Z1215,(R u108 (R u100 Z2257 100) 108),Z3310⟩,⟨Z499,(R u21 Z1452 21),Z2560,Z3570⟩,⟨Z820,Z1654,Z2777,Z3783⟩,⟨Z1039,(R u37 Z1911 37),(R u121 Z2940 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4134,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 (R u27 Z1251 27) 57),Z2330,Z3351⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1526 u14 14),Z2636,Z3632⟩,⟨Z920,(R u100 Z1752 100),(R u63 Z2826 63),Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2053,Z3188⟩,⟨⟨Z402,(R Z4162 u60 60),Z402,Z402⟩,Z1328,Z2383,Z3449⟩,⟨(R u78 Z723 78),(R u78 Z1546 78),(R u100 Z2683 100),Z3708⟩,⟨(R u27 Z944 27),(R u100 Z1845 100),(R (R Z2884 u52 52) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R (R Z2141 u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z474,Z1435,(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨(R (R Z798 u14 14) u15 15),Z1609,(R u101 (R u85 Z2742 85) 101),Z3759⟩,⟨(R Z1010 u28 28),(R u101 Z1890 101),(R u57 Z2928 57),(R Z3919 u15 15)⟩⟩,⟨⟨⟨Z181,Z4114,Z181,Z181⟩,Z1219,(R u108 (R u100 Z2264 100) 108),(R Z3315 u127 127)⟩,⟨Z509,(R u85 Z1482 85),(R Z2566 u58 58),Z3577⟩,⟨(R u21 (R u1 Z847 1) 21),Z1658,Z2792,Z3789⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2944 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4011 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),Z2011,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z334,(R Z4138 u60 60),Z334,Z334⟩,(R Z1282 u91 91),Z2343,Z3394⟩,⟨Z656,(R u78 Z1532 78),Z2643,Z3644⟩,⟨Z924,Z1782,Z2842,Z3840⟩⟩,⟨⟨⟨Z87,Z4035,Z87,Z87⟩,(R u85 Z1167 85),(R u57 Z2067 57),Z3198⟩,⟨Z406,Z1337,(R u63 Z2390 63),Z3488⟩,⟨Z770,(R u27 Z1558 27),(R u100 Z2687 100),Z3715⟩,⟨(R u27 Z956 27),(R u108 (R u100 Z1855 100) 108),Z2900,Z3883⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,Z1199,Z2168,Z3301⟩,⟨(R Z481 u14 14),Z1439,Z2485,Z3536⟩,⟨(R u78 Z807 78),(R (R Z1632 u28 28) u64 64),Z2765,Z3763⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z2932 121),Z3923⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4120,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1223,(R u108 (R u100 Z2269 100) 108),Z3321⟩,⟨(R u11 Z521 11),Z1496,Z2589,Z3596⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),Z2796,Z3813⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),(R u121 Z2976 121),(R Z3966 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u15 15) u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u121 Z2982 121)⟩,⟨⟨(R u78 Z284 78),Z4126,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1228,(R u101 Z2304 101),Z3328⟩,⟨(R u11 Z566 11),Z1511,Z2594,Z3614⟩,⟨Z897,Z1712,Z2804,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4020,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),Z2031,Z3158⟩,⟨⟨(R Z349 u69 69),(R Z4145 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u78 Z2365 78),Z3433⟩,⟨(R u78 Z710 78),Z1539,(R u100 Z2676 100),Z3663⟩,⟨Z930,(R u100 Z1797 100),Z2859,Z3868⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4045,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1180,(R u121 Z2102 121),Z3206⟩,⟨(R u65 Z450 65),(R u27 (R u11 Z1355 11) 27),Z2426,Z3508⟩,⟨(R Z775 u75 75),Z1582,(R u100 Z2692 100),Z3722⟩,⟨Z981,(R u108 (R u100 Z1864 100) 108),Z2910,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4090,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1206,(R u108 Z2252 108),Z3306⟩,⟨(R u78 Z496 78),(R Z1445 u91 91),Z2541,Z3566⟩,⟨(R u78 Z815 78),Z1650,Z2770,Z3778⟩,⟨Z1036,(R u37 Z1908 37),(R u121 Z2937 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u108 Z3097 108)⟩,⟨⟨(R u78 Z293 78),(R Z4130 u60 60),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1242 57),(R u101 Z2322 101),Z3337⟩,⟨(R u108 Z607 108),(R Z1521 u14 14),(R (R Z2618 u52 52) u59 59),Z3618⟩,⟨Z903,(R Z1735 u36 36),(R u63 Z2815 63),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),Z2047,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z379,Z4154,Z379,Z379⟩,(R (R Z1314 u28 28) u58 58),(R u78 Z2375 78),Z3439⟩,⟨(R u78 Z720 78),(R u78 Z1543 78),Z2680,Z3670⟩,⟨Z936,(R u100 Z1801 100),(R (R Z2880 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2135,Z3210⟩,⟨Z463,Z1432,Z2439,Z3514⟩,⟨Z795,(R (R Z1604 u91 91) u127 127),(R u37 (R u21 Z2719 21) 37),Z3749⟩,⟨Z989,(R u37 Z1879 37),(R u57 Z2925 57),Z3910⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4097 u60 60),(R u100 Z176 100),(R u100 Z176 100)⟩,Z1216,(R u108 (R u100 Z2258 100) 108),(R Z3311 u127 127)⟩,⟨(R u78 Z502 78),(R u21 Z1456 21),(R (R Z2562 u52 52) u58 58),Z3572⟩,⟨Z822,Z1655,Z2778,Z3784⟩,⟨Z1040,(R u37 Z1913 37),(R u121 Z2941 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4004,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z3111 57)⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,(R u121 Z1268 121),Z2335,Z3378⟩,⟨(R u78 Z645 78),Z1527,Z2639,Z3635⟩,⟨Z921,(R u100 Z1754 100),Z2829,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u100 Z2054 100),Z3192⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,Z1329,(R u63 Z2385 63),Z3470⟩,⟨Z752,Z1553,Z2684,Z3710⟩,⟨(R u27 Z945 27),(R u108 (R u100 Z1846 100) 108),(R (R Z2885 u52 52) u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4076 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1194,(R (R Z2143 u44 44) u58 58),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z475,Z1436,(R (R Z2458 u44 44) u64 64),Z3521⟩,⟨(R u78 Z804 78),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3920⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4116,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1220,(R u108 Z2265 108),Z3317⟩,⟨(R u27 (R u11 Z515 11) 27),(R u85 Z1487 85),(R (R Z2567 u52 52) u58 58),Z3578⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2793,Z3791⟩,⟨(R u85 Z1060 85),(R u101 Z1936 101),(R u121 Z2945 121),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4012 u60 60),Z35,Z35⟩,Z1128,Z2019,(R u57 Z3124 57)⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,Z1288,Z2346,Z3395⟩,⟨(R Z670 u69 69),Z1533,Z2644,Z3645⟩,⟨Z925,Z1785,Z2851,Z3841⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1168 85),(R u57 Z2070 57),Z3201⟩,⟨(R u11 (R u1 Z408 1) 11),Z1338,(R u63 Z2394 63),Z3491⟩,⟨(R Z771 u75 75),(R u63 (R u27 Z1560 27) 63),Z2688,Z3716⟩,⟨Z959,(R u100 Z1856 100),Z2905,Z3884⟩⟩,⟨⟨⟨Z152,Z4085,Z152,Z152⟩,Z1200,Z2170,Z3302⟩,⟨(R u78 Z486 78),Z1440,Z2488,Z3540⟩,⟨Z808,Z1639,Z2766,Z3764⟩,⟨Z1017,(R u101 (R Z1904 u69 69) 101),(R u121 Z2933 121),Z3925⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4121 u60 60),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1224,(R u108 Z2272 108),Z3322⟩,⟨(R u27 (R u11 Z522 11) 27),Z1500,Z2590,Z3598⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2797,Z3816⟩,⟨(R u85 Z1069 85),(R u101 Z1940 101),(R u121 Z2977 121),(R Z3970 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u121 Z3027 121)⟩,⟨⟨(R u78 Z287 78),Z4127,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1230,(R u101 Z2313 101),Z3331⟩,⟨(R u11 Z570 11),Z1513,Z2613,Z3615⟩,⟨Z898,Z1729,Z2806,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1141 21),(R Z2034 u36 36),Z3178⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),Z2369,Z3434⟩,⟨(R u78 Z715 78),(R u78 Z1540 78),Z2677,Z3665⟩,⟨Z932,(R u100 Z1798 100),Z2862,Z3873⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4046,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1182,(R u121 Z2106 121),Z3207⟩,⟨(R Z455 u75 75),(R u27 (R u11 Z1358 11) 27),(R Z2429 u127 127),Z3509⟩,⟨(R Z776 u75 75),Z1587,(R u100 Z2693 100),Z3724⟩,⟨(R Z983 u91 91),(R u100 Z1867 100),Z2911,Z3903⟩⟩,⟨⟨⟨Z173,Z4093,Z173,Z173⟩,Z1213,(R u108 (R u100 Z2254 100) 108),Z3308⟩,⟨(R u78 Z497 78),Z1447,Z2547,Z3568⟩,⟨(R u78 Z817 78),Z1651,Z2771,Z3780⟩,⟨Z1037,(R u37 Z1909 37),(R u121 Z2938 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u101 Z1995 101),Z3100⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),Z2325,Z3339⟩,⟨(R Z612 u75 75),(R Z1524 u14 14),(R (R Z2619 u52 52) u59 59),Z3619⟩,⟨Z906,(R u100 Z1750 100),(R u63 Z2823 63),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1154,(R u100 Z2049 100),(R Z3182 u64 64)⟩,⟨⟨Z400,(R Z4156 u60 60),Z400,Z400⟩,Z1316,Z2376,Z3445⟩,⟨(R u78 Z721 78),Z1544,(R u100 Z2681 100),Z3696⟩,⟨(R u27 Z941 27),Z1808,(R (R Z2881 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R (R Z2138 u44 44) u58 58),(R u63 Z3231 63)⟩,⟨Z469,Z1433,Z2444,Z3515⟩,⟨Z796,Z1606,(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z3912⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4098 u60 60),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1217,(R u108 Z2261 108),(R Z3313 u127 127)⟩,⟨(R u78 Z504 78),Z1470,(R (R Z2563 u52 52) u58 58),Z3574⟩,⟨(R u21 (R u1 Z836 1) 21),Z1656,Z2790,Z3786⟩,⟨Z1041,(R u101 Z1932 101),(R u121 Z2942 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,(R u121 Z1271 121),Z2340,Z3384⟩,⟨(R u78 Z647 78),(R u78 Z1529 78),Z2641,Z3639⟩,⟨Z922,Z1763,Z2838,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4031 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u100 Z2056 100),Z3196⟩,⟨⟨Z404,(R Z4165 u60 60),Z404,Z404⟩,Z1335,Z2387,Z3471⟩,⟨Z754,(R u27 Z1554 27),(R u100 Z2685 100),Z3712⟩,⟨Z946,(R u108 (R u100 Z1849 100) 108),Z2887,Z3881⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4082,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1195,(R u108 Z2154 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z479,Z1437,(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨(R u78 Z805 78),(R (R Z1629 u28 28) u64 64),Z2753,Z3761⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1894 101),(R u121 Z2930 121),Z3921⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4117,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1221,(R u108 (R u100 Z2266 100) 108),Z3318⟩,⟨(R u11 Z516 11),(R u85 Z1490 85),Z2586,Z3579⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),Z2794,Z3792⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R u121 Z2973 121),(R Z3963 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,Z2020,(R u121 Z3137 121)⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,Z1293,(R Z2353 u14 14),Z3399⟩,⟨(R u78 Z698 78),(R u78 Z1536 78),Z2645,Z3649⟩,⟨Z926,(R Z1787 u36 36),(R Z2853 u127 127),Z3854⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4041,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1169 85),(R u57 Z2074 57),Z3202⟩,⟨(R u11 (R u1 Z417 1) 11),Z1339,(R u63 Z2399 63),Z3495⟩,⟨(R Z772 u75 75),(R u63 Z1562 63),(R u100 Z2689 100),Z3718⟩,⟨Z968,(R u108 (R u100 Z1858 100) 108),Z2906,Z3885⟩⟩,⟨⟨⟨Z155,Z4086,Z155,Z155⟩,Z1201,(R (R Z2191 u44 44) u59 59),Z3303⟩,⟨(R u78 Z491 78),(R Z1441 u91 91),(R u57 Z2490 57),Z3545⟩,⟨Z809,Z1641,Z2767,Z3774⟩,⟨Z1020,Z1905,(R u121 Z2934 121),Z3926⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4122,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1225,Z2276,Z3323⟩,⟨(R u27 (R u11 Z528 11) 27),Z1501,Z2591,Z3603⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2799,Z3817⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u121 Z2978 121),(R Z3971 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u121 Z3039 121)⟩,⟨⟨(R u78 Z288 78),Z4128,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1235,(R u101 Z2317 101),Z3333⟩,⟨Z576,Z1515,(R (R Z2615 u52 52) u59 59),Z3616⟩,⟨Z899,Z1732,(R u63 Z2811 63),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4023,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1142 21),(R u100 Z2043 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R (R Z1312 u28 28) u58 58),(R u78 Z2371 78),Z3436⟩,⟨(R u78 Z718 78),Z1541,Z2678,Z3666⟩,⟨Z933,(R u100 Z1799 100),Z2863,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4047 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,Z2112,Z3208⟩,⟨Z459,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2435,Z3510⟩,⟨Z777,(R (R Z1601 u91 91) u127 127),(R u37 (R u21 Z2710 21) 37),Z3735⟩,⟨(R Z984 u91 91),(R u37 Z1873 37),(R u57 Z2923 57),Z3908⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4095,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1214,(R u108 Z2255 108),Z3309⟩,⟨(R u78 Z498 78),(R u21 Z1449 21),Z2548,Z3569⟩,⟨(R u78 Z819 78),Z1653,Z2776,Z3782⟩,⟨Z1038,(R u37 Z1910 37),(R u121 Z2939 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u101 Z1996 101),Z3105⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4133,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 (R u27 Z1248 27) 57),Z2329,Z3341⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),Z2630,Z3620⟩,⟨Z908,(R u100 Z1751 100),(R u63 Z2824 63),Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4027,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u100 Z2050 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z401,(R Z4157 u60 60),Z401,Z401⟩,Z1325,Z2382,Z3446⟩,⟨(R u78 Z722 78),(R u78 Z1545 78),Z2682,Z3707⟩,⟨Z943,Z1811,(R Z2883 u64 64),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z473,Z1434,Z2450,Z3517⟩,⟨Z797,Z1608,(R u101 (R u85 Z2736 85) 101),Z3758⟩,⟨Z995,(R u101 Z1889 101),(R u57 Z2927 57),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4100,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1218,(R u108 (R u100 Z2263 100) 108),(R Z3314 u127 127)⟩,⟨Z505,(R u85 Z1475 85),(R (R Z2565 u52 52) u58 58),Z3575⟩,⟨(R u21 (R u1 Z842 1) 21),Z1657,Z2791,Z3787⟩,⟨(R u21 Z1044 21),(R u101 Z1933 101),(R u121 Z2943 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),Z2009,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z333,Z4137,Z333,Z333⟩,(R u121 Z1280 121),Z2341,Z3390⟩,⟨(R u78 Z648 78),Z1530,Z2642,Z3641⟩,⟨Z923,Z1765,Z2839,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),Z2064,Z3197⟩,⟨Z405,Z1336,(R u63 Z2388 63),Z3473⟩,⟨Z764,(R u63 Z1557 63),Z2686,Z3713⟩,⟨(R u27 Z954 27),(R u108 (R u100 Z1853 100) 108),Z2894,Z3882⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1197,Z2161,(R u63 (R Z3237 u59 59) 63)⟩,⟨(R Z480 u14 14),Z1438,(R (R Z2461 u44 44) u64 64),Z3525⟩,⟨(R u78 Z806 78),(R (R Z1631 u28 28) u64 64),Z2764,Z3762⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1895 101),(R u121 Z2931 121),Z3922⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1222,(R u108 (R u100 Z2267 100) 108),Z3319⟩,⟨(R u27 (R u11 Z520 11) 27),(R u85 Z1493 85),Z2588,Z3591⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),Z2795,Z3810⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z2974 121),(R Z3964 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2025,(R u121 Z3138 121)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,Z1294,(R Z2354 u14 14),Z3412⟩,⟨(R u78 Z701 78),Z1537,Z2674,Z3651⟩,⟨Z927,(R Z1788 u36 36),(R Z2856 u127 127),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u57 Z2083 57),Z3204⟩,⟨(R u11 (R u1 Z421 1) 11),Z1340,Z2417,Z3500⟩,⟨(R Z773 u75 75),(R u63 (R u27 Z1566 27) 63),(R u100 Z2690 100),Z3719⟩,⟨Z969,(R u108 (R u100 Z1859 100) 108),Z2907,Z3886⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,Z1202,(R Z2222 u75 75),Z3304⟩,⟨(R u78 Z492 78),(R Z1442 u91 91),Z2511,Z3563⟩,⟨Z811,Z1645,Z2768,Z3775⟩,⟨Z1023,(R u37 Z1906 37),(R u121 Z2935 121),Z3927⟩⟩,⟨⟨⟨Z247,Z4124,Z247,Z247⟩,Z1226,(R u37 Z2278 37),Z3325⟩,⟨(R u27 (R u11 Z532 11) 27),Z1504,Z2592,Z3604⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),Z2802,Z3818⟩,⟨Z1076,Z1957,(R u121 Z2979 121),(R Z3972 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
