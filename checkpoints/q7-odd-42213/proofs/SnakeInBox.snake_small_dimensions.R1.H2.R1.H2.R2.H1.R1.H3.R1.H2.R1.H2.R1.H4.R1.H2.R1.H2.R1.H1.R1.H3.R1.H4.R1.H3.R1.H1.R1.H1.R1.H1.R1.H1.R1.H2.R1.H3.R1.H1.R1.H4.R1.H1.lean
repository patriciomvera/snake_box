import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2510930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (lf 15906218125) (lf 62127843434569) (lf 2023603)) (node (node (lf 110512261177481) (lf 1925216) (lf 110512261177481) (lf 110512261177481)) (lf 846776247694688404) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 10134659209) (lf 17114325167) (lf 55531981545509) (lf 3309867)) (node (lf 99517413499013) (lf 43985364631560) (lf 68727060930661) (lf 9663922192))) (node (node (node (lf 4630585349) (lf 125356405981236) (lf 4630585349) (lf 4630585349)) (lf 12819226767) (lf 1080978823360118984) (lf 2023655)) (node (node (lf 936845489248239752) (lf 16912449643) (lf 936845489248239752) (lf 936845489248239752)) (lf 12416622761) (lf 68725718556749) (lf 3162371)) (node (lf 6241624093) (lf 46734412161093) (lf 61029808136231) (lf 3293509)) (node (lf 15503532199) (lf 1679555) (lf 130307497500845) (lf 13087506460))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (lf 97318524493969) (lf 51132995625029) (lf 8255135803)) (node (lf 46731190509573) (lf 8389107771) (lf 53332690034775) (lf 3227925)) (node (lf 253969) (lf 8412634141899923931268) (lf 128108608659625) (lf 3178845)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 110621361574202983892762670) (lf 548894))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 51682885648454) (lf 141304224768189)) (node (lf 99516339626117) (lf 103915996946589) (lf 140202699579599) (lf 3178789)) (node (lf 1351717) (lf 127008023060679) (lf 136904835670185) (lf 3244397)) (node (lf 1417261) (lf 5302181903) (lf 62129655382064) (lf 1597603)))) (node (node (node (node (lf 1106053) (lf 11275075624) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 62128917192781) (lf 1859795)) (node (node (lf 112710479126669) (lf 17046683744) (lf 112710479126669) (lf 112710479126669)) (lf 855785096216887446) (lf 14967070875) (lf 9445881521099734106302)) (node (lf 12349259924) (lf 516145) (lf 55531914428452) (lf 3309875)) (node (lf 6641602578041397330052) (lf 936859236700815496) (lf 68727060930605) (lf 109960827043856))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (lf 3288719401) (lf 6107603027) (lf 140754200477928)) (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 4094124083) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 990895282651873428) (lf 55530236715013) (lf 60480052314150) (lf 3227975)) (node (lf 8486285992611741450374) (lf 1794243) (lf 1957999) (lf 10469769244))) (node (node (node (lf 4764917767) (lf 116561655005256) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 46734747664404) (lf 16980598971)) (node (lf 10182981046450943836164) (lf 4094074925) (lf 53332690001951) (lf 3211543)) (node (lf 6509797393) (lf 56630151028807) (lf 136904835915977) (lf 3293533)) (node (lf 385069) (lf 15906480325) (lf 140203907735727) (lf 14362001438))) (node (node (node (lf 9740061023700435124228) (lf 139652204838996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 33538661834789) (lf 122609976631447) (lf 139104127525053)) (node (lf 1237015) (lf 851282596235411612) (lf 6510338141) (lf 3309861)) (node (lf 29139809902597) (lf 127007486173319) (lf 9150634525732254580904) (lf 3211631)) (node (lf 4094009381) (lf 14027448519) (lf 8892402629997261095088) (lf 786467)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 17114800375)) (node (node (lf 113261375783055) (lf 138553766936676) (lf 113261375783055) (lf 113261375783055)) (lf 1107989974287171734) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 10404224882845128286226) (lf 581699) (lf 1062977070778040516) (lf 3277119)) (node (lf 25841275035655) (lf 1044949476249731208) (lf 110016824881924623630434348) (lf 131951059927056))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (lf 7583703087) (lf 14430150867) (lf 1153058410315186360)) (node (lf 12013707411) (lf 4501284810151336230938) (lf 139103053766813) (lf 3326211)) (node (lf 6375596059) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3162443)) (node (lf 26940786647049) (lf 6241787981) (lf 69826572574799) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 1080961229026328720) (lf 120960574963908) (lf 68727732019293)) (node (lf 117108525670547) (lf 8389107741) (lf 52232909938719) (lf 3326231)) (node (lf 303139) (lf 56629748359175) (lf 132506789388489) (lf 3293535)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 8855513644349823500462) (lf 876574))) (node (node (node (lf 11342520455) (lf 14362173526) (lf 11342520455) (lf 11342520455)) (lf 32988906012708) (lf 1108003719927611542) (lf 1139548160517701820)) (node (lf 1252047977422446598) (lf 8523341883) (lf 1859683) (lf 3227943)) (node (lf 55528894275589) (lf 8486466157489704943750) (lf 909419) (lf 3342703)) (node (lf 11879686309) (lf 14966972615) (lf 1007667) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 132505178595473) (lf 17114783975)) (node (node (lf 936828446616682632) (lf 138553901154406) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 68725987057749) (lf 141304224751857)) (node (lf 1286173) (lf 1630403) (lf 1062977070777794724) (lf 3178821)) (node (lf 10847144907794593103878) (lf 745551) (lf 139104396091597) (lf 10469228572))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 3288670225) (lf 14430134419) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 139103053652125) (lf 3227913)) (node (lf 6375858207) (lf 125908377215173) (lf 9076870067985174806694) (lf 3293515)) (node (lf 26391030824968) (lf 5167947789) (lf 69826438094895) (lf 286750))) (node (node (node (lf 11208417415) (lf 139651399532616) (lf 11208417415) (lf 11208417415)) (lf 3959840787) (lf 120960574849172) (lf 68727664902204)) (node (lf 14295474325) (lf 95509714816837451367415836) (lf 69825364418591) (lf 3211553)) (node (lf 1351843) (lf 98531217785703672605851654) (lf 128108474212521) (lf 3309923)) (node (lf 1433763) (lf 6376005711) (lf 62129722499121) (lf 16912449566))) (node (node (node (lf 11342520453) (lf 139652339056726) (lf 11342520453) (lf 11342520453)) (lf 103915996881045) (lf 8255152219) (lf 69827176546398)) (node (lf 14429642887) (lf 69823216705567) (lf 8634112179769926238370) (lf 3162411)) (node (lf 125905692598437) (lf 44535120453641) (lf 1958123) (lf 3277179)) (node (lf 12684992677) (lf 14966972559) (lf 67076786634802) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 109962437656616) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 62128917192783) (lf 2056419)) (node (node (lf 13490266249) (lf 16107044960) (lf 13490266249) (lf 13490266249)) (lf 846777897163456660) (lf 14967087323) (lf 141304358756543)) (node (lf 12416360585) (lf 139650796044462) (lf 59930162274341) (lf 3326251)) (node (lf 125906229502117) (lf 43985364615176) (lf 62129722662989) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 1080978823360118928) (lf 2023639)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 51132995575837) (lf 3187075)) (node (lf 121506572181645) (lf 55530505183301) (lf 60480052543558) (lf 3342661)) (node (lf 11745419399) (lf 1794253) (lf 139104127393965) (lf 109961632350236))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (lf 132503030849705) (lf 51132995510293) (lf 114248139091603012690067514)) (node (lf 46732801187861) (lf 33539064504349) (lf 69825498701915) (lf 3277077)) (node (lf 6509813777) (lf 8412670172895966150788) (lf 136905372803303) (lf 3195229)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 140203907735783) (lf 1597470))) (node (node (node (lf 40134925950983) (lf 14227955796) (lf 40134925950983) (lf 40134925950983)) (lf 1532083) (lf 51682885648406) (lf 141304224653533)) (node (lf 117108525670533) (lf 139100905971885) (lf 122610177982670) (lf 3195173)) (node (lf 29140078370853) (lf 118210990497927) (lf 9150666052579048063176) (lf 3260781)) (node (lf 3288703013) (lf 7449862223) (lf 132507192107241) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 62128917192777) (lf 1859763)) (node (node (lf 918828891648401540) (lf 126459138850916) (lf 918828891648401540) (lf 918828891648401540)) (lf 1107989974287270054) (lf 14698569883) (lf 9445881521099733975230)) (node (lf 101165137297544) (lf 499761) (lf 59380406452260) (lf 3195197)) (node (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 68726792429645) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 26941189333009) (lf 5704933395) (lf 1153058410315186360)) (node (node (lf 3422740499) (lf 139654620758136) (lf 3422740499) (lf 3422740499)) (lf 8254890043) (lf 105181121517887267174711324) (lf 3260675)) (node (lf 990895282651873420) (lf 55531042086981) (lf 131407277777063) (lf 3260743)) (node (lf 1384489) (lf 1053962173398220994) (lf 69826572574823) (lf 125354795368476))) (node (node (node (lf 4765048839) (lf 117661166649416) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 50583239688212) (lf 17114816731)) (node (lf 10537312403) (lf 4094074909) (lf 69825498701903) (lf 3227927)) (node (lf 794653) (lf 43435608825863) (lf 136904835915945) (lf 3342685)) (node (lf 483373) (lf 13758931085) (lf 140203773452495) (lf 786462))) (node (node (node (lf 9740205138888510980100) (lf 14362083414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 33538661834773) (lf 1108007568553951430) (lf 1153060609606910172)) (node (lf 47830836371475) (lf 1135011022429847708) (lf 6510338129) (lf 3326245)) (node (lf 55528894308389) (lf 127008023044231) (lf 9150666052579047833768) (lf 3244399)) (node (lf 7315234853) (lf 14966989007) (lf 9445818464107209818288) (lf 1335392)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 101553901350691461298487312) (lf 16712130791)) (node (node (lf 113261375774854) (lf 139653278580836) (lf 113261375774854) (lf 113261375774854)) (lf 1107989973884518550) (lf 68725718605909) (lf 141304359002361)) (node (lf 10404369013426501156891) (lf 680003) (lf 1062977070778040484) (lf 3309887)) (node (lf 56628003282983) (lf 647245) (lf 110016824868412175078228012) (lf 136349106503696))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 3288703017) (lf 14698586323) (lf 140754200363192)) (node (lf 14161191059) (lf 12819341499) (lf 139103053717709) (lf 3350935)) (node (lf 4228112407) (lf 97926681115943859833552900) (lf 9076870068535266394278) (lf 3195211)) (node (lf 26391030841380) (lf 7315529805) (lf 69826572574767) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 131954818023496) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 120960574963860) (lf 68727731888189)) (node (lf 117110136283283) (lf 33538661785629) (lf 69825364451359) (lf 3244315)) (node (lf 319523) (lf 56630687948871) (lf 132506789388457) (lf 3318163)) (node (lf 1433773) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 1925150))) (node (node (node (lf 13490004103) (lf 15772336214) (lf 13490004103) (lf 13490004103)) (lf 32988906012692) (lf 1108007568553853078) (lf 1153060608667254972)) (node (lf 1237139) (lf 4228243487) (lf 6913040483) (lf 3260711)) (node (lf 88255274378863047984037892) (lf 1646665) (lf 876643) (lf 3252619)) (node (lf 12685025453) (lf 16040714439) (lf 811091) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 109963242962996) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 132505178579145) (lf 17114783959)) (node (node (lf 7674638247921714299016) (lf 139653412798566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1515689) (lf 53332555767837) (lf 141304291885296)) (node (lf 33537051025429) (lf 1728707) (lf 1892455) (lf 3195205)) (node (lf 11745435815) (lf 876635) (lf 139104396091565) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 7583703081) (lf 14698569875) (lf 8389615675)) (node (lf 1220629) (lf 1548349) (lf 1135028616763703500) (lf 3293449)) (node (lf 34636696870935) (lf 117111478853765) (lf 132506789404901) (lf 3342667)) (node (lf 128105521160359) (lf 7315628109) (lf 110621361578709332567834702) (lf 1335326))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 11289668610479358230546) (lf 1761367) (lf 68727664771132)) (node (lf 12147925125) (lf 103916399665309) (lf 69825364353055) (lf 3244321)) (node (lf 1368227) (lf 98531217821735768159698950) (lf 136905372803273) (lf 3342691)) (node (lf 1532079) (lf 7449747535) (lf 62129789829200) (lf 17046683678))) (node (node (node (lf 13490004101) (lf 15301640288) (lf 13490004101) (lf 13490004101)) (lf 846777897163571364) (lf 6241869851) (lf 69827176546366)) (node (lf 1761431) (lf 69823216607263) (lf 1876069) (lf 3195179)) (node (lf 99517145063557) (lf 44535120437257) (lf 1925347) (lf 3309947)) (node (lf 11611185293) (lf 16040714383) (lf 2056439) (lf 17046986878))))) (node (node (node (node (node (lf 155655) (lf 116559507521576) (lf 155655) (lf 155655)) (lf 3288719399) (lf 53331750395977) (lf 2056403)) (node (node (lf 86321394720901) (lf 16643981408) (lf 86321394720901) (lf 86321394720901)) (lf 12819308711) (lf 14832853147) (lf 140203773386943)) (node (lf 101165137297544) (lf 4228358193) (lf 59380406698052) (lf 3227955)) (node (lf 125905692565637) (lf 128107132035271) (lf 62129722662957) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 12080472116) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 1728595) (lf 2039929)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 16711622825) (lf 68725718556701) (lf 3195139)) (node (lf 846763051944411276) (lf 55531042054213) (lf 60480052543526) (lf 3162439)) (node (lf 15503581351) (lf 1695939) (lf 8855504637150434525356) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 17046683715) (lf 4764803079) (lf 4764803079)) (lf 132503030849681) (lf 50583239802948) (lf 17114833147)) (node (lf 46732801122309) (lf 68723570860085) (lf 53332690001999) (lf 3293461)) (node (lf 794655) (lf 1630279) (lf 132506789404873) (lf 3244381)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 132507192058063) (lf 13422362654))) (node (node (node (lf 40134925950981) (lf 131955623329876) (lf 40134925950981) (lf 40134925950981)) (lf 1466515) (lf 47834259308566) (lf 141304224653501)) (node (lf 117110136348821) (lf 139100905971869) (lf 139652943790286) (lf 3227941)) (node (lf 24741763391493) (lf 127007083520135) (lf 9150666052579048063144) (lf 3309933)) (node (lf 4094042157) (lf 7449731087) (lf 141303419347153) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 62127843385361) (lf 1728691)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107989974287270038) (lf 1810525) (lf 9445881521099197104318)) (node (lf 12349259912) (lf 4161241136) (lf 130307766132933) (lf 3162431)) (node (lf 8412526040113556504708) (lf 1044945627757707400) (lf 68726792429613) (lf 9664462864))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 6107619411) (lf 140754200477880)) (node (node (lf 3025491222364862709779) (lf 139654889193596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228341811) (lf 139103053766869) (lf 3293443)) (node (lf 990895282651824268) (lf 55531042021381) (lf 128108608413863) (lf 3293511)) (node (lf 26940786663461) (lf 1679437) (lf 62129856897103) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 13422559304) (lf 10134560903) (lf 10134560903)) (lf 132503030800529) (lf 121510330785941) (lf 17114816699)) (node (lf 12147925139) (lf 8389107765) (lf 69825498701855) (lf 3277079)) (node (lf 794641) (lf 56630687899719) (lf 128108608430249) (lf 3211615)) (node (lf 483375) (lf 15906611405) (lf 140203773452463) (lf 15301640222))) (node (node (node (lf 9731907719) (lf 125358687682646) (lf 9731907719) (lf 9731907719)) (lf 29140480991253) (lf 999917328870719638) (lf 1153060609606910140)) (node (lf 47830836371463) (lf 1564735) (lf 6510321745) (lf 3162407)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 9150666052578913616040) (lf 3285391)) (node (lf 7315365933) (lf 16040730831) (lf 1007715) (lf 15302156388)))) (node (node (node (node (lf 1597575) (lf 139649252048936) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 132505178595529) (lf 16712130775)) (node (node (lf 5435957257) (lf 15435915366) (lf 5435957257) (lf 5435957257)) (lf 12416622761) (lf 51133398294557) (lf 141304359002353)) (node (lf 120407060603027) (lf 811075) (lf 1044961022799544484) (lf 3326271)) (node (lf 56627600613383) (lf 745549) (lf 139104396091621) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 786499) (lf 13221601413) (lf 13221601413)) (lf 26941055115281) (lf 14295916691) (lf 2056315)) (node (lf 10403111059) (lf 12685107379) (lf 121510330736797) (lf 3178761)) (node (lf 6375596055) (lf 117111747322053) (lf 9076843046387410583718) (lf 3244363)) (node (lf 22542538801160) (lf 6241755205) (lf 69826438291535) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 136352864600136) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 117112082825364) (lf 68726792364093)) (node (lf 10537312389) (lf 68723570810925) (lf 69825364418639) (lf 3293467)) (node (lf 417827) (lf 56630151012359) (lf 136904835899593) (lf 3162467)) (node (lf 1417379) (lf 1695823) (lf 1974385) (lf 16107044894))) (node (node (node (lf 9731907717) (lf 131955757547606) (lf 9731907717) (lf 9731907717)) (lf 29140413874196) (lf 9076798001593970114710) (lf 2089087)) (node (lf 14429642899) (lf 8523341871) (lf 106993846205060452603936802) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 44535120453701) (lf 1007723) (lf 3187075)) (node (lf 11879686285) (lf 13893165199) (lf 811059) (lf 16107462768)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 114912724066449) (lf 2089207)) (node (node (lf 936845489248256140) (lf 16107044971) (lf 936845489248256140) (lf 936845489248256140)) (lf 16711622825) (lf 68725987057741) (lf 141304291852528)) (node (lf 4093878293) (lf 1859779) (lf 61029808365639) (lf 3227973)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 139104127590605) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695639569) (lf 8043744303020015894674) (lf 8523833435)) (node (lf 46731190509587) (lf 4094124085) (lf 1135028616763637916) (lf 3326217)) (node (lf 253981) (lf 125908377247941) (lf 136904835916005) (lf 3178833)) (node (lf 128104447402121) (lf 6241755149) (lf 110620845065368920025317422) (lf 11274616862))) (node (node (node (lf 13356032135) (lf 14227865684) (lf 13356032135) (lf 13356032135)) (lf 1482931) (lf 47834326425623) (lf 563017030879117372)) (node (lf 14295408773) (lf 139100906021045) (lf 105785658228184424664121374) (lf 3293473)) (node (lf 1466531) (lf 118211393167559) (lf 136905372803241) (lf 3178861)) (node (lf 1532067) (lf 6375989319) (lf 62129789829168) (lf 11275624488))) (node (node (node (lf 11342585993) (lf 15435874400) (lf 11342585993) (lf 11342585993)) (lf 846777897163571348) (lf 6376087635) (lf 69827176415294)) (node (lf 14429642899) (lf 11732696719070832476190) (lf 59930162520133) (lf 3244331)) (node (lf 125906229469349) (lf 43985364631620) (lf 2056427) (lf 3342715)) (node (lf 15906218149) (lf 1712209) (lf 2023651) (lf 98967321215016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659019165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 62127843418185) (lf 2056371)) (node (node (lf 95118293082253) (lf 16912449632) (lf 95118293082253) (lf 95118293082253)) (lf 12819161239) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 10067542152) (lf 516157) (lf 59380406698020) (lf 3277107)) (node (lf 125906229436549) (lf 1044949476249747652) (lf 68727060930637) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 131953475846196) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 5839167571) (lf 141303956185273)) (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 4228358203) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 990878240020267148) (lf 46734143692805) (lf 56631426072614) (lf 3211591)) (node (lf 15503515783) (lf 1794255) (lf 9298240007368015970476) (lf 117658213859356))) (node (node (node (lf 2617434119) (lf 17047249022) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 50583239802900) (lf 16980599003)) (node (lf 10182836931262867980292) (lf 68723570860061) (lf 69825498701911) (lf 3326229)) (node (lf 237585) (lf 47834058006599) (lf 132506789404841) (lf 3277149)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 140203907735759) (lf 14227767326))) (node (node (node (lf 40134926016521) (lf 138552693194836) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 51682885550102) (lf 141304224522429)) (node (lf 117110136283269) (lf 139100905906333) (lf 53332690051153) (lf 3260709)) (node (lf 55528357437477) (lf 127008023109831) (lf 8855486620552901755048) (lf 3342701)) (node (lf 7315267629) (lf 4058707078566841466894) (lf 9445818464107210014896) (lf 14362632278)))) (node (node (node (node (lf 1597573) (lf 11275165736) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 62128917192721) (lf 1126035161941164210)) (node (node (lf 96216999387271) (lf 131956697071716) (lf 96216999387271) (lf 96216999387271)) (lf 1107986675349635222) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 12349243528) (lf 565315) (lf 128108474179749) (lf 3211583)) (node (lf 1368103) (lf 1044949476249747592) (lf 110016382146554406048989228) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 5839151123) (lf 136905708339384)) (node (lf 10134659219) (lf 8254906427) (lf 121510733455517) (lf 3318163)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3342663)) (node (lf 22542605918217) (lf 5436448837) (lf 62129856897071) (lf 10469859356))) (node (node (node (lf 11208302727) (lf 125357748158536) (lf 11208302727) (lf 11208302727)) (lf 1080961229026328744) (lf 121510330671253) (lf 2072701)) (node (lf 14295408787) (lf 8389107757) (lf 69825364451415) (lf 3293463)) (node (lf 1297089471254331408) (lf 47833655336967) (lf 136905372803301) (lf 3277151)) (node (lf 876603) (lf 14832738445) (lf 140203773255855) (lf 15435874334))) (node (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 33538661720085) (lf 1108007568553951382) (lf 1153060609606779068)) (node (lf 1252017190627065862) (lf 4228341791) (lf 53332622934096) (lf 3211559)) (node (lf 55528894341157) (lf 8486430125394151096454) (lf 893035) (lf 3309935)) (node (lf 3984766962290204639244) (lf 14027448463) (lf 1007699) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 114912858284177) (lf 2040055)) (node (node (lf 792713258540826760) (lf 131956831289446) (lf 792713258540826760) (lf 792713258540826760)) (lf 1515701) (lf 53332555767885) (lf 141304358969585)) (node (lf 119859250946194) (lf 1614019) (lf 1062975421309026468) (lf 3350935)) (node (lf 10846892702916925472774) (lf 876621) (lf 132507057823917) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 1597536) (lf 11074183301) (lf 11074183301)) (lf 7583703085) (lf 14698602707) (lf 8523849851)) (node (lf 14161207443) (lf 12685107355) (lf 139103053717661) (lf 3211529)) (node (lf 6375596047) (lf 125907840344261) (lf 9076870068535266164902) (lf 3260747)) (node (lf 26391030841352) (lf 7315497029) (lf 69826438291503) (lf 139648446742556))) (node (node (node (lf 13355835527) (lf 138551887888456) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 990909030104334484) (lf 68727664902236)) (node (lf 12147990677) (lf 68723570810909) (lf 52232641437727) (lf 3326235)) (node (lf 811043) (lf 56630687883271) (lf 136904835899561) (lf 3228003)) (node (lf 1532077) (lf 5436465223) (lf 62129856946225) (lf 16643981342))) (node (node (node (lf 110510650499205) (lf 138552827412566) (lf 110510650499205) (lf 110510650499205)) (lf 32988905898004) (lf 6376104027) (lf 69826438225983)) (node (lf 1237127) (lf 8523341855) (lf 15504023779) (lf 3326247)) (node (lf 99517413531813) (lf 40136939708425) (lf 1941739) (lf 3219847)) (node (lf 15906250925) (lf 16040845519) (lf 679987) (lf 16644333688)))) (node (node (node (node (lf 1409359877) (lf 12080382004) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 132505178546321) (lf 16577781975)) (node (node (lf 936845489248256136) (lf 16644923512) (lf 936845489248256136) (lf 936845489248256136)) (lf 2039993) (lf 68725987057693) (lf 141304157634800)) (node (lf 6241361941) (lf 1613893) (lf 56631493189671) (lf 3260741)) (node (lf 11342766215) (lf 1695949) (lf 139104127590573) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 7583703057) (lf 1744981) (lf 8523833403)) (node (lf 46732801122323) (lf 4094124061) (lf 1826911) (lf 3178773)) (node (lf 6509813789) (lf 125908377182341) (lf 128108608659657) (lf 3293521)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 110621361578709332567638062) (lf 12080021534))) (node (node (node (lf 7305658333200028598407) (lf 125358553464916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 52232641372183) (lf 68726725247036)) (node (lf 14295670933) (lf 139100906021021) (lf 140202699612375) (lf 3326241)) (node (lf 1859747) (lf 113812943986823) (lf 132506789159081) (lf 3195245)) (node (lf 1053944579064430754) (lf 7449731143) (lf 62129789599792) (lf 12080930868))) (node (node (node (lf 13490069641) (lf 876640) (lf 13490069641) (lf 13490069641)) (lf 828761849185206420) (lf 8255168603) (lf 69826371108926)) (node (lf 14429642887) (lf 17114325179) (lf 59930162520101) (lf 3260715)) (node (lf 125905424130181) (lf 40136872591368) (lf 1941613) (lf 85771570872336)) (node (lf 15906349229) (lf 53331750412361) (lf 2023635) (lf 11274838056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1182321c5750c85 0x131423048af869a 0x180414848b186a6 0x11a427142898512) (w 0xa4630684870526 0x3840c082e10505 0x11a612e828c8303 0x386070817b0505)) (q (w 0x118a459c6370cf9 0x17bc22248b5884e 0xc9428548b78cae 0x17bc33e48b98b02) (w 0x22f62a6838a9177 0x22fe30d84e108d5 0x14ca460c34d08cd 0x19ea300c6010c16))) (q (q (w 0xadc08b48c38b56 0x118a093c127025a 0x181422942b78bee 0x19aa463c66b118b) (w 0x109c22348c98c8a 0x233631b865a9197 0x11b623685ff08e5 0x2322239c76d0de5)) (q (w 0x20ac41686f38d26 0x165441048cf9052 0x148a468c8271056 0x37c22948d389e6) (w 0x235e2ca88c891ab 0x204440a88131016 0x236e3bb873291b3 0x19ba3b1c76d0ec5)))) (q (q (q (w 0xd8c02f48dd8c8a 0x23862f9850891bf 0x11c2471c5590a21 0x17bc33c48e586c2) (w 0x1142474c46111cf 0x191433648eb866a 0x23be36480ee91db 0x1e92478c55b0c65)) (q (w 0x1162479c79f01be 0x16543394335866a 0x1abe35786ce91eb 0xe7438087530e71) (w 0x17240ef46cf83a2 0x23e630a862c91ef 0x23a247dc6170c59 0x18ba1f0c3e107ca))) (q (q (w 0xd8c00d43e58ac2 0x23f60bb828291d3 0x1c0e0e886b30e05 0xa3247fc43108a5) (w 0x67c14449018c3a 0x24160cf805e9207 0x19ba483c5f50a11 0x1dcc365490985ca)) (q (w 0x35c06c881c8d97 0x12dc229481d91e6 0xa5c14d87fc91e7 0xe341df838e9217) (w 0x1b4635986d0877f 0x7c40ef490d81de 0x1fdc41f801a921f 0x244614d880e907f))))) (q (q (q (q (w 0x244e25c85990ce5 0x14da48ac2650035 0xb9413e49178c42 0x246e17f81de9233) (w 0x70a474c31911d1 0x19ca48ec15902b6 0x18f433e491f8afe 0x17fc306828e9243)) (q (w 0x24742af87f49247 0x249e246866e924b 0x1122494c61d051d 0x1c040e8492b8bee) (w 0x24b6308862c8e03 0x18841b28915051d 0x9240e349158342 0x24c645d8462925f))) (q (q (w 0x1f0e3dd87c30035 0xa3a499c0f901ea 0x24d60ad815d0c46 0x6a48cc25d1231) (w 0x24de42380f701e6 0x1f2219ac4b50669 0x1fc0834939827a 0x24f6030810e9277)) (q (w 0x233249fc1450f91 0x5ac1384941859a 0x251605d810a9287 0x14524a3c0d5021d) (w 0x17dc13949498672 0xe7446d87689297 0x5840d948db8b7a 0x253e3228686929b)))) (q (q (q (w 0x1bf44a8c7730d4d 0x7f42d34953800e 0x77a4aac5110a2a 0x1cd216ec2dd05c6) (w 0x25461ce800712a2 0x141a4abc7730e69 0x97413f49598bda 0x2576263846092b7)) (q (w 0x9f24afc59d0a21 0xb9c0ef49618576 0x874049496385be 0x259e0b5850892cb) (w 0x1412358c6b30d61 0x6ca359c4450be6 0x98c0ef496982d6 0x25b60b588b892d7))) (q (q (w 0x183a4b7c6370cad 0x30c22349718c8e 0x19340ef49738936 0x25de205838092eb) (w 0xb344bcc5890cb1 0x25f6192844492f7 0x1a9e35486a7000d 0x1aa640d83251041)) (q (w 0x195a4bfc7030ee1 0x97413d4981876e 0x6760ce81de9307 0x7424c2c2ed0cf5) (w 0x60c4c1495392a6 0x262614c895a930f 0x141237ec6fd03a1 0x1cd41ce498b8bda)))))) (q (q (q (q (q (w 0xb8416d81de8e6b 0x26362f7865a85b7 0xc941be498f888a 0x224434988929323) (w 0x265611d89689327 0x9f24cbc03704f9 0x214096499983f2 0x267614c89829337)) (q (w 0x144a4cfc29908d1 0xc7c22449a18b3e 0x26962f8867c9347 0x1a4d3c4970889) (w 0x183a350c6a30d42 0x3a423346a3816e 0x26ae26487be9353 0x1f222bec57d12e9))) (q (q (w 0xbdc3df497585ee 0x26be3228688935b 0x83c2de82f112fd 0x1f6a4bfc6790cfa) (w 0xcfc28a49b1828a 0x26d616686589367 0x9cc4dbc5f10cb5 0x26ee26487d89373)) (q (w 0x116204ec24b0139 0x131c40a49bd867e 0x99430749bf900e 0x22421049c1886a) (w 0x18ba4e1c097013e 0x14b430989c5853e 0x271e05d81088a5b 0x2624e4c1450fb1)))) (q (q (q (w 0x5143de49cb80ea 0x273e0a287c4939b 0x9ca4e8c1450fa9 0xbdc33e49d38186) (w 0x275e24c894093ab 0x11ba4ecc2a50c5d 0x18408249db8862 0x277e10e809693bb)) (q (w 0x43a4e5c0851395 0x2ec22349e18106 0x27960a287c693c7 0x1efa4f3c2a30c5d) (w 0x7e417549e9828a 0x18c614f863093d7 0x11624f6c6130c51 0x10c422a49ef863e))) (q (q (w 0x27ce09e87ca93e3 0x13644ea49f58f52 0x27de2fa850693ab 0x129446549f984ea) (w 0x27f62f9852293f7 0x16ac33c49ff88ca 0x280e25284469403 0x28160e981d70605)) (q (w 0x2672503c5cd03bd 0x11c24cbc25d132e 0x188c504c0fd0872 0x283627985249417) (w 0xa3a38dc7770e35 0xa0a507c05b00ba 0xfcc2e94a1182c2 0x16d42db86ce8ba7))))) (q (q (q (q (w 0x28562f985269427 0x18ba50bc4f70a65 0x86c0d445498a92 0x286e027810c9433) (w 0xa3c1468a0f1431 0x9fa50cc0fb08e2 0x287606d810f005a 0x19e250fc5ed0a45)) (q (w 0x3ec49a4a218c6e 0x3dc0d449359432 0xa2c146815b0426 0x288e03d89469433) (w 0x14e2512c5810cb1 0x28a62d48a27868a 0x21dc45684d90fb1 0x43401581089457))) (q (q (w 0x184c29e862e8057 0x9f415989ea945b 0x35c14149eb84fe 0x28c60d2828a945f) (w 0x1192519c5950cd9 0x8544874a35869a 0x28de0288534921f 0x14e251cc0df08a9)) (q (w 0x182c13d4a3b89ee 0x28fe305827e947b 0x14ca358c6b1000d 0x19c1c14a418c32) (w 0x29160d3828e9487 0x14a2523c4271469 0xacc1814a49869a 0x246e180891a9497)))) (q (q (q (w 0xa2a526c18704fd 0xc043448a4f843e 0xa3a528c61d0c8a 0x294e12e84690436) (w 0x29562fd864903be 0x28c252bc5ab0bbd 0x294c5254a318c42 0x266413f4a4b88d2)) (q (w 0x63c17682889333 0x177252dc67f14b3 0xaec5084a5d8b56 0x8ec11c87909423) (w 0x297e176828a8f23 0x11a2530c40d0bc1 0x13cc2934a639236 0x2752533c34d14cb))) (q (q (w 0x292c13e4a698c6e 0x18745314a4b84ba 0x97452882dc94c7 0x2ce059860e94a3) (w 0x280a535c0590515 0x18dc33d4a038186 0x1a2c2e4857c94db 0x255c38e4a6f8d1e)) (q (w 0x161c4abc331073a 0x180c28b4a718b02 0x17ec3474a738cd6 0xc94448468d8d1a) (w 0x7ec0c5468f90ae 0x1544b24a758066 0x25960ac8a7480ab 0x17421b8c31906e1))))))) (q (q (q (q (q (q (w 0xc641b745d18af2 0x13e618e84f886df 0x10f21b6c31906d9 0xc5c1a1443d8636) (w 0xd0618b83408687 0x16920d4c15b0351 0x15dc2d345a58aee 0x62e0ac818a8aef)) (q (w 0x6320c4c1590311 0x185c4cf418d82b2 0x243e0ac890e8b4f 0x164a2e9c5790ba5) (w 0x15bc2c845938ade 0x163e2b7858e8b23 0x6620cbc153032d 0x55412d415382a6))) (q (q (w 0x666187833282ab 0xd6a12dc30f0661 0xc441ac43318622 0xd662b885be8667) (w 0x1702197c30f065d 0x15c42dd435b8ae2 0x16f62b885bc8b77 0x5ca27ac57309e9)) (q (w 0x5440ba417382a2 0x5d63fd893682a3 0x15222dfc299132d 0x17fc14845498c26) (w 0x170618c89148523 0x29c21f0c4d507c1 0x15c450949158ade 0x1ab63568006926f)))) (q (q (q (w 0x1a352c6a5000d 0x1be40e840078d56 0x1be637d81d08d57 0x5520e8c6ff03a1) (w 0x1c1c0aa46fb8e0a 0x55638481548dff 0xe72382c7310739 0x1cdc1ce47078e66)) (q (w 0x1cc639c839c8e13 0x13d21cec73b0739 0x1d6c27a47338eae 0x1ce63ac84f48e6f) (w 0x190a27ac75509e9 0x1df4321473b8ef2 0x190e3bd86428eab 0x1bb2386c7750e19))) (q (q (w 0x1dd439246ed8eea 0x1aae3ba86aa8e4b 0x13d2382c7750e09 0x1ddc37144f58eea) (w 0x1c2e3bb870a8dc7 0x1d7a3a1c7770e85 0x1ddc35247578eee 0x1be63bb86f88d4b)) (q (w 0x1ae2383c7770e0d 0x1dcc36046b98ee6 0x1b963b986e48d83 0x1c72378c7730de1) (w 0x1dcc394471d8ee6 0x1bee3b986fa8e53 0x1b9a399c7730e65 0x1db438f46e78eda))))) (q (q (q (q (w 0x1cae3b6872a8e3f 0x742003c76d000d 0x1db438441d18eda 0x1aee3a986ba8e13) (w 0x1b52362c7530d89 0x1d4c36e46d58ea6 0x1c863a987208dbb 0x1cfa396c7530e59)) (q (w 0x1d4c3a4473f8ea6 0x1d463a987508e93 0x1cc2356c7530d59 0x1c5c38a47318ea6) (w 0x1bae38b86ea8e2b 0x1bda36bc7170dad 0x1c5c35e46f78e2e 0x1b1e38b86c68d7b))) (q (q (w 0x6a36fc7170dbd 0xc6c00d43a5874a 0xc5e18b801a8637 0x6a18cc3190035) (w 0xe8400d431d863a 0xea61d4801a8743 0x6a38bc8010035 0x20bc00d47539072)) (q (w 0x1d6e418801a8eb3 0x6a3afc8430035 0x20cc00d476d908e 0x1dd641d801a8ee7) (w 0x6a3bbc8370035 0x1e1c00d47799032 0x6e3d0801a8ef7 0xeaa00cc0190755)))) (q (q (q (w 0x3c1d5477d8fc2 0x5600a83aa801f 0x13e21d5c7f30ef9 0x57c18e44f982be) (w 0x1cde0ab8736863b 0x13d239cc1570e71 0x55c39944f582ae 0x1c5e3ee871682af)) (q (w 0x1d62399c7ed0ea5 0x1f943ad47538fc6 0x1d6e3fc875e8eb3 0x1dca3afc7fb0ed9) (w 0x1fbc3ba476d8fce 0x1dd63f587768ee7 0x1dea3bbc7df0ef1 0x1e6c00d47798f06))) (q (q (w 0x1dee18789148037 0x27e23bec6231269 0x5ac285478382d6 0x5ac48382708f0f) (w 0xb2c16687b48f43 0x95c12a89528fbb 0x9dc13981690fc3 0x2664016818a8fcb)) (q (w 0x6441f47f384fe 0x200644f800f002a 0x206607b80f3062d 0x20be07b80f3107d) (w 0x684418c6210a69 0x20de4f5828a9067 0x20e62d58a5b1419 0x169441dc1ff0cdd)))))) (q (q (q (q (q (w 0x942421c3c90c0a 0xbac13e4251842a 0x1936303864d1332 0x2402423c91b1201) (w 0x1604530489f81ee 0xd344114907847e 0xd3c35349159036 0x24d62318467085e)) (q (w 0x265e26b84d10e61 0x267e449832510b1 0x3dc40c83190719 0x5ec13f49f981e6) (w 0xc6a52dc25d1427 0x243a538c923033e 0x7140e1828b05fe 0x18742e185470c02))) (q (q (w 0x3cc38b4a758342 0x3cc3bb4a7781ee 0x6842994a7981ee 0xc7c22b4a7b8b86) (w 0x28942f8894294fb 0xa0c4b2812c94ff 0x141c2f686569503 0x10ac21489509507)) (q (w 0x2a16205838292a3 0x9ca543c1fd0b49 0x6544a94a899256 0x191434549538326) (w 0x2a360c781b29517 0xe72490c4c31241 0x1772547c4030812 0x164a548c56f0ae2)))) (q (q (q (w 0x111a549c7310eca 0x123c2224a9589d2 0x14040a981b2952f 0x2a6e30d8a8a9533) (w 0x177a54ec48d123d 0x13f42fc4a9f8b52 0x2a8e01d83409543 0xe22552c4bf0cf9)) (q (w 0x3942294aa786be 0xf343374aa9896e 0x23ae25988ea9557 0x1de04280770141) (w 0x19f2556c48d088d 0x16042824aaf85f2 0x15d432c88a09563 0x2ec2294ab38ade))) (q (q (w 0xf2c01a8340956b 0x2ade072812d08ae 0x196a55cc5750cad 0xb1e1638abb8c76) (w 0x19ea55ec61b0d21 0x111255fc2070412 0x19fa560c313061e 0x1642103c2070412)) (q (w 0x2b0e2b787050eba 0x942854ac583ce 0x1cf6382873c958f 0x79c2c844118822) (w 0xcbc35887229593 0x253a197c30f004a 0x170c4a74acb8d2a 0x2b3e2b98506959b))))) (q (q (q (q (w 0x17e255cc56f1571 0xcac3594ad189e6 0xb0455d4ad38b16 0xebc4c5865695ab) (w 0x124293458b8b16 0x8241028a0c95af 0x2b6e279850695b3 0x111c225832b12a1)) (q (w 0xf8c29149519582 0x2b5e0238ad695bb 0x142a563c16d158d 0x1d9a56fc3b50776) (w 0x2b862b78ac90e06 0x2b8e2ba85710cf1 0x2b96178863f0cf9 0x14c2573c3bb0a09))) (q (q (w 0x2ba62e1854506c2 0x115a575c6950fa9 0x107c1c54aed8862 0x2bc62bf866a95df) (w 0x17e2567c56f159d 0x1962579c65109fe 0xec18b4af59316 0x1a442e1869e95ef)) (q (w 0xbb433e4af98d16 0x2bde0ac8af695f7 0x2bf61a284bf08d9 0x14123b5c76b0b79) (w 0x19ea57fc56f0ae6 0x12dc3cc4b018c7e 0xb8c2cd88ec9607 0x26162d48984960b)))) (q (q (q (w 0xa4a583c69511b9 0x1d942c74b09831e 0xa1c23a4b0b8e62 0x170c2994b0d8d22) (w 0x8a41198700961f 0x2c4e34a8b049623 0x6400780150ed9 0x1c4417e487390e6)) (q (w 0x2c1448d868a8e23 0x1b3a582c6450d2a 0x46c2404b1595ca 0x2c5e21484448237) (w 0x19e258cc4250889 0xd142364b1b8b52 0x105420d8800963b 0x11541e383409003))) (q (q (w 0x16fc0c5434188a6 0x6da58fc2991306 0x130c39a4b218322 0x10a454b4b238996) (w 0x2c9634988ec952f 0x1a42593c5810bc1 0x56413d4b2987e6 0x16043594b2b82ba)) (q (w 0xd0c1c646b38932 0x15ec27c4343877e 0x15ee11185d089f3 0x4b2596c4390635) (w 0x12cc4644b2f8112 0x294458f4b318b32 0xb6c13e4b1f8532 0x1a6c3164b3381ca)))))))) (q (q (q (q (q (q (q (w 0x19b40fe899c966b 0x1a4c3228a51163e 0x1834140466d8532 0x1a5c3144b1f92ca) (w 0xd2456e4b378c22 0x96c390876495bb 0x4f43eb4b398b1e 0xf6c1eb85229677)) (q (w 0x2cfe3b48358967b 0x29ea574c61b15d1 0x14b42994a7b8a8e 0x1d742c74b418a62) (w 0xce40c54b438d56 0x1c36680ee968b 0x2d2606b827c968f 0x2325a5c5ab1441))) (q (q (w 0x7d401883cf0246 0x1772018c099013e 0x1cc38b408d8b02 0x29dc084810d0196) (w 0x36c08741239446 0x18744d741f580f6 0x2d3621e860e8e2f 0x29125a7c5950cd5)) (q (w 0x160457a4a458c42 0x2d4e028836e96a3 0x42a51bc04f146d 0x2d425aac28f009e) (w 0x160432f4b57859a 0x3ec2374b59859a 0x2d7603a810e96b7 0x11c25afc6990c59)))) (q (q (q (w 0xc6a5b0c0fb1246 0x15543174b6380e6 0x2d9e1f8836e96cb 0x185421c847108de) (w 0x16b41a4852296d3 0x2db62d5867e96d7 0x143e01d850f0315 0x2dbe084804d021d)) (q (w 0x14525a2c33b1689 0x1c6412d4a3f947e 0x26640c54b718d42 0x1b3a5b9c27f0317) (w 0x19f41ef85b30c7e 0x13ba5bac4610cfe 0x28544574b778992 0x2dee27b851296f3))) (q (q (w 0x18ae34b854f0c55 0x4125bec427115d 0x14425bfc0d500ea 0x293a5c0c53d09ee) (w 0x10c42384a4f8446 0x185c53585a69707 0xfdc2e84a6b84ba 0x2e1e02c81a8970b)) (q (w 0x184c29e84f71681 0x2e2e2d886789713 0xd1c1f0c3e107cd 0x10c422843e78b62) (w 0x2e3e3088a8a971b 0x1a343458a4f0af9 0xc942844b919236 0x2e5619c84509727))))) (q (q (q (q (w 0x111a4c3c2e1130d 0x1f0223ec47708fa 0xb3453f47c1828a 0x114401c845294ff) (w 0x2e6603c8946972f 0x11623e0c7c11069 0x1a1a071c0e30676 0x11c25cdc6190b86)) (q (w 0xc3c4b34b9d8c3e 0x18dc2fc4b9f862a 0x2e8e0fe81889743 0x14e25d2c0830215) (w 0x187c4724ba78b96 0x2ea619c845491cb 0x5ca5d5c4b70ce1 0xa941f24bad8dca))) (q (q (w 0x4b4014810687cb 0xfc42384baf81aa 0xa8c13e4bb188de 0x2a96552846e8547) (w 0x11525c7c693171d 0x18a21e3c453078e 0x27b25d9c6130a86 0xf242d249ed8a7a)) (q (w 0x2ede038810c976b 0x2ee6189831112b9 0x15ee343857b0d15 0x199c13e4bbb8c22) (w 0x37c51c84590c1a 0x2efe06c88f2977b 0x10541c84bc18862 0x122c24284529787)))) (q (q (q (w 0x2f161b2838c8917 0x11625e3c3370711 0x2f2e06f8bc98672 0x2ea25e6c2150bd5) (w 0xb3c4bc4bcf886a 0x2f462a5862e92f3 0x197a5e9c23b0bbd 0xb341384bd5859a)) (q (w 0x2f6621c88e497af 0x23fa3f9c0830fe5 0xb945194bdb81b2 0x58428c4bdd8c8a) (w 0x1cc1f5838897bf 0x11125f0c0f908da 0x10dc2374be38932 0x2f9e304851097cb))) (q (q (w 0x14425f4c265051d 0x2e8e30485151746 0x4325e7c0cf179d 0x2fb607b8beb80e6) (w 0x2d525f7c6170c5d 0x271c2244b5581ee 0x2fce074810897e3 0x15fc2f04bf58176)) (q (w 0x19aa5fcc67117ef 0x2fee32285950d2a 0x2bc25fec6930c59 0x18ba5ffc505091a) (w 0x6841474c018a86 0x301606f827e9807 0xbe01780390215 0x188c027805116c1)))))) (q (q (q (q (q (w 0x30261d184e4980f 0x276a605c6171389 0x15544e249db8c46 0x12343384c0d8c2e) (w 0x5f4066827e981f 0x304e041810c9823 0xc323f9c7f30215 0x1bc40a94c15855e)) (q (w 0x30660fd8188982f 0x45621d81150171 0x10ee209873f0de9 0x256a39fc29504f9) (w 0x2cb260dc29502fa 0x187c236846f06d6 0x188c2a789c4965b 0x5f412f827a938b))) (q (q (w 0x3076310828a84bf 0x14c260fc42708c9 0x11dc1ce4c218c32 0x186429b4c238776) (w 0xec0c445378b86 0x309e28881f9184b 0x8340cb4c298a26 0x20ca0cbc5230a4e)) (q (w 0x5143c04c2b89ee 0x3143584c2d829a 0x12644c74c2f817e 0x30c648d8716931f) (w 0x19ac0ff82b303bd 0xa40df4c338cde 0x1f8413940298066 0x30d616a865a8fc3)))) (q (q (q (w 0x2d1a61bc0db1331 0x9cc13b8257004e 0x15046154b478886 0x2bcc0f58b429857) (w 0x2d0e32d86590776 0xb5413881eb0cbd 0x30ee1eb83329873 0x1fa261ec7310c85)) (q (w 0x119a3dcc7b9028a 0xae405947e9868a 0xae607d84708167 0x296a073c0e71425) (w 0x24c2509c29501b6 0x118a498c4d905ee 0x69450b4c3f897e 0x31064738462942f))) (q (q (w 0x9fa574c4f715d1 0x18644d74c438c1a 0xaec3384c458b86 0xedc1be4c478afe) (w 0x18dc26386789893 0x313624c88ca9897 0x13ba627c58f0cb1 0x1c40824c5186ea)) (q (w 0x184c6004c5381ee 0x31561a28c2a9803 0x247a4ecc61713b1 0x8042d24c578576) (w 0x185c3184c5987a2 0x185c14f862c8c63 0x27be05d89ee98b7 0x285a62ec63d0bf1))))) (q (q (q (q (w 0xaec54e4a178c42 0x2f6607a8bd8953b 0x1ce262fc59b0ce5 0xc540ab4739862a) (w 0x1cde18a873682af 0x29aa18ac31509e9 0x1a5462242998532 0x29ae3088bfc89eb)) (q (w 0x2d0252dc29514b5 0x186453d4b418c26 0x2f7634a8bdc94f7 0x30425fec56f1845) (w 0xa6c6294c118542 0x1936322864c9847 0x2d82569c4a115a5 0x445b44b618c46))) (q (q (w 0x2a4e2b78a928023 0x2c32582c61d1609 0x13541f34b0d8c36 0x2da630e8b9087cf) (w 0x18aa57cc61915f1 0x984608462b8c22 0x162e1d8858a84c3 0xf9a5c8c4c7115d)) (q (w 0xe41a143e78802 0x125c1ce4039871a 0x13cc4b34343891e 0x39446289089823) (w 0x2a743c348c5896e 0x4b2622c7a112fa 0x2b640d94c5398b2 0x5c60b8827498b3)))) (q (q (q (w 0x2dc2630c42712f9 0x2ab43354b718f72 0x11246178342955b 0x148a631c7b912fa) (w 0x319e2798c65869a 0x11841be842514f9 0x191430e860e98d3 0x166c171867298d7)) (q (w 0x2d261508b4898db 0x31be038819f0385 0x1c1c638c74d09b9 0xc8c2c1850498e7) (w 0x10dc23a4c758be6 0x124c2224c778c36 0x1ac45b88c79873a 0x26042224c7b8f72))) (q (q (w 0x8341ad49818942 0x1a8435f80c698fb 0xa840844c7f8f72 0x320e0f181509903) (w 0x30125aec0db16b9 0x21e20c5c0df0316 0x1f6a266c4cd0992 0x133626687c9098e)) (q (w 0x1dd2642c4f310f9 0x25645124c8781e6 0x1e040a487989913 0x4fc0a1877e9917) (w 0x15e450341439916 0x281e30c85390af3 0x177a645c693129d 0x2e2a646c205041a))))))) (q (q (q (q (q (q (w 0x79c5494b8b8bde 0x1cfa647c5db0bbe 0xb3c32d473f84ba 0x16402e846c9923) (w 0x18f426786789927 0x325e3978332992b 0x1ee426784d50d9d 0x326e30484569933)) (q (w 0x327630a86990c51 0x24da4bfc7b912fd 0x1ee43f249378f72 0x254e3dc89528fcb) (w 0x1a350c7b90d41 0x1ee435240078f72 0x1ac63dc86b08d4b 0x1ab2353c7b90d4d))) (q (q (w 0x1ee438046ad8f72 0x1c0e3dc87028e03 0x1aaa37ec7b90df9 0x1ee437c46ab8f72) (w 0x7463dc81d08df3 0x254249ac7b91269 0x1ee458a49518f72 0x1b3e3dc86ce962b)) (q (w 0xcba588c7b91621 0x1ee4570432f8f72 0x2dd63dc8b7495c3 0x1f825a3c7b9168d) (w 0x1ee45a147e18f72 0x1ee63dc8c2e9687 0x2d7a617c48309c5 0x67c0e24b5f8c2a)))) (q (q (q (w 0x1a644324c9f80e2 0x35441f4ca190ce 0x3a4231483f8196 0x329638487469947) (w 0x149a653c6ad0e01 0x152c4ec452786a2 0x32a6300828e93b3 0x14ca655c29f0a91)) (q (w 0x32b627b81a10a82 0x7ec2f483fb0135 0xedc2c8409b8b36 0x5ac2798c110a0e) (w 0x32c635086b4995f 0x19fa659c07d0219 0x102c2ef4cb589aa 0x32e62ab8c0a996f))) (q (q (w 0x17e44a884791879 0x1cec263867e92a3 0x543ba473b8bf2 0x30f64408019001e) (w 0xf5c65dc6b10739 0xffc1a3837c997b 0x33060b58274997f 0x330e0e2802d0381)) (q (w 0x4b2662c6070cd5 0x6720ffc20103fe 0xa5c529419d82b6 0x276e07d89da998f) (w 0x129e3828741094d 0x1354664c34708c1 0xd3c3dc87369997 0x1a944774ccd869a))))) (q (q (q (q (w 0x74c0ed82e891df 0x260e14a898283b7 0x1cd2667c0a518fd 0x16f2668c4c50982) (w 0x66c4b54cd38412 0x26e24b5c289108e 0x293266ac4a50186 0x1a4266bc0db052e)) (q (w 0xb2c4e94cd99236 0x336e1908cba93a7 0x1162601c6211805 0x39a66ec33b01ba) (w 0x63c51340e7852a 0x337e3108cac944f 0x14ca670c05106d9 0x5ac0dc4ce38a76))) (q (q (w 0x1cd4394833299cb 0x33a607d828e99cf 0x33ae08680af021d 0x1b3a58ecb1d0a51) (w 0x2e1c1464ced8b12 0x3740874b878516 0x325e3588c9699df 0x26a614983451351)) (q (w 0x1442678c6210a72 0x17e2612c513184a 0x16450d4cf3885e 0x3d4067810a80b3) (w 0x33d607d810c9437 0xc623e9c1450fa5 0x33de08380d50196 0x62e12e82970315)))) (q (q (q (w 0x11ba67cc0d7020d 0x974145446f9246 0x7a40f6850699f7 0xaf4164870299fb) (w 0xe3e03f838e99ff 0x340612a825712a5 0x1b3a681c6b10e5d 0x3042682c2c1059e)) (q (w 0x5a40dc4d07864a 0x2de61a68b789a13 0x23e2658ccb100d5 0x2d4c08348f9853e) (w 0x254c0d94b5388e2 0x343638187709a17 0x43a1b7c05d06dd 0x16bc3674d0f8176))) (q (q (w 0x16040b58ada9a23 0x345631b86589a27 0x13ba68bc16104ed 0x346e2058d19898e) (w 0x1b3a68ec4270889 0x111a68fc5850b06 0x8ec1864d21884a 0x349619284489a47)) (q (w 0x622693c1610a2d 0x12442774d29806e 0x34b612a82709a57 0xd3421684cf08c1) (w 0x34c6355875c9a5f 0x2c42699c5210369 0x8cc0dc4d358d5a 0x1cf42094d3782ce)))))) (q (q (q (q (q (w 0x5b419685088827 0x6541ab8a648e7b 0x34ee1788b009a73 0x118269ec6fb0bf1) (w 0x17825c5c3d71716 0x11dc32b4d3f8476 0xb1432c4d418c72 0xecc2c94d438c76)) (q (w 0x11a614a84689a8b 0x2ac627983251561 0xdf26a3c2370619 0xec42f04d498646) (w 0x353634f86869a97 0x353e17a82f10e01 0x2602461ca1f1185 0xf7c1ce4981884e))) (q (q (w 0x1f4e3e98880943f 0x1492440c0d71901 0x16ac5008d518bda 0x1fa63f48a069aa7) (w 0x281e105820f0a49 0x9c40d982531611 0x355606e810a9613 0x13ba6abc1950a4d)) (q (w 0xc944704d598816 0x274c2fb897291c3 0x357606286a69ab7 0x6da6afc3df0bbd) (w 0x358619980450096 0x358e1f183d90bbd 0x11846b2c049199d 0x359e3e08427116a)))) (q (q (q (w 0x31c6b080a5183d 0xe7439a86c70e52 0x5b40dc4d698f82 0x16cc54c4d6b803e) (w 0x2ac31e8c950bf2 0x1cbc35287070dee 0x1241878d610e4e 0x2a645c58d5e9533)) (q (w 0x119254cc4611522 0x4741864b8b99ce 0x35b61ee84649abf 0x2c5a6b7c35708c9) (w 0x1c8c1ce825b08ee 0x6dc0208c1e962f 0x32d260fc19506ae 0x96c4ab87211a9e))) (q (q (w 0xaa41864d71861e 0x11126b9c155055a 0x17e2573c32b15ce 0x35d62ba81cf0dfe) (w 0x283453283df06b1 0x1dc45648adb035a 0x31e256ccad90ece 0x288263cc72304b6)) (q (w 0x35de26a846107be 0x35e638487470951 0x12a2566c6211599 0x334c5804d7b8732) (w 0x196a580cd4f09aa 0x1112669c4930c72 0x1ac41a1839d0656 0x35fe15681549afb))))) (q (q (q (q (w 0x6d40dc820502a5 0x2a562138a949b03 0x12a26c1c04b0369 0x72c0aa4d858e82) (w 0x18d433c4d8782a2 0x313e31d8c4e9b13 0x124c38286cf0eba 0x363631d86589b17)) (q (w 0x5440db81c902a5 0x36026c7cd811906 0x362c6c24d918dee 0x176c44e4d938e0a) (w 0x313e1608c4e9b2b 0x365e31f85210cf5 0x2d3c17286450f6d 0x190c2fc4d9991ea))) (q (q (w 0x1bbc3748d8e9b37 0x1e6a6cec6a50d5a 0x2f763e98b0517ba 0x367e0da8c83036d) (w 0x3686010837716e1 0xa3c310861d1135 0x15bc2ba89b49b47 0x369e16582769b4b)) (q (w 0x148433f4da982d6 0xe6e1cd84a89b57 0x288457183df0d9d 0xd4c3674dad8622) (w 0x36c635681549b5f 0x135431b89810739 0x11e450f4db3899e 0x287e6a7867d0cfe)))) (q (q (q (w 0x83c6d64db58d5a 0x33c26d6ca211166 0x2a642de4db7834e 0xccc396876f1622) (w 0x23bc05585f909e6 0x19f464a89d505ea 0x118402487c115ca 0x22d421384790732)) (q (w 0x2a66192832d076a 0x1ac1868d371a9d 0x1af458881470242 0x2b943e0839d0e62) (w 0x36163e087051b0a 0x97414686210f9d 0x59c0d94db9852e 0x1bd450f8b1102a6))) (q (q (w 0xbdc6dc4a1f95ca 0xf7c1a98cb505da 0x1241da80e91b0a 0xcb445a842708c2) (w 0x2b441994dbb864a 0x1ac439480ab15a3 0x18dc1ef839d0e6a 0x32d26dec0491442)) (q (w 0x36ec6c283df135a 0xed43e08a991b7a 0x22d42308049088e 0x109c2248325065a) (w 0x35cc11d8ad8935b 0x17e405586ad0d62 0xb641864a9989e6 0x54c0e681c90416))))))))) (q (q (q (q (q (q (q (q (w 0x360403582390366 0x1c2c37b86bd0a02 0x2ac393872f0bf2 0x1f0454c8c970666) (w 0xed423082d98092 0xe6423c84950926 0xc9419688b5084e 0x2b6c0d68a0c8e17)) (q (w 0x2a6611d8ac506b2 0x73415f82af061a 0x12a427985f912a2 0x1d043b480ab0666) (w 0x1c1438386b10e52 0xed43e0839d0e6a 0xc941968049088e 0x298a157c4270892))) (q (q (w 0xa5c12e8da302b6 0x4f425442bf8fa6 0x69c0668774958b 0xafc6d18c371332) (w 0x21f4444829704ba 0x3a41578353186f 0x26b43858461116a 0x207c21384470892)) (q (w 0x64c1078a0c855f 0x194c588830d05fa 0x2ac07585f90c76 0xe7439887150d62) (w 0x35ce02484f306a6 0x30da6c2c2e11501 0x1c2c157881f1ae6 0xed407487c1135a)))) (q (q (q (w 0xcb445a8461088e 0x35d2157c4270892 0x15cc2fc80ab000e 0x1f0419682af0aea) (w 0x109c23080490892 0x14742fc42af916a 0xe6423c8c950666 0x363c0a3806a8e17)) (q (w 0x1c2c4ab84a906a6 0x1c9437586bd0e8a 0x1c64391871d0dda 0x1f045b8825b0156) (w 0x1d162308049076a 0x1cd437086f11b1d 0x1bdc6c749ad8e0a 0xddc1a689ac986f))) (q (q (w 0xd346c74d73868e 0x1bdc375895706ee 0x34cc6734d75873a 0x35d41938021004e) (w 0x34ce2498a2107be 0x246606b82971231 0xc5439b86e1186d 0xddc1a685f9186f)) (q (w 0x275447787450156 0x35d623080490f82 0x35d423c8d730e89 0x118402483b50f82) (w 0x36ba3a2c427116a 0x1bf437d81530e16 0x2c4439686f90dde 0x6d41028ae50466))))) (q (q (q (q (w 0xc9c01080270372 0xed43e087450006 0x22d421384610092 0x1241da87c11a66) (w 0x1c2e45a842708c2 0x1f045b880eb0f95 0x26b23a2c049076a 0x2ac61b85f908f2)) (q (w 0xddc1a689ad9b3a 0x109c3a28d33868e 0x1d1602483b50f82 0x22246b9c2971251) (w 0x35d623c85f904a6 0x36be254813d01dd 0x1c1439a87410d96 0x364439b4dbb8f82))) (q (q (w 0x36ba6c8c1b50a3e 0x1bbc37a87430d5e 0x35d46dd83531b02 0x12407484271b22) (w 0x1ce23a1c1b5031e 0x11e419985f90e5a 0x1d0c40f472d8732 0x1d140018021004e)) (q (w 0x109c23083b5116a 0x5440d947438e16 0xc3417e81c90416 0x17e431d86531622) (w 0x1c8438683150dd6 0x2ac07587190e46 0x255c5b8825b06a6 0x364a386c049076a)))) (q (q (q (w 0x1d1624986cf0582 0x1be26bac2c11b19 0x1bbc627c757189e 0x8ec3a283531b02) (w 0x6e40da82050466 0x36461da8021004e 0x109c6c88d330e19 0x1c362498049076a)) (q (w 0x34ce19383471975 0x1c2c3a189fb0e19 0x118422384490f82 0xabe15788b5084e) (w 0x9f2385c23b1521 0x1d0e15d870d852e 0x21fc1574d9381ae 0x36be3588db4855f))) (q (q (w 0x1b3c1ef83091969 0x1b3a6dacae50452 0x1bf26ddc3530326 0x32d417a8dbd982e) (w 0x6dc6dd8ce707be 0x1245728d371b6a 0x123c45a842708c2 0x36fe0a6806a9b6b)) (q (w 0x1f041a983430d7a 0x1af435d8a1e9b83 0x32d40a682f500d6 0x1246e08ce707be) (w 0x123c45a842708c2 0xcb41da87c11b6a 0x1dbc54c4a1f864a 0x2a66114873119ce)))))) (q (q (q (q (q (w 0xafa65ac9190f6d 0x1f546daccb51626 0x22c40a28dc18fb2 0x370e3e0823b1532) (w 0x190e32182ab1829 0xb663e0873105b2 0xf7c0a28bd31b81 0x370c16c88b107ae)) (q (w 0x17e216cc04901d2 0xed416c4c158556 0x123c45a842708c2 0xc94196849b0932) (w 0x3ba16cc9e9143e 0xd0c4ab86d10006 0xd1c1bb89ac943f 0xed421388af064e))) (q (q (w 0x1f0450f49ad8092 0x51450fc48f076a 0x370e48c87989b83 0x126c24c81450fb2) (w 0x235c48487aa9b8b 0x144246bc6450d2a 0x2f4c27b853f11a2 0x22c41eb83df1046)) (q (w 0x371440d8dc11042 0xc7c3e082d9135a 0x22d421384610092 0x24643d742d98932) (w 0x126c16c88251142 0x111c22482af0932 0x29645b642af884e 0x1f4c52a42d99aa6)))) (q (q (q (w 0x24260d3853491a3 0x17ec31a8afb0519 0x12542518cba935b 0x8c0dc4a558182) (w 0xbdc6d54a59803e 0x1abc37880ef1b02 0x8a41198b110dfa 0x7c0118a59036a)) (q (w 0x333a6d5c049014a 0x2b8c5728dab023e 0x118402482af0f82 0x35ca6e2c8b5084e) (w 0x372665a8dc784ba 0x1d126e5cdc71159 0xd4c28f88a30e7a 0xa5c12e8da31ae6))) (q (q (w 0xe0a6d1c4a1031e 0x372a6e6c3470826 0x8cc0c78dc91b46 0x29640da82290476) (w 0x1f046b3801f0046 0x109c23088b501d2 0x15cc2fc4da3823e 0x37146d14dc98aea)) (q (w 0x2b646da4dc5855e 0x3bc3ea86d111ae 0x2940a28cb501d2 0x3a46e5823b0092) (w 0x2b661338dc491af 0x1246dac13d11dd 0x333c05287c108c2 0x1f0456c8445004a))))) (q (q (q (q (w 0x22d421384610092 0x1bf256cc267055e 0xb2413b422b8456 0xc144d24dc582c6) (w 0x9c13a82770372 0x83437e4dcb8042 0x19fc13782c90366 0x23bc58882f7061a)) (q (w 0x31405f86a70d5a 0x372c6d74dcf8f82 0x36be2248dc5076a 0x1f046d58db5199d) (w 0x209457280a50092 0x109c2308ad9055e 0x79413b4ad9916a 0x18fc55741e582c6))) (q (q (w 0x79410386fc955f 0xf7c31e839c83cb 0x36826d5c67f0cfa 0x9dc0dc85f519fa) (w 0xbec37e816304ea 0x79655781e51b56 0x36aa17dc1e70371 0x372e11483050e06)) (q (w 0x19fc31e83df1af1 0x54c0db4dd18cfa 0x1bc412d8377069a 0xbd46a786fd0e42) (w 0x274c6e5cdcb1ba2 0x274c0b58dca9ba7 0x36bc12b827504e6 0x1243e08ae51b8a)))) (q (q (q (w 0x2b8c32788b508c2 0x109c2238449076a 0x372c0018dae9b97 0x118402487c1088e) (w 0x372e57188b5084e 0x31726eacae51b9d 0xc941908d33199a 0x372a62ec0bf084e)) (q (w 0x12456c8ae31baa 0x372e45a842708c2 0x367601283251b39 0x1e0c13b81ed0b21) (w 0xed40f24dd582d6 0x1ac435384470892 0x22d421384610092 0x118402487c111de))) (q (q (w 0x1e820f2c8b5084e 0x2a762228787153a 0x375e1bb834d1b01 0xcb413a825703c9) (w 0x3766213844902d6 0x11840248ae51ba5 0x111c22483b5116a 0x374e1398ae3084e)) (q (w 0x374c24982c51b59 0x58c0f2825704e6 0x11843e0816902d6 0x109c2238449076a) (w 0x95c6d74dad95c6 0x2b8c6d68daf84ea 0x22d423080490f82 0x22826d6c427088e))))))) (q (q (q (q (q (q (w 0x373a6e9c5711442 0x2fc4778dd3155e 0x36b43e08049018a 0x372c45a842708c2) (w 0x4fc4774ad995b2 0x4fe05287c10182 0x1c1c23988b11b01 0x36026d6c6c90d9a)) (q (w 0x4cc33f4dcb8de2 0x4cc6d54dcf8a42 0x373c6c086f71ba7 0x2a5c24b8dad01de) (w 0x9401181b5088a 0x1f0409f8d67003e 0x109c230804915c6 0x2b6415788b5014a))) (q (q (w 0x22c44578956827f 0x18fc153867c9b5b 0x353c106867e854f 0x1b3c1bb8207036e) (w 0x123c5718ce70e62 0x35c2103c2a7092e 0x36b410383df068e 0x58c0f2825704e6)) (q (w 0x118402487c102d2 0x125c2478449116a 0x2b8c21384471bb2 0x2b8c3e084471b5e) (w 0x22d421384610092 0x2b8c24b8dd283cb 0x4cc1d78daa840f 0x81c22284ef0c7f)))) (q (q (q (w 0x31405f87b911de 0x12457187c103ca 0x4fc45a842708c2 0x13dc610413f95b2) (w 0xc320f2c53b0b86 0x9a437e8b1105e6 0x1ce423c85f904aa 0x1ab45b8834d1a66)) (q (w 0x5a40b588ef0d4e 0x1241da87c1084e 0x375c65881b895b3 0x1ab43778b110282) (w 0x1243e088ef0d4a 0x8418581b89ae3 0x9d413b82551ae2 0x112456ccdc515b2))) (q (q (w 0x22d42138461088e 0xdd42f088829b5b 0x14742ee88829b5f 0x15fc2ca8daf0e5a) (w 0x13c418f87cd0a2e 0x1f6421384790bf2 0x8a4166816b02c2 0x1c7c1a3825a8e5b)) (q (w 0x12a43a087470e0a 0xd3412d4daf876a 0x17e437e81570e3a 0xb346d784790e5a) (w 0x1f0421389d3057a 0x1cb60b1816b076a 0xd1c1a687310e71 0x1c641a983149b9f))))) (q (q (q (q (w 0x17e46e7825b12ae 0x374e1da8daf0ca6 0xd1c6e787311b35 0x9d439682729b37) (w 0x36b4001825701d6 0x118402484470892 0x2282396c8b5084e 0x1cb26d6cab3059a)) (q (w 0x32c2396c2af10fe 0x2c440db8dd98282 0xac26edc7c10d5a 0x1ce428f8ddb05de) (w 0x11e423d85f9199a 0x1f0405f86ad084e 0x9bc136816b018a 0x1f044a98dda9bbb))) (q (q (w 0xaf423c87549bb7 0xe6a6efc2710bf2 0x1874149439b872e 0x378e1dd85929bc3) (w 0x379625084930e69 0x1eb2115c2350455 0x145c0af84f712c6 0x8d63e985951466)) (q (w 0x379e2ca85510a31 0x9ac58881ef1bb5 0x7be3e086ad04aa 0x8ac1028cb10369) (w 0x8ae3e086a70dfa 0x1bf2696c2c51a59 0x36726f4c2ef05e6 0x9f26cec34d06ee)))) (q (q (q (w 0x6c41c14a5194a2 0x37a4254830d0762 0x30c0b1826f1bba 0x110c3e087b90e96) (w 0xc3417981529bd7 0x9541358b110366 0x109c6f58ddf1bdb 0x33341a687c10f72)) (q (w 0x1f043dc874b0736 0x35441584ddf8186 0x4bc64b8deb86b2 0xe4c0d682291622) (w 0x37746f484a9061a 0x1a9c0b1826d04de 0x1dc405280c50d5a 0x1f043dc874b0736))) (q (q (w 0x35ea6eec0c30092 0x37640dc4d7b8726 0x9541584dd98f82 0x8cc5888de9057a) (w 0x1a9c23c847b1bb2 0x342a23dc7c10d5a 0x9c416482bd1622 0x12a41de83bb03de)) (q (w 0x325c1cd86ad08f6 0x348a1dec7c11af6 0x58c1378ddd1bd2 0x30c1cd8ddf077a) (w 0x1d2c35686a711de 0x31435286ef0f72 0xe6e3e080a50092 0x163c1868d8d1621)))))) (q (q (q (q (q (w 0x11ee3278ab31bd2 0x11ec0b18ded04e1 0xf5c1ef835317a6 0x334c2508ab3073a) (w 0x23bc1cd864f059a 0x1ee43b386ad0d4e 0x12406286a50dde 0x26521cdc7c1014a)) (q (w 0x164437e8379191a 0xb3416482bd077a 0x30443d08adf1b02 0xe6c0b58aff0f0e) (w 0x1a9c47780c30886 0x1bbc3dc87670e96 0x29402480c50d4a 0x2c44186439b8f82))) (q (q (w 0x17e46998de90c82 0x58c136826f1b92 0x109c66683211bae 0x1a9437786ad0d4e) (w 0x4bc6f543bd818a 0xc340e681ad0476 0x9b41378de91bb6 0x1f0405286a702c6)) (q (w 0x6b615e8d70825f 0x325c09781ef04e2 0xe4c1cb83b70772 0x31447783bd16e2) (w 0x1f043dc8771014a 0x2c446ec412f8092 0x2b3c0d6827104aa 0x1114097816b12fa)))) (q (q (q (w 0x1ab447784270736 0x1f040528049018a 0x254c11581b2825f 0x4fc09741ad8f82) (w 0x22d421384610e5a 0x8ec1d8843a825f 0x29641c18d810472 0x29546b3801f0046)) (q (w 0x36742228da3104a 0x1f042138347069a 0x1f046da8d66839b 0x109c2308049014a) (w 0x24ec3c241ef916a 0x111411c8da31036 0x7340f7802514b2 0x29407480bb027e))) (q (q (w 0x109c23080490e5a 0x54a097c12f116a 0xd1c1a6839d0dee 0x7be0d78382839b) (w 0x111c22483b516e1 0x11e41558754872f 0xe6e1bb81b88557 0x46a1dcc3b70cbd)) (q (w 0x12942138cd30c72 0xaf46e48d9a8237 0x13bc2478b4704d2 0xdd419081b9028a) (w 0x118402487c106ee 0x2fec44e4269884e 0x2234450870b06eb 0x1ee41a183bd9146))))) (q (q (q (q (w 0x9a42228449091a 0xd1c45a80490f82 0x2d1a134c42708c2 0x1243e081450616) (w 0x22341ba88a08877 0x11243dc83431146 0x1f04213848d0876 0x11121bac3470092)) (q (w 0x8ec1ba843b98a2 0x30541394375884e 0x373c69982571b36 0x1ee4224847b884e) (w 0x109c24784970686 0xdd41344641868e 0x9a621388b508c2 0x118413484990875))) (q (q (w 0xc5439d4269884e 0x1c6438f82bd060e 0x22c41ef825b04e6 0x2b646e0800304ae) (w 0x22d421384610092 0xef42218497091e 0x34221bac48d04d2 0x23ba1decb711b42)) (q (w 0x1f0405280c5028a 0x109c23080490877 0x1124396c8b50e3f 0x13ba1bac42706ea) (w 0x2940628b71075e 0x1f041ba8447088a 0x22d421384610092 0xdd609f812f04d2)))) (q (q (q (w 0x1ee41eb83af18f1 0x111455c84ef018a 0x9a41ba8499088e 0x109c45a84610092) (w 0x9a6097813f0f82 0x20844158bfb104d 0x8ec0c788d7105a 0x8c0dc81b508c2)) (q (w 0x109c45a8d67003e 0x126424b848d027e 0x9a4157812f0936 0x940a58d66827f) (w 0x35921bac427088a 0x22d42228461004a 0xdd239dc7c1084e 0x4bc13482af027e))) (q (q (w 0x30ec6468dd4827f 0x8ac397876712d2 0x1ac435681ad0e02 0xc940f6825704aa) (w 0x9dc24b8499065a 0x111c224878304ea 0x1cb40b58acf0f82 0x4bc23088b50092)) (q (w 0x54a134c13f084e 0x124564875d0dda 0x6d4279823b040a 0x8c6b5873d158e) (w 0x125c24d8d67003e 0x9a4157813f025e 0x1bb62138461116a 0xabc3768375025d)))))))) (q (q (q (q (q (q (q (w 0x46c65e46ed84d2 0x111439d84ef065a 0x1bb424c8ad31572 0x22d405284610092) (w 0x4fc09787c1084e 0x12a208dc269055e 0x1ac43a381691b4e 0x3ac076839d0e12)) (q (w 0x4be44687cd09ae 0x167c30e891b1515 0x19145a7866b0fea 0x1a54441413f8fa6) (w 0x4bc157c13f04d3 0x1f04443848d097e 0x1bb612a8b10825f 0x1f3438487471589))) (q (q (w 0x1cb624682af111a 0x221a23dc34f08f5 0x4bc23283dd0e5a 0xed423e84bf0f82) (w 0x4be2138449088e 0x1cb63e68aeb027d 0x132424684bf0fb2 0xef437682748e5f)) (q (w 0x255c001800102d2 0x1cbc09743bd88f6 0x29ca097c427088e 0x165447a82bb1a2e) (w 0x9d43018d2688f7 0x3bc15d82570ce2 0xc7c24687c1168e 0x1d561c0825a8e5f)))) (q (q (q (w 0x117c39780010082 0xef4232472f876a 0x1cc4365871d0e5e 0x132426284e719a2) (w 0x224c45385951112 0xed409788a3115a 0x109c223844908fa 0x4fc43d412f8f82)) (q (w 0x1cb426483bd84d2 0x34ca365c4bf091a 0x23da397c321069e 0x17f4537894f0566) (w 0x379c288815903f2 0x191451985950aa2 0x1cbc23248d78fa6 0x2fc21384d1026a))) (q (q (w 0x8d2539c87f11ef 0x13c42d485c90a46 0x5841fe85170bd6 0x6dc0da8381044e) (w 0x117c47780470082 0x8d62ca86450f82 0x17e4377826d1bad 0x33341a7847f0d4a)) (q (w 0x29cc11a84650e5e 0x1f0421388d7109a 0xc7c05f80c5097e 0x21ec44180c310fe) (w 0x79444a4a7384d2 0x119451a83450e5e 0x1a5446b87c5046a 0xc7c25f87c1084e))))) (q (q (q (q (w 0x132426087cd0faa 0x109c365844514e6 0x8d605f80c50186 0x8d4365c9bb110d) (w 0x2222097c11b025e 0x116c0978235899a 0x1d246bd412f8236 0x2b0c1658765098a)) (q (w 0x371413b8adf0b22 0x109c223878308fa 0x1146c1459182d6 0x1ee407684651377) (w 0x109c26b84d1073a 0x1f0419587cb14e7 0x109c1348a9d02d6 0x1f3a562c16b159e))) (q (q (w 0x1a9c69c8695159a 0x1a5454e832b19a2 0x5ac56784bf084e 0x2b1426487d50992) (w 0x2a7605f80c50f82 0x1b2a562c0410369 0x1f0408d8591153a 0x11940238ac48d97)) (q (w 0x13046be89bb9376 0x2fc3658889098a 0x5ac5678591018a 0x46c3e08427025e) (w 0x274c376830c825f 0x353c3a384a90596 0x53a2c8c7310e12 0x13643e546cb8472)))) (q (q (q (w 0x46c54ec4c70ddb 0x4fc453412f825e 0xc32453c8a5111e 0xb2c26e8ac58272) (w 0x1d342738d790b22 0xed454987070bc2 0x111c224847d1b8a 0x164611d8d630e16)) (q (w 0xebc563c3b70bc1 0x23dc566c9571593 0x2b6626880c51ac6 0x2bae6bc83bb1a95) (w 0x109c2688ad9088a 0x306256cc0c31ac6 0x2baa019c5170066 0x1f2a575cd6308ee))) (q (q (w 0x2bfe11d87c115b2 0x2b1e5478ac70739 0x13ac2f083b71525 0x2b1c3dc89bb02c6) (w 0x164411d8d630e16 0x1112563c4c1084e 0x109c5638c1589d2 0x109c385859115fe)) (q (w 0x1646097811b0f82 0xa2a563c0ed08c9 0xe0257fc15d02b6 0xb4c13b4c1980c6) (w 0x95c35842d382c6 0x9d41968bfd1877 0x5ac22384490f06 0x135c477846497fb)))))) (q (q (q (q (q (w 0x2ff4196825707ba 0x1f04213844904ea 0x9540d64bfd82d6 0x11fc2fc858518a3) (w 0x325c1ce84f315b6 0x29cc477846507ba 0x31456783250656 0x1f045fe87b9017e)) (q (w 0x31e6213816b1376 0x2b7c23b8cd10951 0x1a9c3a58c79088a 0x30c06280bf0f72) (w 0x5ac56789bb17fa 0x1f04213812f0b22 0x358c2c7412f8236 0x8a43ae8591873a))) (q (q (w 0x37143f286a10d62 0x9cc12b827702d2 0x18c5888b2098f3 0x2c864ab87310d9e) (w 0x6dc3ae82290d55 0x2f4c02080470b1e 0xf741ec83e308ca 0x196463c8b219642)) (q (w 0x2acc0b485f104aa 0xb346e2827704e6 0x24dc2944c798c9e 0x1d34075819309ba) (w 0x1c1c36786b102ae 0x84265ec39d0e6a 0x31e2108c1b1035e 0x111c224847d0942)))) (q (q (q (w 0x119263cc4270f82 0x29cc5b888ef1bae 0x110c32e856f076e 0x1a94377826b0be2) (w 0x314213826d1376 0x35b232ec7c1017e 0x1a9c5398de511de 0x2fc06284271376)) (q (w 0x2acc666c4a10f82 0x9b4135865d088a 0x9ae63c84270c9e 0x30e432f83b70b21) (w 0xb3456a8b1119a6 0x16463b384271b92 0x186427b85c319c5 0x1ee435685908cbb))) (q (q (w 0x9ac05f80c50f82 0x2c822c8cc790886 0x2b54669865f076e 0x23dc6384b21884e) (w 0x31c606289570e0e 0x26ec0b1826f1641 0x9ac6e484430b22 0x4bc63c80c5084e)) (q (w 0x11922c8c7c10236 0xf7426b8b2181de 0x1ee4003839d0d9a 0x2fc06287c1084e) (w 0xd3c031837e800f 0x8a411d8d8a99c7 0x4e426e4d098942 0x1d34684830d1a9e))))) (q (q (q (q (w 0x11dc24c87310e0e 0x1b740a74d098942 0x55c3b04d0b8e02 0x36342fc8d178b1e) (w 0x8e41148d0b0c76 0x10402381b70a52 0xf8c26b846517a6 0x1f0468483dd07b2)) (q (w 0x128424c84271b92 0x17e468b86589a4f 0x9bc69380069a2f 0x11dc2508ccd02c6) (w 0x9ac6e48591088a 0x4bc501811b18f2 0x1634628426b884e 0x325c2798adb0bf2))) (q (q (w 0x25f41cc847f08ca 0x29cc666800711de 0x26ec5fe80c5017e 0x9ac0b58ad3159e) (w 0x4bc08d87c1084e 0x28d41bb8d8e825f 0x1ac4055826b88ca 0x365c232459184b6)) (q (w 0x12a409e80ef09ba 0x1d1c383874d0d92 0x1cc437a8d810e12 0x35fc27481b50f82) (w 0xc013802102aa 0x1ba437a87190b22 0x1f043988705073a 0x111c22483b508fa)))) (q (q (q (w 0x11cc6c044a9884e 0x1b34013802108e7 0x148c05580ef11de 0xf741f184d708ca) (w 0x11242fa87c10952 0x1ba46c344a9884e 0xf741ec8c189407 0x280c390873104b6)) (q (w 0x12a400280011376 0x111c224847d076a 0x1dd2254c7c1084e 0x12a408d4a0381ee) (w 0x13643e844a9825e 0x12fc58288a314e7 0x22725fec7d30fe2 0x22845fe8c198e16))) (q (q (w 0x227458288a297fb 0x46c5fe882498a3 0x1372254c4a9025e 0x1c1c6bc874d027a) (w 0x8ec5754bfd876a 0x12fc3e08cb50e5a 0xa5c468472d891a 0x229c6368b4f0ff6)) (q (w 0x9a4444413f827e 0x3a43e68bd3027e 0x135c23287bf0fb2 0x2ff41ee83d907c6) (w 0x4fe24684bf0f82 0x4bc09f86ed0235 0x46c23e84a91b92 0x4fe21384470892))))))) (q (q (q (q (q (q (w 0x1d341a78ac709b9 0x12a6000870712ae 0x367c12d87210dd1 0x119402080470702) (w 0x229e00083dd07b2 0x18c6cf804708c9 0x1cc44ab86e9069e 0x4fa468c001114e)) (q (w 0x358209fc11b152a 0x3b4641846506ae 0x30452a89bb19c6 0x35e43748727017a) (w 0x110c21387310e0e 0x12fc1de8888952b 0x128c5754ac7891a 0x2b1c385823b152a))) (q (q (w 0x128e3e0847709ae 0xabe3e682af0fb5 0xabc385811f0e59 0x123425f881f0946) (w 0x128e07b875a855f 0x26640ac8a6301e6 0xa5c12e895b149a 0x1f4c4158891115a)) (q (w 0x135c4688cba8e5b 0x1fc46284a4d89a2 0x1bd413547f18fa6 0x255c135c0a50dd2) (w 0x94526899711a2 0x1f8a54ac4d109ae 0x1f4c43d8b0511ae 0x1fd414b8a508fc7)))) (q (q (q (w 0x1f4c134825d0fc6 0x1fc454a83211112 0x1cb425f87c1084e 0x2a523f1c31f0176) (w 0x1f8c385823b1592 0xabc22287c1103e 0xabe21380bb0e5a 0x109c4778d9d08c9)) (q (w 0x2dc4396c0250f82 0xabe15787ca8fc7 0x2344398826b0e59 0x1f0421380250642) (w 0x29643e08acd04d7 0x294626c87be91af 0x943e0826b12ad 0x256c0b089ba958f))) (q (q (w 0x372414b80a91b62 0x73e05d87c1039e 0xaba52ac0bd14a9 0x4fc097811b0dda) (w 0x1f345ee87d4855f 0x2b2411d88d69593 0x109c0e7814b196a 0x131c26284c9097e)) (q (w 0x109c60a80250982 0xabc26487d91356 0x4fe097811b027e 0x622157cbd31149) (w 0x253428b48d78b3e 0x77e3e981de929b 0xb6a4b1c7d312c5 0x1f4c4aa42db8fa6))))) (q (q (q (q (w 0x243e3e9890e92ab 0xb7248dc7d31235 0x1f4c53142dd8fa6 0x211e3e9884694c7) (w 0x3a53ac7d314e9 0x1f4c00a400f8fa6 0x663e98018802b 0x2cca564c7d31609)) (q (w 0x1f4c3364acd8fa6 0x2c163e98b688cdb 0x30c2599c7d31865 0x1f4c66c4b698fa6) (w 0x6763e9819c97bb 0x31fa3e9c7d312d5 0x25ae01287c10296 0x22825fec64f027d))) (q (q (w 0x7ac0a84c159572 0x30ce0798a029863 0xc542fc82a90dfd 0x334c61886e10dce) (w 0x2ae4563847f1a82 0x140128443027e 0x46c09788a71376 0xddc61b42a9884e)) (q (w 0x29405484650bf2 0x9409784270e5a 0x1c6418a85f88dff 0x1bfc63d825b0152) (w 0x46c2138ac708fe 0x9409f87c1025e 0x29447743158552 0x73c41246ff8f82)))) (q (q (q (w 0xc5437f8d6c839f 0x940e7811b0552 0x367a154c427025e 0xc5623280470082) (w 0x1cb64dd8c831ac2 0x1cb437f833308c9 0x1d343a786e30e56 0xc841db896f09ba)) (q (w 0x109c1548393072a 0x110c09f812f0236 0xf7418a42a9804a 0x1afc36187050dce) (w 0x1400080c7039e 0x2e8463943158f82 0x2a41ee8ce71b9e 0x1f0437f8c7f08ca))) (q (q (w 0x1abc1ee8b208e57 0x360437786f50e0e 0x1cac001801f0046 0x31a395c3150f82) (w 0x255c3638a35014a 0x1cb601287c1073a 0x26ec60f86e71905 0x109c0638c7f0d86)) (q (w 0x1192361c7c1025e 0xe4c1ee88a70dfe 0x1d3e0c98d608dcf 0x1adc35a86f90e4a) (w 0x6e437f806b08ca 0x6da453c9bb0366 0x29403584650e9e 0x1aec36280c7000a)))))) (q (q (q (q (q (w 0x1b8437487250d56 0xb3c18588a702a2 0xedc32f814b029a 0x13240978ac704d6) (w 0x305408d84c1098a 0x9424c8ad517fa 0x1b3a135c42717c6 0x1d3e56a8c911302)) (q (w 0xedc54a88d10fc5 0x73c2228cd30cbe 0x2f406084a505a2 0x1f04097811b084e) (w 0x5440c981b28fc7 0x2c4432f82cf0df2 0x1d343a883b70dc6 0x46c15484dd18e6))) (q (q (w 0x2b5413587c1025e 0x13762138445004a 0x2ec386c25d0e19 0xedc32f82bb103e) (w 0x1f04097811b152a 0x1d36213844504d6 0x1c0c61882290365 0x17e458b851f0dd6)) (q (w 0x2a46488465146a 0xe5423f8d41014a 0x1d3415484dd0d86 0x9ac3e0812f0236) (w 0x11140128ad50fc6 0x135c37342a9884e 0x109c22280250552 0x6a154c12f0236)))) (q (q (q (w 0xa5c66b89eb113e 0xe563d587b704ba 0x137668482331589 0x17e40d9851f0e71) (w 0xb3c3298b1102a2 0x1cc437284dd0582 0x11941ee8de518e6 0x109c63f8ccf0152)) (q (w 0x11dc13587c1025e 0x1b22373c4a10236 0x1194364c0ef189e 0x8ec3a283dd09ae) (w 0xc52c82290466 0x11dc25083150dce 0x4bc08d84270552 0xaa63f1826b0f82))) (q (q (w 0x372455982530e85 0x4bc21382a9104a 0x17e2154c0bb17fa 0x6ca0abc6fd02ae) (w 0x8e416789791686 0x1ac17a82f11a9e 0x147c28e8d9f14da 0x2a42328a350bf2)) (q (w 0x1cc418a86c3199e 0x260426c872b09aa 0x133c13587e30c6e 0x1af43758427025e) (w 0x46c3e082a91b66 0x8cc11d8744862b 0x111418a8a590452 0x1f040978427158e))))) (q (q (q (q (w 0x135426784d904d6 0xaa431b89810236 0xc1452c426b8fc6 0x15c40e78ab314da) (w 0x2ff4097842704d6 0x19c0a741cf8552 0xaa6390825b04d7 0x30dc39b87390dbe)) (q (w 0xe02182c6530bf2 0x1b7418ac25b04d6 0x1c0c38087230a3b 0x2ac18285290326) (w 0xf641f1846511de 0x1f044688c7307ba 0x1192182c2cf0582 0x3ac38e85911ba6))) (q (q (w 0x1cd41ce86e90dea 0xc1426b8997149a 0x342a182c7c111a2 0xaa228fc2290472) (w 0x6dc0a886e90dba 0x82c6de41518366 0x18ec28f830d02a2 0x1c8418a41519a2e)) (q (w 0x163c3b387650dbe 0x54429185ed0cb2 0x1c4c38d851c82a3 0x8cc18682fd0e1e) (w 0x2ac0a881cb0392 0xf8c2328bd311de 0x234463983dd07b2 0x135c26e41518f82)))) (q (q (q (w 0x1f04097830502a2 0x313408d847d0892 0x73c22384a113f6 0x135c3644151884e) (w 0x8a4119823b0e8a 0x846c881b908ca 0x27ec6268003004e 0x111c250844911a2)) (q (w 0x46c09781cf08fa 0x32f20e4c4270f82 0x6e2154c2c1059e 0x196411981eb04d6) (w 0x373c23282a91a12 0x1b7c38e85910bf2 0x1cd44ab86eb0dee 0x136426a86371b66))) (q (q (w 0x4bc46881c902a2 0x46c23e84490f82 0x111c25089fb189a 0x364a0a8c427039e) (w 0x372455987af04a6 0x4bc2138151104a 0x4fc0e789fb17fa 0x6dc0208464827f)) (q (w 0x2a0c508865e82a3 0x73e6dd8c588393 0x11941ee8ce70d9e 0x140c2c689bb199e) (w 0x334c32d865f0c76 0x2b4c3e0812f0236 0x109c222832d12fa 0x2a463f42a9827e)))))))))) (q (q (q (w 0x140c27e89bb0bf2 0xc163e0847f1a82 0x6cc106820b14d9 0x178218ac637157e) (w 0x360223ec1b706f2 0x7c011873d09e6 0x1c0226ec0c70002 0x16342fc8259039e)) (q (w 0x73e27985070ca2 0x6da28ec6511541 0x1c0c00281931b7e 0x2c4416780c71ad2) (w 0xcb415486b90d82 0xe74398897d15aa 0x12645f18c4d19a2 0x46c21384c50982))) (q (w 0x4fc56987c1025e 0x50403581b68b23 0x31cc35c8b110d7b 0x339c6dd87350e62) (w 0x14052846507ba 0x6c38f82 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2150170653798582344836374688079878),(7,119860593524869),(8,9187514494832574906515),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,6789194545579405975685),(21,12349259909),(23,108314244595845),(24,8154397711225463095432),(25,71335072983970160288530573),(28,70126110207819738898407560),(42,13825794191),(44,12349399175),(59,7674750854955835465861),(70,563012083211083824),(77,42041724001879494541936253008205717640),(78,8892267487367984693388),(89,74357276694911356073320595),(112,6936804533563372576901),(113,990909029500035205),(115,959366238378991749),(138,8080475631340185878675),(141,51682885673001),(145,905324691446800424),(147,8117549263472565567628),(151,47834460495913),(159,54981420556329),(161,10470162529),(168,26297162157924637863100423),(169,1324114368627269638),(170,1819486138784964626),(171,2474716445765130410654687773966380),(184,454892702778163205),(185,10773348923201055662084),(186,139648111247486),(192,828761848849604741),(196,810742502202318980),(197,1026937825176912004),(198,1026919682631049348),(203,10847149439983603220486),(204,11953940565911115702276),(206,1040433780048076967),(212,1035923583082487942),(214,17614360210620208143006427687684194308),(228,55617266090229096470323292),(230,17614096576439003086086871210206224390),(231,2476606339827662546078340329037824156572926270526854561811),(232,1806001728584532012),(237,103915929854108),(239,102266259734690),(242,1148550411634647238),(247,2951807851952473432101),(250,110513268105349),(255,1067474069576982676),(259,67793203891239154089839961206641909783),(264,33247747647359167246745609),(277,17613731421257453758138504710075760644),(282,139652339056735),(296,1080968925809049744),(301,11953940561512800755716),(303,8449455565305607004329),(304,125906229469331),(308,1157565308946219104),(309,87046201115900767612665865),(324,104465954029718),(328,1004418729206333606),(332,136901949825159),(337,1121499673456427156),(339,69825297096763),(340,2535563671553291271055937932328981),(341,15053110685878018875453),(343,9298239945237286486057),(347,51682885394454),(348,135254360342726),(351,9408654723692492734566),(355,68725651234845),(361,238715522013962260),(364,6789077428895793078366),(365,851279847053607069),(366,1139514621721690274),(381,490917101146767368),(386,1393934064770828370131382248966372694115393540),(394,572025875307241508),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(407,25390246441303524251942918),(408,12027736550504854511622),(409,12027736546106405347334),(410,959379434061930644),(416,8412674679794329354372),(417,123314344747336099095494722),(428,13503584177088541343790),(429,13503584176538181550126),(438,963883583378350214),(439,1035941177416278183),(440,1035945575865442438),(442,29319919527919615060901909),(455,1044949476249747601),(458,623976489449219984534350364700),(459,2028451434957481487536541967368196),(461,2693544428271510560804),(462,15053020595190753755202),(464,923326993851793540),(466,932334193106534532),(468,986377388634980484),(469,119860593524899),(476,563000536124137532),(478,77078356052853977992953952),(479,1044947826982305928),(483,117112082899092),(496,38387453479846891496267846),(498,136905708085417),(499,572019280922140745),(520,2271892346101135253292025345753104),(521,2271892347914856037619194541916176),(541,3579051185406581317638),(542,981902380739747986),(564,1107989974085869718),(566,122060220711062),(567,9076798001592225022102),(569,14794748136819456540678),(573,633901773564567414845756317716),(574,34156139229635004130992166),(581,120410818699412),(593,1134990129024237692),(595,2150173130585465956269840052797468),(596,11510507469605282035257091677676120493681573117959),(614,139652338819167),(622,5963711796903789760523875970621458),(634,1148557009375518910),(636,15436906723),(647,1049447026616762533),(654,37782953708079925550424114),(655,262472304688214382502863945756),(659,463924642588180487),(662,136904701436071),(667,9408924972660920205478),(676,136904701452472),(699,1135039063399170220),(700,9408915964908889538722),(701,633902378359595187678180262094),(702,1148555905367113890),(709,68726255394893),(711,13429734148748914294828),(712,37782843009597786449846300),(713,13429788191944442740780),(722,1080994217999302828),(723,136901949825174),(733,13503584177088541540430),(734,13503521126143398363182),(735,136901815607429),(736,571989054014914218706867503236),(744,1080995317645164718),(745,1144046262788087982),(768,1071984270166614182),(789,1148554810352246968),(792,17181909224),(799,67793203913522074354191896891502092311),(800,11510708184479510271538027927847727884066741460998),(801,14905536733288342437936),(806,9408969982265559056532),(814,1148550411634647206),(822,77078356174455570609537186),(838,1153061708313116862),(839,9298185943824139460677),(848,1751936540138848260),(849,9224480046619869503635),(850,1769950938648330244),(851,1787965337157812228),(852,8412616116498780954676),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,4612194980717128228932),(860,3252489),(861,3318025),(862,653654103178505948025522798596),(864,3252501),(865,772457079983338439274240475226112904717349898935469236228),(866,3318037),(867,3350805),(869,10625756958961715888156),(871,262470492037476332793191841836),(872,3350807),(874,3318043),(875,3350811),(879,3350817),(881,3219749),(882,3252517),(885,3350821),(886,69825431593047),(888,3252519),(889,1148557009912430812),(891,3350823),(892,1769972931565568044),(893,1787960941393371154),(894,1783483730447679532),(895,135120634614169604),(896,1819512527466643500),(897,1842030525603495980),(898,14352044320389790793794),(899,14499618272979467206722),(900,14794766178158820032578),(901,7584178217),(902,12617949332),(904,14757962747159198941214),(906,3350847),(907,1153061709319880894),(909,3219781),(910,3252549),(911,29319919505400515264700437),(912,3318085),(914,3187015),(916,3252551),(918,1182079708474470032750469733417023291980480533),(919,2150158273491421285300415744196626),(920,14942340130748496445506),(921,1026900988382969956),(922,14610298737421724516418),(923,224307217989731),(925,28413151353713248478396437),(927,103366241099924),(932,3318109),(935,20771662150582052961071254800949592110),(937,900800198816596040),(938,802215371554238147716746117124),(939,3219821),(940,954843394345042004),(941,1134987379439861884),(943,1143994578694602878),(945,3285357),(949,14610325770565971460142),(950,963850593599782998),(953,1035908187637710950),(954,80273342496864),(955,810728206269186100),(956,657604719426961424),(957,309519165997544756919897989124),(958,8486470663287348805800),(961,486444288650321940),(963,486444289657053225),(968,131951059410985),(976,454900949786730537),(988,15089819494550180372486),(992,67),(993,80273342496798),(1001,77076031591937520296018070),(1006,138548934582325),(1008,2150098844208105591415719610859524),(1010,2150098844208105591415721020260358),(1012,42373828161867756138708394333491093526),(1016,9335052399928568316011),(1017,68916188137913343383093396),(1024,9150670547930928717944),(1036,108312768209028),(1038,81919253839900),(1047,136349576364152),(1048,1044962122311188646),(1049,1044962122311188649),(1051,623996135526955026768748314772),(1052,55616122297514336898031710),(1053,9445872513899875238061),(1055,1116979029250982008),(1057,633901773527709959895014596805),(1059,9408668237791386419350),(1081,981902380337037398),(1088,99517144998038),(1111,463922444504809545),(1112,463924093772251215),(1113,69827377741886),(1114,51682885672982),(1115,563009333223923780),(1116,4612194980716322824228),(1117,69825297276990),(1118,69823140833611887920095368),(1119,1148536116574019782),(1120,463922444504735766),(1121,4685981961960171290686),(1122,1153060607123431581),(1123,9445872506202152935572),(1124,1153061709319864540),(1125,50583374045204),(1126,69827377725500),(1127,71334740735372763992096820),(1129,60480052568134),(1130,120960574963893),(1131,76473302878739515617616004),(1132,633891797232867035849656401960),(1133,2271904730338006202848682145497134),(1134,1153061709319733436),(1135,64987179143083960426365063),(1136,454910297179234340),(1137,8707894651363880632489),(1138,1040449725517078678),(1139,69826371108947),(1140,7933005284632488460420),(1141,1139527817807634633),(1142,1153061709319864508),(1143,2435105338364073656324),(1144,1153058409979388088),(1145,1139527817807241364),(1146,9445872508951536042172),(1147,17614197988489741427524116663320698901),(1148,17181909207),(1149,17181909176),(1150,6936804533563641110676),(1151,120960709206164),(1152,1148522370933604502),(1153,855785095612776583),(1154,7305671843998910709895),(1155,563012082606874641),(1156,9076843046387410583687),(1157,12415565864),(1158,1841988741812600838),(1159,105015844151461),(1160,12416016424),(1161,9445872508949925167261),(1162,8486403092793753395252),(1163,1071984270166769830),(1164,16980025501),(1165,140200551743650),(1166,1044936279962443912),(1167,1153060607593250925),(1168,69825498669118),(1169,116010826121366),(1170,7416419872882348327024),(1171,1153060609606516829),(1172,1148519071995969686),(1173,46733808001044),(1174,140754603155640),(1175,72846340749789059542712456),(1176,69824827088918),(1177,118207634505758),(1178,119989355976491107170304004),(1179,314470321470415540720478142508),(1180,14362001437),(1181,110510986133649),(1182,12349243401),(1183,14362091606),(1184,69827377725493),(1185,454896551270432809),(1186,101165137199125),(1187,101165606961285),(1188,8560320698775009566884),(1189,45633759518740),(1190,71335072983970151429120038),(1191,9445881522749001547998),(1192,772470550095933517331647990608296416822087462681416089604),(1193,2150190453584585897409895756611588),(1194,76171182117838041390874820),(1195,2150183033198643116711202311913476),(1196,67627213692964),(1197,101167217803412),(1198,572010484829143110),(1199,9335097462319832735940),(1200,828761849185075261),(1201,1139514621251829917),(1202,125355601207437),(1203,454917442998018089),(1204,454892702644117542),(1205,3578979127262653333510),(1206,37783101282028116576215081),(1207,69827377856604),(1208,9335160511064878760114),(1209,436895898602479645),(1210,117656267702335),(1211,508960089106333704),(1212,68727664943149),(1213,563017031214342189),(1214,454914145604223049),(1215,314473646348532946167048814636),(1216,563017029469773901),(1217,103366241099940),(1218,131404458352762),(1219,1031425481885720733),(1220,136901345706132),(1221,67627213692996),(1222,68725651431484),(1223,563003285440069692),(1224,454910296977907782),(1225,9482747975546707083364),(1226,508962286787174438),(1227,122407650373614628820762655),(1228,828761849185280148),(1229,8117414155483744444549),(1230,136901815607460),(1231,9371972920119111884869),(1232,9335097462319832473764),(1233,108307600261140),(1234,69825297104947),(1235,436895898602676292),(1236,74356280566222827522080855),(1237,810701265616691252),(1238,9261094285200233324638),(1239,9445881522749001547966),(1240,17046683745),(1241,8560320698775009263749),(1242,68727664902197),(1243,68725651243059),(1244,563000534983155732),(1245,391858250309730311),(1246,1031445275242299525),(1247,9371909852130196578344),(1248,1126035161941188755),(1249,594273485916183034693709578376),(1250,136905372770519),(1251,12349259797),(1252,16912449633),(1253,936835043887792261),(1254,11275083816),(1255,13422567496),(1256,16107044961),(1257,46732801359901),(1258,69827176357919),(1259,572025878663045173),(1260,16711999657),(1261,14899929301),(1262,101165137297417),(1263,6494042135699504857224),(1264,110513268007060),(1265,81919790981202),(1266,14227873876),(1267,136905708339381),(1268,12080390196),(1269,76169374120719644240347284),(1270,140754200355045),(1271,120960573808661),(1272,118211795779732),(1273,786461),(1274,1278048),(1275,59380406312996),(1276,8560194562796909822084),(1277,562997787881611284),(1278,60480052420678),(1279,495452589698629654),(1280,572024230469492830),(1281,83022926872672),(1282,17047216301),(1283,56631426015279),(1284,135254360244371),(1285,14430027923),(1286,60480052568102),(1287,1107994922089595015),(1289,12148088965),(1290,56630419439654),(1291,1071984270167023791),(1292,74357424264358696855150760),(1293,968391030222250120),(1294,101167217918085),(1295,144296340892049234050952926176814825660422),(1296,69827377872990),(1297,110513267908741),(1298,563017031214735420),(1299,9076870067985173766183),(1300,9076838540034976899143),(1301,1144052858179518559),(1302,136904701681848),(1303,846777897163456669),(1304,1040435979876712623),(1305,9445872513900143747260),(1306,463918595878494230),(1307,9076843046387410083975),(1308,117112082825397),(1309,9076870067985376133286),(1310,1022420481855627428),(1311,70126147029240945290018964),(1312,9408911461862038323366),(1313,360328106927792145),(1314,1040432680938946695),(1315,463918596079820822),(1316,495452589698654246),(1317,9372053976120003051668),(1319,1108016912322150575),(1320,810717758291107892),(1321,1107986675551035542),(1322,262471398990104467994314973190),(1323,572019281995890736),(1324,26391030702085),(1325,99517144924293),(1326,572019282331623472),(1327,1107986675349635135),(1328,508966136420106257),(1329,9408668239440653861014),(1330,56631627399206),(1331,463926292795432998),(1332,69827377684511),(1333,140204713124024),(1334,69827377872958),(1335,633902378211998707192077582498),(1336,63777626147688221615734916),(1337,69826169790551),(1338,9408924972108010037384),(1339,92369111253032),(1340,98966181019700),(1341,1148550411634622633),(1342,990909030103941189),(1343,563012082606710825),(1344,564567155771016743521914953876),(1345,563009333827960868),(1346,508960089106317320),(1347,1080994217999302821),(1348,382843355748802580),(1349,9445881522749001416894),(1350,91812442480676),(1351,123314603042287727034376258),(1352,7584178224),(1353,307042076661112988414421516332),(1355,53332421550148),(1356,11510708184479676283023492290565958187975690231814),(1357,9445881522747390746814),(1358,8523604055),(1359,131399223476272),(1360,4501496501875354673202),(1361,1026932878649893029),(1362,74356870952089782995337278),(1363,7674777890300112208007),(1364,1139527817807437981),(1365,9445872513899875115196),(1366,77380587633867219133939732),(1367,69825297080351),(1368,4612194981816908292169),(1369,16912310332),(1370,120960574963733),(1371,564567156693471051244407005341),(1372,8389484636),(1373,68725651243067),(1374,9408965508355497582782),(1375,69827176046639),(1376,6174711875),(1377,307042983687519092713074475052),(1380,9408979020803646857378),(1381,9408979023553701462238),(1382,64382089111547529435299997),(1383,7181475876),(1384,6612367618688432753611712451985414),(1385,68726255427661),(1386,8389361723),(1387,56631425687559),(1388,11327897825714555468057831033813132502679607828501),(1389,59380540940324),(1390,463924644064911433),(1391,55531578957860),(1392,307042983687456031321362907180),(1393,8523702366),(1394,8523595835),(1395,454917444139106381),(1396,9408924972111030313161),(1397,2515298597341762051054508045631516),(1398,990910129817288852),(1399,72846340826363998915141768),(1400,1153060609606778989),(1401,37782953708079925550268453),(1402,563009333827764284),(1403,108312969494662),(1404,77078319285482021289967806),(1405,105011884277854),(1406,118207567093831),(1407,135252682408099),(1408,549957119701187067130858567274130766700588),(1409,1139532216054038556),(1410,77380661294714143345311906),(1411,1148557009375428796),(1412,609123928839132257366955073572),(1413,2271899778577775274351287710793772),(1414,631424986680919950936589779111),(1415,77078097884011944036024486),(1416,1819512527466668073),(1417,1148557009375109293),(1418,2576128491365168170659189658861612),(1420,116004651442244),(1421,131400163344478),(1422,8191322725117680476198),(1423,68916557090809215412502669),(1425,119688342092277903713206338),(1426,1148557009912430780),(1427,563012082606932016),(1428,77078245480477032680317118),(1429,103366442524835),(1430,8523395679379461947524),(1431,8117490733720443977873),(1432,9445881522748665798861),(1433,77380587633858430155210914),(1434,9372081033456257990840),(1435,140204444623080),(1436,277331515718200808123054522372),(1437,16643981341),(1438,56631426162767),(1439,14462814868921438027822),(1440,1121527164670107874),(1442,7859218307238809895077),(1443,1886474563802689492889026859032582),(1444,846776247694729373),(1445,572025879736934494),(1446,619044376919506660841263349906),(1447,9445872513900143747292),(1448,563012082606833724),(1449,609136020496080757307890385044),(1450,1107986675349487751),(1451,563012082606833717),(1452,563012082607030325),(1453,135254830145746),(1454,101167217647749),(1455,1139547611097391288),(1456,118210789048486),(1457,7785431311700773118084),(1458,1121531562515046584),(1459,1035950523265114246),(1460,9445881522748464136354),(1461,508963389319012425),(1462,572019281996005438),(1463,12349243527),(1464,247610980104290664207699984388),(1465,68915560935102388437680260),(1466,172882219891445379294602827415091591757868),(1467,436899747228942367),(1468,463922444504735782),(1469,1062977070912282788),(1470,463922444504834121),(1471,828748653166469253),(1472,1121526065091354820),(1473,1108003720128938134),(1474,1080995317645303982),(1475,74357424264358696855126184),(1476,136905171460325),(1477,144296673057056456867193687902728659058694),(1478,120960709206212),(1479,1148557009912316094),(1480,4685936918815998361673),(1481,454917444139032612),(1482,1031445275242807497),(1483,120960574963845),(1484,101166412439685),(1485,9445881521099398504670),(1486,1040449725517054102),(1487,55529833930793),(1489,70126147096801536703266948),(1490,905324691513852052),(1491,77078097838972647616594086),(1492,1031441426750709908),(1493,9335178530960543547549),(1494,14647165178680061501444),(1495,990895282651840645),(1496,1108003719927685270),(1497,140754200436967),(1498,1080994217999245484),(1499,101166412382343),(1500,69825498636355),(1501,633902378359608698477062373582),(1502,9482765981703577469109),(1503,139102516822173),(1504,139102651064477),(1505,8892375592454497796232),(1506,8560329692229227577479),(1507,8449545647194900054152),(1508,1031445275242733716),(1509,1031445275242733749),(1510,77380144857966262831538351),(1511,125908377215123),(1512,1121531562649125033),(1513,62129789599785),(1514,68726725247029),(1515,68723033915428),(1516,127008023060627),(1517,120960709206173),(1518,77078245480485829779751074),(1519,1062977070777794597),(1520,7933032307332180639879),(1522,1108007568822427798),(1523,1062977070777917636),(1524,1107986674544197779),(1525,110513267851399),(1526,13490389127),(1527,16712007864),(1528,828744800513179716),(1529,12349243415),(1530,12348219413),(1531,130299711848496),(1532,76473782453557429774450736),(1533,1148557009375502556),(1535,77380587633793002971570244),(1536,136905372786872),(1537,1040432680939102358),(1538,959367887847833764),(1539,118209849139335),(1540,139652943691981),(1541,2040040),(1542,16711983305),(1543,1139548160517439581),(1544,463926291520200745),(1545,110513268007062),(1547,1787985130246430726),(1548,16107003945),(1549,125906229469332),(1550,1040435979876712614),(1552,9408911461862038323398),(1553,11342610567),(1554,71335183677961894102401192),(1555,584377824689863841435209760933),(1556,71335183677961894706446504),(1557,127008962560169),(1558,1179745),(1559,122610379309262),(1561,10134519904),(1562,563017029805056045),(1564,563000534513369133),(1565,15089733919010300411908),(1566,119860593524832),(1567,122601385639958),(1568,572017632124526614),(1569,950360688592978068),(1570,5192923286723219292046818753814569),(1571,1139548159443050557),(1572,490936345016475718),(1573,572025879535558743),(1574,563003285574426644),(1577,72544293960510362747117716),(1578,127008962322503),(1579,1153060607592603709),(1581,2097401),(1582,1416241614287347687134003805873288013120970758),(1583,9445872508950931800237),(1584,454914145738465353),(1585,144296507045528899218114112860379381407750),(1586,495452590436966473),(1587,495452590638293065),(1588,544757998046121431976292982854),(1589,1148557008368713906),(1591,1044936279962452103),(1592,94294077191006470432826095024429473448950418863726613),(1593,2555846082366163931527589801771038),(1594,508962288800735305),(1595,9408839397120100843670),(1598,13503584176538181550119),(1599,19949194611137382822494212),(1600,99517144940692),(1602,126450616000608),(1603,83022121566304),(1604,4612194984565687156772),(1605,9408979025203304448222),(1606,62127776063527),(1607,2515298598550835422096582739853378),(1608,68727664771117),(1609,122060220457095),(1610,69826371084375),(1611,252563344724350999821138575364),(1612,2576128491667288936085707345477676),(1613,1022438075987951764),(1614,1139547611097530583),(1615,1044936280432255111),(1616,9482747966750479745108),(1617,83019436843090),(1618,12876304794493026664514),(1619,262463237744553761983627837444),(1620,74357719601440899483353238),(1621,16711999689),(1622,1108016365720871081),(1623,901257829432699492432431382569),(1624,21763099804354644795244548),(1625,101166412382353),(1627,508967237542551600),(1628,16711983273),(1629,262470492037476332790507159556),(1631,436896997912944708),(1632,454892702778335252),(1633,8560118009301034123397),(1634,1153060608667254963),(1635,135252078354582),(1636,423386199232208969),(1637,572004986935435337),(1639,19949194611138482535448580),(1640,119687567288493311217205314),(1641,68725584339004),(1642,562996686692458525),(1643,125906229543045),(1645,17614096571487847391846150224063021060),(1646,120960574890117),(1647,130857387729065),(1648,963883583378350217),(1649,391853304319385607),(1650,454892702644117512),(1651,2150187984958800258232302042628102),(1652,1108003718182617254),(1653,12349235336),(1654,20771479616327491572077834781940203566),(1655,117110337503365),(1656,589329282504707858800415850583),(1657,549493036447842323),(1658,14429913224),(1659,7342533810797765787782),(1660,99516339634312),(1661,1107989974287294630),(1662,55531914371117),(1663,1842030525804879918),(1664,2150190453584401461496005454520324),(1665,1472713363241877508),(1666,309517049676330112222436499502),(1667,3800484189480675614761),(1670,1652879341253935148),(1671,12349145109),(1672,18777597050402363529304283675741339692),(1673,4612194981816908029993),(1674,69827377856572),(1676,572010485164728400),(1677,4685981954812607651913),(1678,50583374045252),(1679,2292182188181463838263381710028846),(1680,116004651442196),(1681,62126568210473),(1682,454910297112125460),(1684,810742502202318997),(1685,563003286044237904),(1686,68723436593188),(1687,572013783632502857),(1688,1643872141999194156),(1690,262463237744567271133242507268),(1691,55528357437448),(1692,463926292795170823),(1693,8523726907),(1694,119990389043703778071969810),(1695,62129655382057),(1696,68726725271643),(1697,68726724976693),(1698,13429788191944442781740),(1699,62126568210477),(1700,454907547997511750),(1702,631425591586668726654961828062),(1703,1819524075560099884),(1704,67627347927078),(1705,572019281996005414),(1706,959367885767114885),(1707,463924642588205063),(1708,508960090515800137),(1709,53332018634781),(1710,119989023840511190087385094),(1711,34088081924117),(1712,98531217785703672605704233),(1713,62128782958640),(1719,463918595878076423),(1721,1148517422728528022),(1722,8389492795),(1723,572025877991931983),(1724,2515281263158786803703400460992540),(1728,10847144905045612494854),(1730,564567155623429275735309918356),(1732,137997233012830),(1734,68726724984891),(1738,1080924390957080656),(1740,633901773564567414844750282780),(1746,8389484597),(1747,29139474292756),(1748,454892702174257172),(1749,1010197459362776192571587182654),(1750,16912310325),(1751,1382790498649770401601173323471359296974061572),(1752,19949416080169151068422148),(1753,1010197460063806521014512951362),(1755,589329282504707858798335475799),(1756,855783445069873182),(1757,144296839210555928168030771995941166981159),(1760,17614299425298978765985464621193158662),(1761,139100367863836),(1762,29140078370836),(1763,140199880605846),(1765,14647174184229780127750),(1766,1248986026793850955542366939058972799765970952),(1768,172884047579944536523232365190066219761692),(1770,901257829432690471489281269780),(1776,1148522370530853014),(1777,13429788191944442880044),(1778,119688268305299409180672066),(1779,9335137994714801275044),(1780,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510930,get4 s2510930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c441ee819102a1 0x1afc36287050d56 0x5463e080c718fe 0x1b0c31b8aa112dd) (w 0xb3c18281510152 0x111456a82a9065a 0x46c21388cb12fa 0x164409f8ad3025e)) (q (w 0xaa65278bdc82a3 0x97414b80d704fd 0x1af2182c81f0f52 0x1ae43988b111b76) (w 0x35d43e08ce70e6a 0x339c0e781670a06 0x1cc463980eb08ca 0x1ae600284770f82))) (q (q (w 0x1843df8cf90f31 0x1b0e37a8d810d7b 0x372a35ec6bd0371 0x8a411c86fd00d6) (w 0xb3c36186bb0d7a 0x141c2f686590582 0x1efa35dc325065a 0x147c18682ed1b72)) (q (w 0x14042fc863b0ca6 0x147446986bb02ce 0x135c23280e90156 0x1435c83dd07c6) (w 0x2b4c08d812f084e 0xc9419681510b22 0x35d458846b9827e 0x26ec23285031ac2)))) (q (q (q (w 0x1ca435380ed1a72 0x1aee39a873118e6 0x1bf228fcd8d0a3d 0x147c16086531a7a) (w 0x6dc28085030452 0x11c02089bb1a6e 0xf7426b846511de 0xcb419286b90d76)) (q (w 0x2b4c3e0812f084e 0x54423b8591027e 0x2bcc282451f8236 0x732329c4f3039e) (w 0x7360d9830d0416 0x73458881390561 0x1cc428586510caa 0x1ae623b83dd19ce))) (q (q (w 0x6bc108847d0b75 0x373463e85dc8423 0x50409b8211036e 0xb043678b1105e6) (w 0x1ae40b38af315ea 0x31cc3b7865319ce 0x29c23283dd0e62 0x11dc00280a50152)) (q (w 0x1b0437884dc814f 0x7c23986cc826f 0x1f044dd8c7f01de 0x10436581b68423) (w 0x8440118c7f008e 0xf8c26b846511a6 0x4dc36d8de507ba 0x109c28f8449014e))))) (q (q (q (q (w 0x4fc56987c1025e 0x29e08d81510b22 0x1439881cf19cd 0x14746828658839f) (w 0xc540e784650156 0x24dc5c541cf8c6e 0x17e433d82590156 0x73c0b385011a9e)) (q (w 0x1cc431b8427064a 0x11dc09f8ad309aa 0x73e00287c10236 0x195464c8b010399) (w 0x142c18a858d0b02 0x135467387310ede 0x9ac0db41cd88ee 0xb043678b11041a))) (q (q (w 0x2bcc6a78af50cf6 0x194c67381cd02ce 0x112405280a908ca 0x16442138005039e) (w 0x1354398863709b2 0x54423b813f15a6 0x1f040538db30dbe 0xb0437d41cd8236)) (q (w 0x140428185f90cb2 0x112419686a71376 0x18dc39a81cd026e 0x54423b80a709aa) (w 0x1f04097811b084e 0x1bf2053c13f15a6 0x1a9c6af81b30416 0x140c2c689bb0456)))) (q (q (q (w 0x111432f80bd0182 0xb4416389fb12fa 0x1f0421380a7094a 0x28bc3d740a7827e) (w 0xa5c0b084a50576 0x20945678ab91566 0x193c09f812f014e 0x4de52a8448814f)) (q (w 0x19c41e881ff0b49 0x17e20a8c12d160e 0x2a6467384f30c86 0x1bfc4b584650152) (w 0x31a0e6c7c10e62 0x1b040e680050296 0x1114196832b19a2 0x4bc213844712fa))) (q (q (w 0x1324053813f0f82 0x46c26084c7098a 0x126c6e187be827f 0x29c09787d9027e) (w 0x221a09fc11b0992 0xb720e6c13f014e 0x266413e8bdd149e 0x97414b861d0c8a)) (q (w 0x2f4a0e7c7eb1112 0x4f43d441ff8b56 0x8ae3e589190423 0x4bc40f813f039a) (w 0x19140a8413f827e 0x543b9415185ca 0x1fc20e6c00f0032 0x209408d84bf0e16)))))) (q (q (q (q (q (w 0x29c09f88a1025e 0x29e08d813f14e6 0x30405e83570d4d 0x2b4c223873508ca) (w 0x16040e4411b884e 0x5f42a98a3e825f 0x5740ac827e827f 0x96602083808393)) (q (w 0x2bba0cbcad7032d 0x1e3c427807d0abe 0x9ae18f832b0642 0x5ec163c0850079) (w 0x308c61687c300fa 0x1b0406380a30f32 0x11941a2826b19a2 0x1ef409f8c8101d2))) (q (q (w 0x29c133814b029a 0xc7c56080bb0992 0x232c2138445004a 0x5ca09fc6250d3e) (w 0x30e4372826b8a06 0xedc2f88cd104e2 0xb46166865f0cb6 0x1f3a18ac8130ffa)) (q (w 0x29d407480071ade 0x2f5403e8109076e 0xc543df87d9185a 0x130426480a7027e) (w 0x11140128ac10176 0x189434f88cb084e 0x11ce133890a827f 0x4fc239829b0629)))) (q (q (q (w 0x11140128ac1014e 0x1ef209fc8cb084e 0x24ba239c4c9014e 0x24942af8b0502ee) (w 0x4bc3e287d50106 0x306c3ec87cd12fa 0x12fc213847304ba 0x4fc46580bb0992)) (q (w 0x11ce2f88270827f 0x4fc3df82d10fb1 0x9456084c9014e 0x13344658427088a) (w 0xb4622d8297027f 0x4fa23ec14d0f2d 0xb4418a829b08b6 0x232c2228ac1004a))) (q (q (w 0x1e2209fc0a7084e 0xb2438042d180fa 0x29c4044315857a 0x3dc42344dd827e) (w 0x28c0bd81770752 0xd5c08d86a7060a 0x106c20a887d187a 0x20c2af838b14ea)) (q (w 0x2b043f5884d1106 0x9741338445063e 0xd14213897d052e 0x4fc1ee845f0e6a) (w 0x137422280251582 0x2ec14b812f084e 0x299443e411b9196 0x3a46018d73031e))))) (q (q (q (q (w 0x97409f811b08ca 0x222414b842709ba 0x60448d411b827e 0x308c0d087330516) (w 0x2f41ca872d1116 0x1cd425486a70146 0x224c30e87cd09ae 0x137460d811b0392)) (q (w 0x9456080bb027e 0x99c4658427088a 0x213a08dc29704ba 0x258432f412f93c2) (w 0x232c05d811b076e 0xa5c12e8427088a 0x11fc4b0865a8237 0x2ec12e82970236))) (q (q (w 0x11cc32d411b9196 0xb3420dc503072b 0x11fe3fe845f97aa 0x117c27d89e10d51) (w 0x200a22fc47f0536 0x104406853f0702 0x58423285230a32 0x9c41ee83d907c6)) (q (w 0x1c2f885ed18e2 0x15fc1db865b19a6 0x1ff44058bd5059a 0x46c22f831f1582) (w 0x232c05d8427088a 0x208a23fc0a7027e 0x294396846518aa 0x1cd425486a7017a)))) (q (q (q (w 0x13764108025084e 0x137419089e11035 0x2b043df84d709a2 0x109c222811b08be) (w 0x29c09f88cb0176 0x1d5223fc47f0536 0x119437480410e42 0x9c41ee83d902e6)) (q (w 0x1c2f88c711872 0xb341db865b19a6 0x46c22f847f17aa 0x2ec2228ac1004a) (w 0x4fc05384271196 0x4fe05d88ca8237 0x29c409868f13c2 0x109c27d8445052e))) (q (q (w 0x4fc60d445f8236 0x46c409845f1122 0x23dc42b445f814e 0x2ec14d89e10fb2) (w 0x117c4158447088a 0x109c08d88131082 0x643e1411b814e 0x1f1222fc015001e)) (q (w 0x13cc284447f93c2 0x1e7409e87bc8a3b 0x191430e82a88a3f 0x72416e84cd0553) (w 0x232c05d827d1332 0xa5c12e84bf08b6 0x164409f81ce8b23 0x27a0e7c11b097e))))))) (q (q (q (q (q (q (w 0xcac3e64591882e 0x30b403e810e8b4b 0x1ef414d88cb0176 0x30f22ddc0a70992) (w 0x166c48986730962 0x1ea448d85c712c6 0xc0413487eb1106 0x207c22380c30c87)) (q (w 0x109c134894f1516 0x46c0e785bb0c3a 0xc8426e4653897e 0x2784354881b09f6) (w 0x1efc48584d709a2 0x16ec3e080a70ffa 0x111446580bb039e 0x89c54f44dd884e))) (q (q (w 0x22f4661891707fa 0x71a35cc1a10a9a 0x2b642ac817f044e 0xd5c003832b10f6) (w 0x1dd41a286b910fa 0x41407480f308ca 0x23dc42680831846 0x202414d87cb09a2)) (q (w 0x2ec3e080a7084e 0x232c22284dd063e 0x193c21385bb0ca6 0x23dc3ed40078236) (w 0x111405d89e110b2 0x2114416829b088e 0x109c0e78007102a 0x46e2748007814e)))) (q (q (q (w 0x26640e7c2a905b9 0xaa612e873f0392 0x204c42b82a113c1 0x5ec6198a6289bb) (w 0x73a2ddc7eb02ee 0x1294443898305c6 0x20243f585bb060a 0x46c00384bf014e)) (q (w 0x4220e7c29704ba 0x36120fac1f514ee 0xb6c47e4305930e 0x1dca329c3011236) (w 0xb6c0708753069a 0x3cc0cd81a108ca 0x194c234828b01d2 0x72406b861d04ba))) (q (q (w 0x109c06b89e11846 0x67c6b940e1852e 0x1aee4d5881e8d73 0x245235ec1cf1355) (w 0x1dda360c3451856 0x32c06a8a79176e 0x1af440f46c38536 0x135c3e541cf839e)) (q (w 0x1b1607b89028d7b 0x1b2606580d50ee9 0x1b2e43d8b511105 0x21f40418c2b14ea) (w 0xd141a78357109a 0x110c3dc80ed08ca 0x202414d8835084e 0x12a236dc0a70932))))) (q (q (q (q (w 0x9c32c86a70a06 0x9cc13b85f104ae 0x31cc1ce86db0892 0x128423b84271bca) (w 0x1c24c82cd106a 0x9240ef41cf839e 0x1af40e744a98486 0x25420e7c0070932)) (q (w 0x1a9c12b8273057a 0x1af6224832d09e6 0x9a45738b9b1909 0xef63228883077a) (w 0x2f7404382e70259 0x176c11f85a90f1a 0x112405d83bd15d6 0x19143f5848d084e))) (q (q (w 0xed41d883bb0c3a 0x12fc3e584d71af2 0x1ea400387c108ee 0x4f408d81cf110e) (w 0x260a003c11b0f96 0x30ac44d41cf82fa 0x135e22d84cc877b 0x1e003811b1111)) (q (w 0x232a08dc0c50dfd 0x109c23080490876 0xc94320443b916a 0x109c1ba84468bb7) (w 0x1b6e2af838a86eb 0x138a36ec9c71195 0x138e54589af07ee 0x232236fc91b0fa5)))) (q (q (q (w 0x32c08446e78b36 0x22d407486dc8dd3 0x140415585f88dbb 0x176c63142ab8d62) (w 0x12642138641068e 0x9cc0b882aa8a03 0xdd2155c44904ea 0x194c23443758876)) (q (w 0x1ed4415861d01ae 0x10ee48588130ff2 0x11a63ce89190ff9 0x27a22edc6950dcd) (w 0x260a320c0e91102 0x1e6c53182e302ee 0x10ec23486410f3e 0x1e1221dc0e91216))) (q (q (w 0x11a61c5814d083e 0x3c00c80150035 0x22d4053843a8c83 0x1c1ba849b0932) (w 0xdd424c89c88877 0x29c4e646e7800e 0x1b7c2ed89d08de3 0x1bee14d8083124a)) (q (w 0x1bec659814d0f11 0x258a37dc0e90536 0x224050812d0482 0x123437d470f883a) (w 0x118445a80490a02 0x1c1ba843b084e 0x1b9e37886e70f82 0x339c39a86bd143d)))))) (q (q (q (q (q (w 0x2d1c18585df07be 0x1243e0814509da 0x112424b8499091e 0x22d402485010e3e) (w 0xdd421d842708c2 0xdd600386e70f82 0x166c0e381f90ce5 0x10ee34a855f0492)) (q (w 0x14060ae815b1251 0x111c060813d0dfd 0x124223873b084e 0x30645a842708c2) (w 0x300c3d1834d0f59 0x3865d2825d01c2 0x1e7453180d70609 0x29c07083058a02))) (q (q (w 0x1ae612e86b881c3 0x35c06680db0036 0x29c485830501c2 0x1184252848d01d2) (w 0x38606088b5084e 0x1e460182650eed 0x308c5d28105122a 0xc163fe890b0d86)) (q (w 0x30425280e10f3e 0x109c45a80e908c2 0xb8c13d40c1814e 0x1fac12e8a630b76) (w 0x22d407480e18542 0x9ee0538809110e 0x140412e899914c5 0x4fc053890b01d2)))) (q (q (q (w 0x1182280c007116a 0x167c28b84f7122a 0x111418f86a902f2 0x20ac05387fd084e) (w 0x29c3fe87df0dbe 0x1b0c09f8ba48d87 0x1ff448588b501d2 0x1c0608501014e)) (q (w 0x9fc0578a02827f 0x9742dd80e11426 0xd1423040e18542 0xdd4060827a8a03) (w 0x1cbc09b40c1800e 0x4de24a8427068e 0x1e7c09b8c131035 0x1f042138461060a))) (q (q (w 0x3ac053890b0ffa 0x22d407487bf01da 0x306003813f0182 0x21ea09fc027072d) (w 0xd34192887d1856 0x1b24084427b909a 0x19642818396860b 0x17c412b80270e5e)) (q (w 0x109c13982770892 0xa6c5fa439799a6 0x20d416683970b77 0xe5e02480a71012) (w 0x16ee05385bb1011 0x111c13a82ab027d 0xb9c338413f8892 0x125443d87a90b3e))))) (q (q (q (q (w 0x16bc37e86cf0d7a 0x21f40c783530a4a 0x17d412a8c03051e 0x10ec441813f04a6) (w 0x191441a83730106 0x1fac36f81e10c3a 0xed4246829b01d2 0x111c22487cb01d6)) (q (w 0x1241cb88870b76 0x29c404842708c2 0x1c0608375116a 0x20242dd844904f6) (w 0x109c2308345014e 0x3061ba8007116a 0x19144418269169d 0x9ee1328c02827f))) (q (q (w 0x151c2e182490bcd 0xdd624c86dc8557 0x177a1cbcc1310b1 0xef44cf443b8b5e) (w 0xef61a28373069a 0x22d224ac25d1805 0x9ec3af45bb81d2 0x4141a680791136)) (q (w 0xa6c5d288591846 0x3a405388150176 0x109c0608461116a 0x182c41945e7800e) (w 0x1b0e2a686bd9806 0x29c40a829b072d 0x30400388b501d2 0x11842f38449077a)))) (q (q (q (w 0x109c00380c1102a 0x15344194007814e 0x3cc3e140c18ee6 0xef61938cda872f) (w 0x29c00384d90f79 0xd340fa88028bcf 0x242c5258621101a 0x35c28f41f58cea)) (q (w 0x22d423080e903ea 0x1c05384270bce 0x17e4054815483eb 0x255c56a896f09fa) (w 0x1cc431b80250886 0xc74060875282ab 0x13f660d87cc8183 0x163c28fc5b30cf5))) (q (q (w 0x1d3c4b783251a9e 0x109c22181551922 0x18dc4c087310eca 0x140548ad082ab) (w 0x8c28e8332800b 0x4bc00280c70002 0x14e2002c2a11836 0x18840d0828b130a)) (q (w 0x2a42fc84f10f9e 0xe5c24a412f84ba 0x4bc063801d0f9e 0xd140028a351846) (w 0x1c9c31b82a108ca 0x133c3e084d50e0e 0x4063400589b2 0x129400280a501de)))))))) (q (q (q (q (q (q (q (w 0x7d42138155088a 0x260426a84cf09b2 0x36cc36886c70c6e 0x13f2002c0070f82) (w 0xa8423f80c7864a 0x109c002812f8892 0x160fa800709b2 0x556150893d0705)) (q (w 0xec40aa8dc309b9 0x5563e080a71af2 0xd3c232804106fd 0x3cc24a87ce8667) (w 0xa841a283570182 0x2e943e240c1807e 0x296c060846501d2 0x295419980c18542))) (q (q (w 0x131c213844302aa 0x1c26a84cf09b2 0x55600287c103ea 0x19d422d8dc31455) (w 0x16002800709b2 0x11140fa84d9018d 0x31e213800702aa 0x30435885a50739)) (q (w 0x31c3e084271836 0x11140128005017a 0x133c26c842702aa 0x4bc0fa800709aa) (w 0x7d400384d9084e 0x2f64fd8798800b 0x67c16e8215037d 0x5f40e780710d8a)))) (q (q (q (w 0x1f643dd87cd0f86 0x30606d80cd0542 0x109c05d8449064a 0x1f145f687c2818f) (w 0x2f4063812f8542 0x2ec06b80cd01b6 0x7d400384d9000a 0x145f988b4800b)) (q (w 0x3742063c1f50542 0x29a417b80eb026e 0x35c05e80c081d7 0x109c05d8449064a) (w 0x1184024831101d6 0x109c22483b5116a 0x2f600380bb1196 0x2f41ba81450181))) (q (q (w 0x31c05d8449064a 0x7d41508427000a 0xbdc09e8dd0817b 0x1184188812f14d2) (w 0x3061da8007084e 0x1ec433885e50db5 0x8845b682dd1666 0x24143d689ad05da)) (q (w 0x20c361825d0d8a 0x1e8c3cd87b50036 0xc7c060814b06ea 0x36c4658449091a) (w 0x31c05d80d7019a 0x3a40fa82a1017a 0x142308345116a 0x1a002c007084e))))) (q (q (q (q (w 0x32b205ec00514a2 0x3063108c2b0ba6 0x142417685ed0cf9 0x68441080230512) (w 0x4dc48a86c1199e 0x143fe881706e6 0x1114230804901d2 0x22d42138449014a)) (q (w 0x29c4858007017a 0x31c5d2881a818f 0x3a405387fd1216 0x109c45a84490176) (w 0x1aa2063c005017a 0x110c36e40eb8d82 0x209c2af8468825f 0xc7c40f80831072))) (q (q (w 0x3a41a286c31046 0x1184075890b116a 0x31c05387fd084e 0x37040038005017a) (w 0xd4c09788cb103e 0x3a448586c31046 0xdcc45a8049068a 0x1ff4213846101d6)) (q (w 0x2f40638005014e 0x2f60f58270800b 0xc32063cc2b0f9d 0x2a7400340eb957e) (w 0x7ac013826a825f 0x4de166865904ee 0x2fc06286a71bc9 0x4da0aac449088a)))) (q (q (q (w 0x18dc2218de50dca 0x12451083df02aa 0x4de21387c108c2 0xa9c05f80c5194d) (w 0x4dc4668447186a 0x11845108049041e 0x18dc45987c1116a 0x1400380a7084e)) (q (w 0x151c35e4137825e 0x22d40748bf082ab 0x7d614d812f084e 0x12447786b1040d) (w 0x112423080bf018a 0x1c21387c1116a 0x55a103c12f000a 0x2d1c47782c904ae))) (q (q (w 0x36bc17b82f50c7a 0xed418784271ba2 0xc941938ae50092 0xb2c5a34157869a) (w 0x12410ac30f027a 0x109c230800702ae 0x55e002812f116a 0x9d2135c5c10d85)) (q (w 0x1bac164825702e6 0x5141a18b4711de 0xc3c00280a702ae 0xc9c45a80490886) (w 0x11840038ccb064a 0x7d409b812f084e 0x353c49b867e82af 0xb240a28b46854f)))))) (q (q (q (q (q (w 0xc3c6bc8731054e 0x1b1418242a7876a 0x123c3d48dd105da 0xd4c15343058536) (w 0xc1c13942a78092 0xcce33c867f0be2 0xc141538ce707be 0x110c1878ae5042a)) (q (w 0x55c02480e9076a 0x1c21388b508c2 0x7d409b812f000a 0x19fc1838b46826f) (w 0xa9c67383df028a 0x123c1da830f15ca 0x12020abc0490936 0xef46d585f10276))) (q (q (w 0x11141908ccb18ba 0x118402487b9017e 0xb4209dc427088e 0x46c09d81050282) (w 0x3a45d284610092 0x1f040978007116a 0x109c22380bb0536 0x5ca09bc005026e)) (q (w 0x4ee13a827303d2 0x1cbc1a182570dd6 0x109c6658327064a 0x81c0ab8443091e) (w 0x11843ff80070932 0x109c404812f116a 0x55e0538137000a 0x13bc3dc863f0235)))) (q (q (q (w 0x20240ab8445088e 0x1243ff8005000e 0x4dc45a842708c2 0xdf2002c12f014e) (w 0x149444a40078762 0x15cc2b8818f0342 0x1f44264887e825f 0x4bc1474137800a)) (q (w 0x1440788b501d2 0x1874451412f814e 0x15c409b8679025e 0x109c2ba85f904a6) (w 0x1448880050ae6 0x97441b4005814e 0x1f7c4c487f6814f 0x174c299412f82b2))) (q (q (w 0x66c16d873e826f 0x22ac30e86530516 0x2e6453c415784ba 0x7d61808b3283d3) (w 0x66c14583010469 0x55c30b827d05b6 0xe9c2e8420784ba 0x8563078691087a)) (q (w 0x4bc22d82070d75 0x7cc48d4207800a 0x8d630e828b037e 0xa9e44284c90fad) (w 0xb4605d81751495 0x68427c86a30429 0x2f740538697149e 0xaa4531891b160a))))) (q (q (q (q (w 0x26640bd82d10c9a 0x306c15386171312 0x1422d843f04ba 0x81c35d84bf0176) (w 0x1405d812f153a 0x81e509882e814f 0x85605d80051902 0xa9e3ba814b0035)) (q (w 0x85430b85bb1495 0x29e33a80a70176 0x29c10ac9e9103d 0xaa60a5881e814f) (w 0x294c145830102e9 0x9f40bd82db0336 0x140ab86171312 0x2cec3d9415784ba))) (q (q (w 0x183c05b831a860b 0xa6414581a109f2 0xb443268a631236 0x185c4c4899902f6) (w 0x97460d8157060a 0x42205bc0bb000a 0x29c05b80bb03d2 0x55e00280bb025e)) (q (w 0x2dc0ab82a90f3d 0x1405d812f014e 0x141038108814f 0x1459d40b781ae) (w 0x2de05b80050f66 0x128c3e18a690ebd 0xa2c07980f70602 0xb6c0bd819b14a6)))) (q (q (q (w 0x24645a4812f1312 0x1430b825d01ae 0x3dc1534157816e 0x55c4c4817b01e6) (w 0x52c61e41e9816e 0x6c1d483a1074a 0x2bc07b80db040f 0x2bfa0f4c15703d2)) (q (w 0x7a40ec81dd0606 0x76633a80b70c2e 0x292c06d80cd040d 0x764147815b033e) (w 0x2dc30b825d0cea 0xc6c30741d982ae 0x3cc07b864d063a 0x26240bd825d02ea))) (q (q (w 0x4be002812f0c2e 0x36c08082350ebd 0x40613c80af04ba 0x26743af81771235) (w 0x97414581010b7e 0x1d6a080c0af0c2e 0x36c0f4c01b13f6 0x4040cd80af05ba)) (q (w 0x55c0ec80a7025e 0x31ac0f44101816e 0x16fc3af831d0636 0x4bc057825d0202) (w 0x29c05b815703b2 0x2cac53582ea8203 0x4040ea81dd0ff6 0x7640ab80b701ee))))))) (q (q (q (q (q (q (w 0x9f416e89ea8203 0xa3c0cf81e8825f 0x4bc16e80cd01b6 0x185c529828f02b6) (w 0x1d7a0eac25d0b4e 0x13e436f81df0166 0x16fc4ce81cf02ee 0x56c0cf812f03aa)) (q (w 0x12542d38a53051e 0x185c0ab81d90202 0x29e12e80a7016e 0x712059c69311b9) (w 0x185c5e840b799c2 0x29e05382148203 0x20a20abc1791341 0x14053829d052a))) (q (q (w 0x2894192898a814f 0x5143eb41cf8b02 0x77a0ecc88503ab 0x26840ef41dd8b3e) (w 0x84c16e825f147a 0x21320f4c1c3038e 0x5343c74207939e 0x97e0a287cc8427)) (q (w 0xb6c141427990f6 0x24740f4429981ae 0xbd445941e982fa 0xb462c38cec8553) (w 0x1772175cbff0889 0x1422181c5e107b6 0x9b62fc844904da 0x18041f984a9016d)))) (q (q (q (w 0x684601815504c6 0x3ae17a80ea816f 0x5565ea844304e5 0xe341c883e906e1) (w 0xe5e0748a3486eb 0x2f521d8c5cb06d9 0x9c54444698b0e 0x11fe192898e804f)) (q (w 0x1f2a24ac00503b1 0x129644484a394d2 0x12640a288cd0fb5 0x2d643ea44a5894a) (w 0xb3425244a9828a 0x13761f2884c894b 0x1372252c4a5014d 0xb3443d8883039e))) (q (q (w 0x73e34b8611014e 0x126434b84a9014d 0x73e0e7825f039e 0x1292254cc131099) (w 0xc620e7c495039e 0x272444344a5941e 0x125465c81cf09bb 0x13c62d886ce839f)) (q (w 0x163a27ec3f50711 0x2eb46f4451d9a62 0x169615288fa8ae7 0x1f3a0e7c495039e) (w 0x13243ea45a7828a 0x11fe166847e8b77 0x307413185790c01 0x170625c870e8af3))))) (q (q (q (q (w 0x138a2e9c2f716d9 0x1bb444445e59236 0x179e24a81cf0d26 0x2134457810110f9) (w 0x185c14e842707ca 0x1f3a14ec5e7092a 0xf943e28b910202 0x51415284270c2e)) (q (w 0xa72080c29d092a 0x73c34981011362 0x169424a4101892a 0x18d417541018202) (w 0x73e19284f304da 0x19ba136c4c90f9d 0x15fc3c3429d92c6 0xbae24684430ce6))) (q (q (w 0x125623180e905b1 0x318a2d2c5f11401 0x109c1f3895d069e 0x17d429145e7864a) (w 0x1a8e0b585068c7f 0x1aa600b815d1699 0x191434483f71515 0x109c4ae881e8d77)) (q (w 0x318441046bd869a 0x1b0e15d82768d83 0x1f921dec30f0779 0x315c3c146db85a6) (w 0x155431446dd84ee 0x94c52f89a48dcf 0x7e60fc81888de3 0x145628888d70a29)))) (q (q (q (w 0x285a37dc5cd0a65 0x4dc29a42198432 0x1c3e246847a826f 0x1bea155c59b0555) (w 0x67630c81df033a 0x77a37dc33712bd 0x188465447138b36 0x1ca634c86308e3f)) (q (w 0x1cae394855b040d 0xb9c396c5c916d1 0x1a6462d472f92c6 0x1cee2f18b688e73) (w 0x1cac442872b03a9 0x6b412b82748e57 0x142419682c9057a 0x257402484f302d6))) (q (q (w 0x22d40b58277084e 0x30a451941ad898e 0x1a642ca85fb0bfa 0x18a62a786290a9e) (w 0x144e61281f10a25 0x1cf632384b10ce1 0x232a39dc59b0e75 0x1cec556473f891a)) (q (w 0x34943f688930c8a 0x226a3a1c699084e 0x2df23a2c8931a0e 0x1cec64587ef097e) (w 0x150c30b8b250bc6 0x10f23a6c6990c62 0x5c0ae860f090e 0x1a642f1873b1916)))))) (q (q (q (q (q (w 0x1eaa0aec6450c2e 0x12c4354443d98c2 0x19ac246843d0e5e 0x1d14322874d02ba) (w 0x13e430b87430186 0x116c34c86310a86 0xbc449b443d887e 0x1f3a2f1c67d0cf2)) (q (w 0x1aa62638145115e 0x18c42a18427087a 0x574467443d8d32 0x1af4360882d091a) (w 0x150c27c843d1046 0x193c22d843f0c62 0x25f20aec6990e56 0x73c43e443d924e))) (q (q (w 0x1a6421387290a86 0x191421e46bd90f6 0x1b0615d87a0887b 0x207c0ae86bd0e55) (w 0x153c318415d82ba 0x18a40ae46bd8d32 0x73c406415d8d32 0x1a6421386310a86)) (q (w 0x1af440541cf8ffa 0x576395815d039e 0x109c65f8ce318c5 0x5740ec41cf864a) (w 0x18a629d8b7a82bb 0x257464b804b12d1 0x19ba318c7c10476 0x16c42ef46bd9b12)))) (q (q (q (w 0x18c611d86310806 0x1eaa394c5cd16d1 0x17444d7472b8296 0x26410b824e8e77) (w 0x5d4374424f8142 0x1ba65118bed0ebe 0x1a4c3a1c9b11111 0x22740d688968e8b)) (q (w 0x6b64298cab111e 0x1d360a28cab0f89 0x5ac26385a504e9 0x6b40a2874d0f9e) (w 0x34ec64c41ad84be 0xcac0c98585092a 0x16ac284896915b6 0x32ac14f887d09e6))) (q (q (w 0x20d443f823b02d6 0x6b4441884d10f6 0x316c0ae84270e8a 0x216414f86e8835b) (w 0x9d606186930f6e 0x118a2d2c9d11105 0x13c208dc4270236 0xaf42f686790b66)) (q (w 0x123c3d085090592 0x5ac5718443092e 0x46a278c7c1098e 0x18c44ae8357028a) (w 0x2fc0628427098e 0xa7c24a887c8237 0x1bb442684271956 0x9d413c85a50236))))) (q (q (q (q (w 0x46e62d815d035a 0x1e74401829f0245 0x46e08d88090296 0x273a091c64903b9) (w 0x180c61241ad981a 0xbd43f241dd8cd6 0xd5e25f867e84eb 0x6b60d68c0d1099)) (q (w 0x46a24ac0490dfd 0x2f4a08dc215035a 0x18c65c481ad8b52 0x73a374cb7d0b4d) (w 0x73e3e088931146 0x1b0619286c10879 0x18c40e7825f084e 0x73e4e886e90816))) (q (q (w 0x135c30881ad1915 0x73c2dd840b097e 0x135e44481cf939a 0x27b421386c110f5) (w 0x19ca2ddc4d7039e 0x48e4b1866f0246 0x6560318195036d 0x2e3c111873f1665)) (q (w 0xd3423084bf1916 0x184432287eb10fa 0x1aec39d4631884e 0xace15982e88d83) (w 0x2c9443d859f1235 0x2eec2e78963087a 0x22bc25f8c8b171e 0x191421387eb10fa)))) (q (q (q (w 0x18c406187a90c22 0x10f60e785bb09ae 0x73e21e81cf1011 0x10f62138d2504bd) (w 0x109c35444d793da 0x27b443d44d789ae 0x21f437688ae8b77 0x73c26b85bb0c63)) (q (w 0x19ca26bc4271a4a 0x16ee4b181df0b46 0x1ee2278c4f118c1 0x123c1f3839d19c6) (w 0x223468d8443092e 0xbaa278c7c109e2 0x109c4be87a10576 0x1694278887b064a))) (q (q (w 0xbae0e784d713da 0xe743dc834f12b9 0x346c24b848f07ce 0x8ec54887c1084e) (w 0xbac2d2863109e3 0xbae26b81cf084e 0x20242f389ed1015 0x135e40887ff101e)) (q (w 0x135c4068b911011 0x73e21381cf05d6 0x10f2175c23b196d 0x1f3c17585a91712) (w 0xbae2138b91028a 0x17742bf89a31701 0xbac43d823b084e 0x118221ec4271a4a))))))))) (q (q (q (q (q (q (q (q (w 0x16a429883450dda 0x184c29e84f7087a 0x34943a282eb10f6 0x109c1758631084e) (w 0x27543e542eb8e8a 0x2b7c6bc863d087b 0x1f04327842712fa 0x13c41f3816b10fe)) (q (w 0x78461244d78186 0x1774203857f1526 0x1f04327823b17a6 0x140429843e787ce) (w 0x109c1f385018b52 0x140464a43e789ee 0x184c29e84f707ce 0x21ec21388af10fa))) (q (q (w 0x13c426b86ed09e2 0x73c3a285a505d6 0xbae4e68808839f 0x57408d8215039e) (w 0x37a20aec1d50237 0x34420e7c2f3182e 0x2241e943e78b5a 0x167419b84b9083a)) (q (w 0x46c0ae888489af 0x13c60b1827082bb 0xc32280c0d51335 0x18c0db453d85ee) (w 0x18c626f8c768bcf 0x335a073c25d01cd 0xa6c36246a984ba 0x1ba614d8c6e8d8b)))) (q (q (q (w 0x2b8239dc29b193d 0xc3c5b8473f83ce 0x1d3630e8bdc8e8b 0x32c2237c62308dd) (w 0x1f04477474f8f82 0x1d4e1888c968ea3 0x1cba15fc675057d 0xa54329472f8d2a)) (q (w 0xb462b782d08ca7 0xf9a3aac56f1a3d 0x92c04d43e78ae2 0x4be0e4812e8137) (w 0x2da040c0810b81 0xc446d540b78a8e 0x1706571897e8497 0x12dc13e860d08a5))) (q (q (w 0x33523adc2e501ca 0x106404d477785ae 0x92e571824a8137 0x14c23c2c3251889) (w 0x5143cc478987d2 0x24643cbc14b0f1f 0x46e08d891913ea 0x19bc33986490e25)) (q (w 0x13642e9471392c6 0x17ec30382928ba7 0x1f8e48c83048fa7 0x1fc62d885ab0ea5) (w 0xd6a3fbcaab11d9 0x1d408347f99a1a 0x57408d87e28ffb 0x57634c8bb28237))))) (q (q (q (q (w 0x13d2080c1010235 0x18a208dcb131236 0xc623f1c4f7184e 0x14080436586ca) (w 0x13d4155891a8203 0x57c53d42ab8d2a 0xa6c36f42ab8556 0xa4c176867e8dbf)) (q (w 0x14d448b860b0b52 0x2574231834501d2 0x1d423ffc4c70c42 0x131c4ae84630092) (w 0x1fec2e18a409017 0x6723fdc15b02be 0x246c60e860b04c6 0x88c060419d8342))) (q (q (w 0x1b760b586dc8183 0x23ca407c04302a5 0x1162068c0d1086a 0x20ec4644811806e) (w 0x1fc462048178c8a 0x22223f8c4c708ce 0xbd428f481b8d2a 0x11941ee87528a3f)) (q (w 0x1d4e2fb8257056e 0x208627b853f1291 0x70466181fd0319 0x7460e887108383) (w 0x1c4625684b30c81 0x26ca39fc73f0a0d 0x26a2411c4f702fe 0xbb42d489170c02)))) (q (q (q (w 0x1ffc2f788bb0cf2 0x337a3ffc621098e 0x95c05640c18182 0x10b463a8734904b) (w 0x2fe2414c463126a 0x9ca415c2bb0616 0x182c60e482f84aa 0xd142d482ed0a72)) (q (w 0x118c2338c411176 0x102c69f48338c42 0x20e603286a6906f 0x231a14ec4b70539) (w 0x12dc47984591086 0x18d458d8cf09077 0x18d457d86030c0e 0x5400c83169083))) (q (q (w 0xcf619f833d0756 0x1ffa421c1a50e25 0x69409148458342 0x210e0ad88429103) (w 0x1182422c5471089 0x1daa188c3110626 0x119c620893507be 0x118c10788ba8627)) (q (w 0x21023b5c3131882 0x210e25b866f1086 0xa72446c9310f95 0x191425b88170e52) (w 0x225e39789128e53 0x22763d487eb0e51 0x227e13881630df9 0x10b43b5849508c1)))))) (q (q (q (q (q (w 0x32224ac7c1099e 0x1afe3e086a10d7e 0x9c23f8c6ff0fe1 0x18c4bb48a78bee) (w 0x10bc231434f869e 0x52c45ac6bf0dfe 0x29640a284c7069e 0xa6c5db48bd8476)) (q (w 0x18f45ba48c781ee 0xc1c203867d1176 0x9d418648cb9056 0x24c43e142759b8a) (w 0x3a407b8175119f 0xa6c13982531806 0x2346514846082eb 0x9cc36d85f10a3d))) (q (q (w 0xb2c01f81751012 0x21fc44488830eea 0x37406c87c10f52 0x49a0bac0bb019e) (w 0x3cc13d4035806a 0x3a4446427b8536 0x115c5028bb48a3f 0xa244918cc50182)) (q (w 0x12dc0d0829b1806 0x18d416488ca8183 0x136417b89d5061a 0x304404823b0f96) (w 0x21fc3e087a9096e 0x27cc444851f1106 0x1d7a060c1750d3a 0x24c43e2475f919e)))) (q (q (q (w 0x3dc3af8cdd10b2 0xfec02f475f81d2 0x12dc5e4883a80bf 0x30434e884d13ea) (w 0x17c29c40c182ea 0x234433f405f86d2 0x3743ba41759176 0x30440f43fb819e)) (q (w 0x94650282508183 0x2dc135807b0219 0x27dc4a140b78536 0x15fc446c16b04d7) (w 0x232e5a7866b10f6 0x1b743d080bb14f9 0x332c4dd8cba919f 0x95c0128323092a))) (q (q (w 0x250c3d082770bee 0x21ea24ac7c102d6 0x1a8e2bf85950d46 0xf2c03681d70115) (w 0x41c2198775022e 0x2ebc096812908b2 0x1ea406c8bbf01a2 0x9da045c2bb0596)) (q (w 0x23460b587a113de 0x2ad246bc80910f6 0x58433882770c0a 0x165429d86290fc6) (w 0x1d4a045c08b11ae 0x95c01289bb0ea2 0x1e8424a82770bee 0x21fc43d816b1286))))) (q (q (q (q (w 0x1e242f448dd9012 0x13dc2ca853b0a26 0xb2c09e85c511ba 0x12b425987a9187a) (w 0x116c05b808b096e 0x18843f585d50a36 0x207c06088890a3e 0x122c01a88188117)) (q (w 0x4a406884590212 0xb2c3d480d9096e 0x1f2a01ac7eb0576 0x202411d80350a7a) (w 0x220c605829f0a96 0x22c40f888902ba 0x125437f8752806b 0x9dc01289d51376))) (q (q (w 0x5ac3d085f10bee 0xd442e408b9286 0x56c44040b78202 0x1e6425b866f1082) (w 0x36441d40c1898e 0x4a60a2814b0f32 0x22f452c80430fe1 0x9dc0dc81b304ae)) (q (w 0x57611d814504e2 0xce42a88be71751 0x95c197448b8b2a 0x10cc228449584ee) (w 0x206436f4513895a 0x10cc2898817172e 0xfc41b6453d895a 0x57c3fd85390a8a)))) (q (q (q (w 0x1f8a0adc01302b6 0x183a0afc5950a76 0xad430745458866 0x2fec40b84f905d2) (w 0x13d427184ad0866 0x7cc2f542b58c8a 0xa7415a41f38b36 0x26bc25685c90cde)) (q (w 0x7ca15ac64509c6 0x1814465454b87d6 0xc7c3c345c5919e 0x18142bf84570bd3) (w 0x171415d866f0ce6 0x11ea2e2c6dd0176 0x115a23dc4570176 0xad236fc5171a52))) (q (q (w 0x1fac3a9c61d1236 0x2da42a5894e8f13 0xb722a5c5c70c3a 0x1cb658987eb0e5a) (w 0x1fac58985c716d1 0x2cc458384ad187a 0x116c3c4472d8e5a 0x27d23c4c0e1102e)) (q (w 0x22243c487e3896e 0x12b42598c3c8f13 0xeae1d5831a8fe3 0x2b6c1918cfd1585) (w 0x13cc0b58c111286 0x1fee61f868a8647 0xd62396c72d103d 0x22bc3b4819315ba))))))) (q (q (q (q (q (q (w 0xcbc3528a6718ce 0x9dc2fb80a9004a 0x15fc47682bb1286 0x30445cf8adb076e) (w 0x19d4080816b1a72 0x9e42ea82eb09e6 0x19bc25b87ac8153 0x20344a182bb0596)) (q (w 0x7342a588ec865f 0x31ac28384330afe 0xcbc0b582530bea 0x191427c880d0fde) (w 0x166c5b441cd9662 0x1ab2197c2bb11da 0x95c0128b111376 0x1e8413b85f704aa))) (q (q (w 0x152e0b58acf1286 0xc44197830d05d6 0x170c0ad84bf05da 0x73430c8b9b09ea) (w 0x2a4322867508b6 0x222c394872a82b7 0x2a40ad887b0fda 0x56e0a587988153)) (q (w 0x5140e6c7bf118a 0x2a6054872d0623 0x17dc21685b50645 0xc8a197c8af18ce) (w 0xc8e267839d1876 0x1ef445785ef13a9 0xcbc4e744cf9006 0x26c45dc84c7099e)))) (q (q (q (w 0x1e62267c5d50c9e 0x22c15d81451086 0x131c57185d50b4e 0x133c4d889cd0296) (w 0x152c186408b8152 0xcbc63382cb0cee 0x2dc25b887d0f52 0x202442685c51112)) (q (w 0x1754327808b106a 0x22e13c82670152 0x23144fa40a98622 0x22c0548279903e) (w 0x41c21a8b628117 0x15fc13540a988a6 0x5ac33788c90576 0x3374054426b8c8a))) (q (q (w 0xc4666e818a8153 0x1f6c3cc84b704d5 0x9ae4e6814b028a 0x1d4a267c54509c5) (w 0x97426744f58fbe 0x246c27c86450c3a 0x13d40a287bb0236 0x179208dc45b102e)) (q (w 0x1efc3dd861d1626 0x116c08d84ad028a 0x41a08dc26b1362 0x36425b80d10ebe) (w 0x514616879900fe 0x9ae33a83730296 0x1e7a267ca591169 0x9ac08d43118622))))) (q (q (q (q (w 0x1fca045c25f0116 0x37c12e851f052e 0x1f8c2e282788237 0x22e045880910f6) (w 0xbb4074818f0fa5 0x200c33e88c116f2 0x116c46c89bf101a 0x6bc453426b8c6a)) (q (w 0xdfc2668b79115e 0x116c44d8859069a 0x9e620c8780835f 0x48a122c2450f01) (w 0x17ac17482450f76 0x16a40a6827903e6 0x6bc26381450cf2 0xc7c19c833d04d6))) (q (q (w 0x193c133815f08f6 0x16545fd84fb0baa 0x191c32486350c0a 0x57e47a82bb169e) (w 0x2fec416814b1b31 0x18d44ea87be835f 0x7ce0af81af169e 0x7cc46289d502b5)) (q (w 0x2d3c31a815f035e 0x5140a58b0282b7 0x4fa0adc08b02b6 0x56c04585d50fc6) (w 0x4fc21e8888827f 0x22c5a7863502b6 0x1d42045c15b0fc6 0xadc01289bb0266)))) (q (q (q (w 0x9dc2fb89a504ae 0x4fe3d0816b1286 0x20f4447854b104d 0x23143cc415b8476) (w 0x4a6045812882bf 0x22ba0d7c4251945 0x91650081f38bde 0x1c5a135c08b13a1)) (q (w 0x23242bf85dd0b52 0xbb4581823b0fb6 0x52c0a2823b061a 0x35142ef42798576) (w 0x9d2174c5ab14ba 0x8ec3e0834f117a 0x1f3c41087c484eb 0x1c0c3b382e904ea))) (q (q (w 0x193c0ae816102c6 0x2b9454884fb0202 0x4a413c82f5098e 0x5143de823b061a) (w 0x5143df82bb04d6 0x5760a2814b02be 0x1f6a0afc20f03a1 0x52c581866f0c8a)) (q (w 0x1f3a13ac15d028a 0x51435e85ab0182 0x52c581814b098e 0x5741358275028a) (w 0x4a64f980c18252 0x15fc2ee85a916d1 0x8ec3f588c9102e 0x202404588831112)))))) (q (q (q (q (q (w 0x57606087e30182 0x18142b583390dbd 0x15fc33581dd0c06 0x776312851b14ba) (w 0x233c446860515e1 0xd40ee887c84d7 0xb9c40f826b10f6 0xaec09487a9118a)) (q (w 0x220c11d815d0cea 0x57606088090116 0x5720eec03510f9 0x19ba0aec0c10fc6) (w 0x57444486450fc6 0x29740ee426b8182 0x8ec13586750afe 0x30413388091106))) (q (q (w 0x37c386408b8116 0x19cc045881e83bb 0x4a43d484b7118a 0x542045c15d0182) (w 0x4b2060c4b701ca 0x12aa094cab7163e 0x6bc054415d994a 0x47c13b40a988a6)) (q (w 0x12543d041218242 0x250a0d7c16b1286 0xca4542426b84aa 0x314c5d5427580ca) (w 0xd4c4694279896e 0x10c26742e98b5a 0x5ac6ea89690372 0xb9425b8128887b)))) (q (q (q (w 0x10f440e87bf0f32 0xdcc3ed8ae51622 0x13bc3ae814d0822 0x5743828731028a) (w 0x1f044e681010c9e 0x22c34a85d50296 0x104634a89b08253 0x1dc40d986f7101d)) (q (w 0x17042de81671a6e 0x2ac0b68db088f7 0x13cc29085f90366 0xc24183813f08f6) (w 0xbd423184610092 0x4fe18887a28157 0x18f449080ab1929 0x4a4216841115ca))) (q (q (w 0x17543e089cd0116 0x4a657188a28157 0x59c2f684f30b81 0x2b7c1da850502db) (w 0x5b428543118776 0x13bc1d983af0a0a 0x273405584110622 0x22c34a81290baa)) (q (w 0x31a421e881c8157 0x1efa0b6c393068e 0x5b421e813f1232 0x1d1c3a487631622) (w 0x193c277848d0956 0x4a42ea89cd0202 0x51457283990726 0x52c04586951362))))) (q (q (q (q (w 0x239c4ae413f8156 0x26c409f83d707b6 0x2ae04586950156 0x214c0b5839b0f41) (w 0x2a415d882702b6 0x1fd406c82790182 0x6ca09fc6450f62 0xab40a985f909fe)) (q (w 0x1da43b886f90dee 0x118c024834d06b6 0x56e2c2820f08c2 0x5b63cd80a90f45) (w 0x54640e87bf02a2 0x34fc186815b035e 0x4fc11d882b17a6 0x11e423084630092))) (q (q (w 0x404327815d085a 0x51432286750f82 0x209a0adc4ef091a 0xab63c387b10182) (w 0x56c1dd83b51a7e 0x5b20adcc1909de 0x2ec3c1416d84f2 0xaec338816d0afe)) (q (w 0x5ac0dc8043035e 0x54411d8101132a 0x2c0c0a8c6450202 0x56c4e8840b028a) (w 0x2ac04586250d3a 0xab20b6c9cd0296 0x5b420483b3075e 0x1a740a589cd02b6)))) (q (q (q (w 0x56e04586250156 0x36463480a910a5 0x4fe3d887f5027e 0x9d4230842f0d61) (w 0x2f4c0a883df069e 0x1234255874b027e 0x404327814509de 0x4fe1cc83930f82)) (q (w 0x11843d88425177d 0x56c09f83d70806 0x18940a580ab0d3a 0x1332055c9cd0116) (w 0x9aa09fc45b0d2a 0x26546468755062a 0x3043df41519a7e 0x1cc43ea81510f32))) (q (q (w 0x132426084c50f82 0x4fc60c86250d3a 0x273404580ab0296 0x1f542c18d3e8183) (w 0x2ac09f84c90182 0x2ac275808b139a 0x36413c40ab84be 0x2f2c66e85148183)) (q (w 0x83c2de41518672 0x17bc45d815b8cf2 0x9ae06c845882db 0x145c28c84f70ad5) (w 0x6e418f857f02c2 0x8f40338a430bc2 0x1174189427586e6 0xe0c6348065069a)))))))) (q (q (q (q (q (q (w 0x22ec2f78679041e 0xab62128457063e 0x18a2054c0d90151 0x65c233431182c2) (w 0xc4e457834d0be6 0x1a8218ac0d90f31 0xe04010842f00c6 0xd1c65f874108c2)) (q (w 0x6a0aec15d0956 0xcfc05187ff034e 0x13dc22e85111016 0x1edc3d6876b0a76) (w 0x1f6a00dc34d0f82 0xab606c8695055a 0x28c57b81a70ffd 0x13dc314880b0a22))) (q (q (w 0xab43ed87cf0a76 0xe0c1a680650036 0x13bc0ae83b506fa 0x52c0a281010c9e) (w 0x2ac2ca89cd0f82 0x28e04586950252 0xde43d683110371 0x2b5c07742ad869a)) (q (w 0x119c2f9842f02da 0x2b9458882ad08c2 0xab63b781290f6e 0x6e40b086290f9d) (w 0xde43ed8ae51622 0xc460948595069a 0xc7c671883906fd 0x1184212842f08ae)))) (q (q (q (w 0x1b3415680d90622 0x101439887090e6a 0x52c0a280a307fe 0x2ac2ca89cd0f82) (w 0x28e04586950252 0x19418481650371 0x1edc00d867d0b82 0x11841cc814b028a)) (q (w 0x245200dc42d115e 0x6cc0b086291232 0x37143b886f702a6 0xbd418484cf0b7a) (w 0x6c33e86790b82 0x16540a581450202 0x118c02488af0732 0x6e31e842d08c2))) (q (q (w 0x51405580a30fb6 0x1960458695139a 0x1cc438486cd0559 0x1edc1ea84050036) (w 0x123425b871109de 0x1f040a5814500ca 0x4a40558595139a 0x5143e2808b0d2a)) (q (w 0x1cc04d80148037 0xc740c4877f11d6 0x37c06e80d90c12 0x379c24585130a22) (w 0x6c19c8bcf0aa2 0x5340a580ab0b2a 0xbf200dc1450faa 0x1d5c38a8de30396))))) (q (q (q (q (w 0x22bc1ad87690ee2 0xc341cc842d041e 0x12341dd882b02ba 0x102c65b84ef1a7e) (w 0x52c0a281010c9e 0x1f12032c23b0f82 0x1e6404dc0d91792 0x1940a581450147)) (q (w 0x175434e86750c8a 0x6c385808b0c4a 0x2c0c05584fb139a 0x309200dc14b028a) (w 0x186417382e50ad6 0xbb43488bab0bfa 0x20ac18685a90afe 0x1f5411d8bd31a7e))) (q (q (w 0xdcc3cc84b70f7a 0x4fc34e8645097e 0x5140a5801b09d6 0x6e04586250156) (w 0x6c3cc84b70145 0x6e0a581450156 0x1eec3ed861d0569 0xc0425b871280cb)) (q (w 0x1a543dd80650f32 0x99c0a2814b0fb6 0x1a540e6406588b6 0x19603281450fb6) (w 0x3ba051c8450f9d 0x11c21786f50d5e 0x2de4457831308ce 0x1940a280a3069a)))) (q (q (q (w 0x1e62023c01b0356 0x1963e287bb0152 0x5140a58799096e 0x42a054c0470147) (w 0x20a2055c4591032 0xd1c41440ef803a 0x4fe14d801a8253 0x4143e180e901dd)) (q (w 0x1f3c03e8c2304f6 0x1f0461687d10f9a 0x31a41a68347027e 0x102c277848d0036) (w 0x5140a587d5062a 0x31a051c0a30152 0x3646348345069a 0x102c277848d0f32))) (q (q (w 0x52c02381450faa 0xe42023c0a30036 0x2a619c80830ab2 0x12dc27787a307fa) (w 0x105c32040c7891a 0xce4054841d0a26 0x192077c7a30efe 0x11c0a2814b018e)) (q (w 0x2252023c01b0146 0x3652032c57118ce 0x2cfa051c56f0ae2 0x319c5338707041a) (w 0x840cc406580ca 0x3342010c38106fa 0x192063c0210e3a 0x2e6c3e7834d1a92)))))) (q (q (q (q (w 0x19632285d50d2a 0x270a09fc2a10eb5 0x1d3412085cf044a 0x30403e82e712c6) (w 0x1eec0328c2d0f32 0x19141b987c10f9a 0x131426384bf0296 0x19627584c90982)) (q (w 0x54e19f817f058d 0x1f408280f30f86 0x364616829b1846 0x6c032814b0f32) (w 0x116c26680470992 0x182437d4065808e 0x1c4c04787c282bb 0x1dc04f84b701a2))) (q (q (w 0x1e64041824d083e 0x52c3e287bb185a 0x6c26480650d2a 0x164400a4077808e) (w 0xc5c219824100a6 0x41c5df8cdd12c6 0x34404080c108b2 0x1e6404184b701b2)) (q (w 0x52c3e287bb185a 0x12dc04d40538c8a 0x53403b805301de 0x11c264801b0296) (w 0x11c22d84cd00ca 0x11e2ac89488037 0x2f3c19c83650719 0x564029c8230106)))) (q (w 0x57447540659042 0xe341f48371002a 0xce404180a90a26 0x1ba4124818c80ef) (w 0x2ec36140818e76 0x23e3018c9b0ce2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,418877101442646084),(7,119860593524869),(8,9187514494832574906515),(10,119860593524871),(12,119860593524883),(13,1139527811834060887),(16,97926681115946059326627910),(19,3136216737647807332357),(20,6789194545579405975685),(21,12349259909),(23,108314244595845),(24,8154397711225463095432),(25,71335072983970160288530573),(26,76776124638478873618284631),(28,70126110207819738898407560),(35,8449626716386238996644),(41,70126220964851972092272802),(42,13825794191),(44,12349399175),(47,609136323133350497794323972231),(50,8560329707623531749545),(59,626467786062473783474191409321),(64,72846340947951291437473924),(69,9445872493554278801495),(70,563012083211083824),(71,626468994877572400713564594212),(78,8892267487367984693388),(81,16107003984),(83,92914571714612),(84,1031441426616492201),(85,66498779220531406689075332),(89,1148557009912299708),(91,9372085527155850346583),(94,490925348289396781),(96,76473782543651419266187421),(99,144296340892054186415794374466761719857218),(104,139102516387987),(112,1148557005348479072),(113,990909029500035205),(115,117110136447109),(117,69827176136751),(128,16979255381),(138,8080475631340185878675),(141,68916630936332302654636119),(144,51130847756317),(145,77380587539282836839481501),(147,8117549263472565567628),(148,18777495625972224684301243085677051908),(151,57732997103667068974366868),(155,628947897750361596845895303334),(157,88255274419400942389723140),(159,1139527815861182621),(161,10470162529),(168,626467786025566787826425077928),(169,567040919528305288336269967493),(170,37782916742520988477333554),(171,9335097462319832473769),(173,906210496653181138927253831743),(175,38085258972461381533925406),(182,110621398472192531379150926),(184,454892702778163205),(185,10773348923201055662084),(186,609136323133165828765366542398),(192,828761848849604741),(196,810742502202318980),(197,1026937825176912004),(198,1026919682631049348),(202,463910897015136263),(203,10847149439983603220503),(204,11953940565911115702276),(206,77077581330115491655917730),(212,1035923583082487942),(214,131399223476265),(215,250089278182088114108220383238),(224,586853704731351957705168593062),(228,101167217795220),(231,32040297639329678275895302),(232,38085074311363110877102110),(234,16643981409),(236,2031736),(237,103915929854108),(238,14295728309),(239,102266259734690),(242,1148550411634647238),(244,76473118411300978417803400),(247,2951807851952473432101),(249,553999385324347465),(250,77380661434362018496241826),(252,851279296895164548),(255,572019281995890729),(259,1638472),(264,10469769247),(265,125353990062177),(266,1474612),(268,1044962122512343215),(277,16980025440),(282,5172482445883181336213251081650312),(290,4685981958111276752969),(293,15053115172981817532478),(295,72543223797123918272233608),(296,1144046259566682256),(300,360328107061862407),(301,11953940561512800755716),(303,15301640289),(304,125906229469331),(308,1157565308946219104),(309,120960574849181),(310,1035883995898568791),(314,5030631862141673035567899817091089),(316,626473226597592426628607352980),(317,15503532179),(324,104465954029718),(328,1004418729206333606),(332,6789217066326187851933),(334,77380587633854580723564701),(337,1121499673456427156),(339,85771705958532),(340,69827377741871),(341,1148557009375518889),(343,9298239945237286486057),(345,860291444757594268),(347,51682885394454),(348,135254360342726),(351,1148517422325743718),(355,59243416400319521383055493),(360,309519165997544756919495245870),(361,238715522013962260),(364,6789077428895793078366),(365,851279847053607069),(366,1139514621721690274),(372,508963389520404559),(373,1376296),(381,490917101146767368),(385,62129655373872),(386,16644276344),(396,896305396087570564),(397,950348591616016516),(401,6378295564759170625007389554320021742755139936622697429123076),(407,172884047701656327421349510412042202685481),(408,12027736550504854511622),(409,572017632124248084),(410,959379434061930644),(414,1031444175731146949),(416,8412674679794329354372),(417,123314344747336099095494722),(427,122604070223934),(428,13503584177088541343790),(438,963883583378350214),(439,1035941177416278183),(440,1035945575865442438),(442,70126184003803232857030790),(455,1044949476249747601),(458,563000534983155748),(459,680100174420918345),(462,15053020595190753755202),(464,923326993851793540),(466,932334193106534532),(468,986377388634980484),(469,65894242622850078675615876),(472,77077839584549018143350918),(476,563000536124137532),(478,262470492295739760873408970758),(479,1044947826982305928),(483,117112082899092),(496,38387453479846891496267846),(498,136905708085417),(499,279808000370424893023302664236),(509,117107988676704),(521,2271892347914856037619194541916176),(525,37782953708079374922121269),(541,508963388110798895),(559,119860593524766),(564,563012082002927669),(566,122060220711062),(567,999917327125627030),(569,67623992074276),(574,139647641436257),(575,4612140935321771122741),(581,9335137994715606622356),(593,69827377758295),(594,74356280539201229489848452),(595,2150173130585465956269840052797468),(596,828755250235834440),(614,139652338819167),(619,9335083938325132976273),(622,2064508),(625,77380661434359819338956990),(632,270245118056177705),(636,15436906723),(638,7674777890300112265352),(640,990895282651799685),(647,1049447026616762533),(654,277331515939669825596911108140),(655,83021651509335),(659,463924642588180487),(662,136904701436071),(667,9408924972660920205478),(670,77380661434344975596069026),(676,136904701452472),(697,262473513798478917671705632772),(699,1135039063399170220),(700,631419546256333135840313393314),(701,633902378359595187678180262094),(702,1148555905367113890),(709,68726255394893),(711,13429734148748914294828),(713,13429788191944442740780),(722,1966192),(723,15435874401),(733,633901772789696058665725083805),(735,136901815607429),(736,38387896282777701094899756),(744,1080995317645164718),(745,572019281995948063),(749,1148557009375428781),(753,314473646016437503046470615084),(755,328789163828887559),(756,887268506998317097),(768,1071984270166614182),(788,1085497268072390820),(789,1148554810352246968),(792,1148538315932745878),(799,60480052314163),(801,77078356129399228739616796),(806,9408969982265559056532),(809,77076068471913219095765140),(814,1148550411634647206),(822,77078356174455570609537186),(838,1153061708313116862),(839,9298185943824139460677),(848,1751936540138848260),(849,76473450488675817503498281),(850,1769950938648330244),(851,1787965337157812228),(852,15369412741),(853,1751958533056086060),(854,1823994134176776196),(855,3318039),(856,1842008532686258180),(857,4612194980717128228932),(860,1148517422124417159),(861,9445881522749001294014),(863,3099179116718851145732),(864,633902378470275652120437309614),(866,12752068743),(867,3350805),(868,86321663098976),(869,8855464044821544992828),(871,262470492037476332793191841836),(872,3350807),(874,3318043),(875,3350811),(877,2150098844208105591414070947512326),(878,77380587498685011130130452),(881,3219749),(882,3252517),(883,1153058410315161801),(885,3350821),(886,69825431593047),(888,9076626837864524267571),(889,1148557009912430812),(892,1769972931565568044),(893,9335097462319832735945),(894,1783483730447679532),(895,135120634614169604),(896,1819512527466643500),(897,1842030525603495980),(898,14352044320389790793794),(899,14499618272979467206722),(903,633901773564567401644704571412),(909,3219781),(910,3252549),(911,8781695141205238923414),(912,3318085),(914,3187015),(917,125354795368545),(919,9408979020801432109213),(920,14942340130748496445506),(921,1026900988382969956),(922,14610298737421724516418),(923,224307217989731),(924,16980582641),(926,1139540462795194525),(927,2515296119950599907164331102814244),(929,2080894),(930,30225949719762040749342724),(934,9408965508355497230498),(935,2656412220204165152772),(940,954843394345042004),(950,963850593599782998),(953,1035908187637710950),(954,80273342496864),(955,68725181423645),(956,657604719426961424),(957,309519165997544756919897989124),(958,8486470663287348805800),(961,486444288650321940),(962,633901768398830479986183807017),(963,486444289657053225),(964,633901773564495329209474613335),(967,10469777436),(968,131951059410985),(971,1278049),(976,454900949786730537),(988,15089819494550180372486),(992,67),(993,80273342496798),(1001,138001461330070),(1006,138548934582325),(1008,2150098844208105591415719610859524),(1009,139103053717600),(1010,2150098844208105591415721020260358),(1012,42373828161867756138708394333491093526),(1016,1139532216055480416),(1019,9445881522749269713084),(1020,311994441502579288907440308268),(1021,633902378359595160180791853078),(1022,82473305383045),(1023,8560329672983143260247),(1024,9150670547930928717944),(1032,990909029164556421),(1037,1157564208629399648),(1040,1040457422299799716),(1041,8560329707623531487365),(1042,3025504733163744821267),(1047,32989308690452),(1048,1044962122311188646),(1049,69822255232231323395088406),(1051,508966138030923817),(1055,1116979029250982008),(1059,9408668237791386419350),(1081,981902380337037398),(1094,486444289120182313),(1099,77380661434357069687046301),(1102,77380661434351572665237532),(1103,980480549862111492157183737897),(1111,463922444504809545),(1112,463924093772251215),(1113,69827377741886),(1114,232759024621416237632183123972),(1115,563009333223923780),(1116,4612194980716322824228),(1119,1148536116574019782),(1120,463922444504735766),(1121,4685981961960171290686),(1123,1384583),(1126,69827377725500),(1128,8117526714682196795433),(1129,60480052568134),(1130,120960574963893),(1131,68916889244785381210554421),(1133,2271904730338006202848682145497134),(1135,64987179143083960426365063),(1136,454910297179234340),(1137,8707894651363880632489),(1138,1040449725517078678),(1140,7933005284632488460420),(1142,1153061709319864508),(1144,1153058409979388088),(1148,17181909207),(1151,120960709206164),(1152,1148522370933604502),(1155,563012082606874641),(1156,9076843046387410583687),(1157,12415565864),(1158,1841988741812600838),(1159,105015844151461),(1163,1071984270166769830),(1164,16980025501),(1165,140200551743650),(1167,1153060607593250925),(1168,69825498669118),(1169,116010826121366),(1173,46733808001044),(1174,140754603155640),(1177,118207634505758),(1179,314470321470415540720478142508),(1180,14362001437),(1181,110510986133649),(1183,14362091606),(1184,69827377725493),(1185,454896551270432809),(1186,101165137199125),(1187,101165606961285),(1189,45633759518740),(1190,71335072983970151429120038),(1191,9445881522749001547998),(1193,2150190453584585897409895756611588),(1194,76171182117838041390874820),(1196,67627213692964),(1197,101167217803412),(1198,572010484829143110),(1201,1139514621251829917),(1202,125355601207437),(1203,454917442998018089),(1204,454892702644117542),(1206,37783101282028116576215081),(1207,69827377856604),(1208,9335160511064878760114),(1209,436895898602479645),(1210,117656267702335),(1212,68727664943149),(1213,563017031214342189),(1214,454914145604223049),(1220,136901345706132),(1222,68725651431484),(1223,563003285440069692),(1224,454910296977907782),(1225,9482747975546707083364),(1226,508962286787174438),(1227,122407650373614628820762655),(1228,828761849185280148),(1233,108307600261140),(1235,436895898602676292),(1240,17046683745),(1242,68727664902197),(1243,68725651243059),(1244,563000534983155732),(1245,391858250309730311),(1246,1031445275242299525),(1248,1126035161941188755),(1250,136905372770519),(1252,16912449633),(1253,936835043887792261),(1254,11275083816),(1255,13422567496),(1256,16107044961),(1257,46732801359901),(1258,69827176357919),(1259,572025878663045173),(1260,16711999657),(1261,14899929301),(1262,101165137297417),(1263,6494042135699504857224),(1264,110513268007060),(1265,81919790981202),(1266,14227873876),(1267,136905708339381),(1272,118211795779732),(1273,786461),(1274,1278048),(1276,8560194562796909822084),(1277,562997787881611284),(1278,60480052420678),(1279,495452589698629654),(1282,17047216301),(1283,56631426015279),(1284,135254360244371),(1285,14430027923),(1286,60480052568102),(1290,56630419439654),(1292,74357424264358696855150760),(1293,968391030222250120),(1294,101167217918085),(1296,69827377872990),(1297,110513267908741),(1298,563017031214735420),(1299,9076870067985173766183),(1300,9076838540034976899143),(1302,136904701681848),(1304,1040435979876712623),(1305,9445872513900143747260),(1306,463918595878494230),(1307,9076843046387410083975),(1308,117112082825397),(1309,9076870067985376133286),(1314,1040432680938946695),(1315,463918596079820822),(1316,495452589698654246),(1317,9372053976120003051668),(1321,1107986675551035542),(1323,572019281995890736),(1324,26391030702085),(1326,572019282331623472),(1328,508966136420106257),(1329,9408668239440653861014),(1331,463926292795432998),(1332,69827377684511),(1333,140204713124024),(1334,69827377872958),(1335,633902378211998707192077582498),(1336,63777626147688221615734916),(1343,563012082606710825),(1344,564567155771016743521914953876),(1345,563009333827960868),(1346,508960089106317320),(1347,1080994217999302821),(1350,91812442480676),(1351,123314603042287727034376258),(1353,307042076661112988414421516332),(1355,53332421550148),(1357,9445881522747390746814),(1361,1026932878649893029),(1362,74356870952089782995337278),(1363,7674777890300112208007),(1364,1139527817807437981),(1367,69825297080351),(1368,4612194981816908292169),(1369,16912310332),(1373,68725651243067),(1374,9408965508355497582782),(1375,69827176046639),(1377,307042983687519092713074475052),(1380,9408979020803646857378),(1381,9408979023553701462238),(1382,64382089111547529435299997),(1386,8389361723),(1389,59380540940324),(1391,55531578957860),(1394,8523595835),(1396,9408924972111030313161),(1398,990910129817288852),(1402,563009333827764284),(1403,108312969494662),(1404,77078319285482021289967806),(1406,118207567093831),(1407,135252682408099),(1411,1148557009375428796),(1412,609123928839132257366955073572),(1413,2271899778577775274351287710793772),(1414,631424986680919950936589779111),(1415,77078097884011944036024486),(1416,1819512527466668073),(1417,1148557009375109293),(1418,2576128491365168170659189658861612),(1420,116004651442244),(1422,8191322725117680476198),(1425,119688342092277903713206338),(1427,563012082606932016),(1428,77078245480477032680317118),(1430,8523395679379461947524),(1431,8117490733720443977873),(1432,9445881522748665798861),(1433,77380587633858430155210914),(1434,9372081033456257990840),(1435,140204444623080),(1436,277331515718200808123054522372),(1438,56631426162767),(1439,14462814868921438027822),(1440,1121527164670107874),(1442,7859218307238809895077),(1445,572025879736934494),(1449,609136020496080757307890385044),(1450,1107986675349487751),(1451,563012082606833717),(1452,563012082607030325),(1453,135254830145746),(1454,101167217647749),(1455,1139547611097391288),(1456,118210789048486),(1457,7785431311700773118084),(1458,1121531562515046584),(1459,1035950523265114246),(1461,508963389319012425),(1462,572019281996005438),(1463,12349243527),(1465,68915560935102388437680260),(1467,436899747228942367),(1470,463922444504834121),(1471,828748653166469253),(1473,1108003720128938134),(1474,1080995317645303982),(1475,74357424264358696855126184),(1478,120960709206212),(1481,454917444139032612),(1482,1031445275242807497),(1484,101166412439685),(1485,9445881521099398504670),(1486,1040449725517054102),(1489,70126147096801536703266948),(1491,77078097838972647616594086),(1492,1031441426750709908),(1493,9335178530960543547549),(1496,1108003719927685270),(1497,140754200436967),(1502,9482765981703577469109),(1503,139102516822173),(1504,139102651064477),(1505,8892375592454497796232),(1506,8560329692229227577479),(1507,8449545647194900054152),(1508,1031445275242733716),(1509,1031445275242733749),(1510,77380144857966262831538351),(1511,125908377215123),(1513,62129789599785),(1514,68726725247029),(1515,68723033915428),(1516,127008023060627),(1517,120960709206173),(1519,1062977070777794597),(1520,7933032307332180639879),(1522,1108007568822427798),(1524,1107986674544197779),(1525,110513267851399),(1526,13490389127),(1527,16712007864),(1529,12349243415),(1531,130299711848496),(1533,1148557009375502556),(1536,136905372786872),(1538,959367887847833764),(1539,118209849139335),(1540,139652943691981),(1541,2040040),(1542,16711983305),(1543,1139548160517439581),(1544,463926291520200745),(1545,110513268007062),(1550,1040435979876712614),(1552,9408911461862038323398),(1553,11342610567),(1556,71335183677961894706446504),(1558,1179745),(1559,122610379309262),(1564,563000534513369133),(1566,119860593524832),(1569,950360688592978068),(1571,1139548159443050557),(1572,490936345016475718),(1573,572025879535558743),(1574,563003285574426644),(1581,2097401),(1583,9445872508950931800237),(1586,495452590436966473),(1587,495452590638293065),(1603,83022121566304),(1604,4612194984565687156772),(1607,2515298598550835422096582739853378),(1609,122060220457095),(1613,1022438075987951764),(1614,1139547611097530583),(1616,9482747966750479745108),(1623,901257829432699492432431382569),(1627,508967237542551600),(1632,454892702778335252),(1635,135252078354582),(1636,423386199232208969),(1641,68725584339004),(1646,120960574890117),(1648,963883583378350217),(1649,391853304319385607),(1650,454892702644117512),(1652,1108003718182617254),(1653,12349235336),(1655,117110337503365),(1657,549493036447842323),(1658,14429913224),(1659,7342533810797765787782),(1661,1107989974287294630),(1663,1842030525804879918),(1664,2150190453584401461496005454520324),(1665,1472713363241877508),(1667,3800484189480675614761),(1671,12349145109),(1673,4612194981816908029993),(1674,69827377856572),(1676,572010485164728400),(1678,50583374045252),(1680,116004651442196),(1681,62126568210473),(1682,454910297112125460),(1685,563003286044237904),(1686,68723436593188),(1687,572013783632502857),(1690,262463237744567271133242507268),(1692,463926292795170823),(1693,8523726907),(1695,62129655382057),(1696,68726725271643),(1697,68726724976693),(1699,62126568210477),(1702,631425591586668726654961828062),(1704,67627347927078),(1705,572019281996005414),(1706,959367885767114885),(1707,463924642588205063),(1708,508960090515800137),(1709,53332018634781),(1710,119989023840511190087385094),(1713,62128782958640),(1722,8389492795),(1723,572025877991931983),(1746,8389484597),(1747,29139474292756),(1748,454892702174257172),(1750,16912310325),(1755,589329282504707858798335475799),(1762,29140078370836),(1763,140199880605846),(1776,1148522370530853014),(1779,9335137994714801275044),(1780,1783483730783207455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcbc19484d50645 0x34e443f8835109a 0x30440b58adb076e 0xbd42db867a8137) (w 0x2eac3ae86350d56 0xaf416487a9195e 0xdcc0d782bb0596 0x1a8c56d83b70136)) (q (w 0x13cc0b58c111a72 0x21fc2ea81010c9e 0x13640f9409b8036 0x3be3e5809f93aa) (w 0x22c40d815d909a 0x2ec24541658036 0x12dc3d482cb04ee 0x379c2888161011e))) (q (q (w 0x16540b283390aa2 0x202440f809b10f6 0x23e00d808b1036 0x30145de89991689) (w 0x26e12e829701be 0x21f4045808f02ca 0x4e4460408f8036 0x22ba0b2c30d0266)) (q (w 0x101c1f3842d09a2 0x19c42bf8d3f0bba 0x59415d82bd0592 0x191441a87cb0476) (w 0x73600d887d1106 0x1ea416581650f95 0x220c11d81cd096e 0x213440f801b10fa)))) (q (q (q (w 0x6c045869d1012 0x8aa0b2c08f0c4a 0x2e8a0b2c1650036 0x6c40441cd81ba) (w 0x235c6238ada83e7 0x207a112c87b02d6 0x594112809b8136 0x6c34e864503e6)) (q (w 0x8960458625011e 0xb2c56d83b7035d 0x1ea404d816b1822 0x21ec69c8225096e) (w 0x7cc04583730202 0x281a04dc01b02ca 0x9cc18686db0bea 0x1ea401f823b0596))) (q (q (w 0x9ac3ba881f0176 0x20d466e8bcb1792 0xce45e7801b10fe 0x7cc0b2809b0fc6) (w 0x23e00d808f1106 0x21f204dc13d0f9d 0x12a2047c01b011e 0x6c28f829b01de)) (q (w 0x2ac04083fa82cb 0x20c2af87eb19ba 0x5943c440818536 0x113c5e140ab8036) (w 0x20c040810b0fe2 0x99c077884d0abe 0x2ac40d851f0536 0x46c0ae40818036))))) (q (q (q (q (w 0x2ac40d8081103e 0xa7410840818036 0x1f2c29e84e30602 0x1fac22d86450c3a) (w 0x174c3e540ab8036 0x20444180ab1112 0x2302055c01b011e 0x1a4407480ef897e)) (q (w 0x70208dc61d0512 0x12dc4b1867103ee 0xc043e5813d0f52 0x16a40c7811b1236) (w 0x158c4268c6714ce 0x21ec3f5808f0c4a 0x278208dc01b0c8a 0x59614d801b07f6))) (q (q (w 0x3dc5388bbf13e9 0x270408d81650012 0x191414d80e10c3a 0x13e431280ab0d3a) (w 0x23c00d80810fd6 0x1de2ac80768103 0x41407981530ee9 0xa6c0a0878d00fa)) (q (w 0x1f2c09e87a907f6 0xb9c5d540ab8d8a 0x167c3e5813d0f52 0x222432280ab1236) (w 0x23c040801b0fd6 0x3862f68c648157 0x6c22d807702b9 0x1de0558081011e)))) (q (q (q (w 0x20604382e70405 0x8dc16480bd14b9 0x3445cc87728157 0x26c14d87ad118e) (w 0x73a03bc077011e 0xaec446830d0b0a 0x4f43d480d904f2 0x5ac0dc804310fe)) (q (w 0x1f2c43d89950476 0x8ac40f408f8c8a 0x1dc40d851b011e 0x2024045888904d2) (w 0x19d405b408f8036 0x1dc00d808f0137 0x27ca047c01b0456 0x4a423340b78036))) (q (q (w 0xaec18681330272 0x21ec43f88350182 0x10cc09340c18036 0x6fc0148af708ae) (w 0x337442680c1044e 0x308c3ba801d00f2 0x9ec15582690f96 0x36444e829b0342)) (q (w 0x191405b87a9096e 0x1dc00d808f1112 0xa600d80770136 0xa405b813f0f51) (w 0x1e1a014c08f0036 0xa02047c7a1188e 0x33ea04dc671150e 0x3060d082950c42)))))) (q (q (q (q (q (w 0xc6208dc6651851 0x14cc2988501034e 0x177453085a90f1a 0x13dc08d86710afe) (w 0x4cc3f4411b8fd6 0xb7c18681a50272 0x4a615d82e712c6 0x1dd209cc0a50d7d)) (q (w 0x1a4428084bf1b6e 0x115c2d4878d0c1a 0x14342ee8a611236 0x1fac338857f0b3e) (w 0xa427b89c10036 0x4fe32280770c32 0x46c09f81290f95 0x27043f580b70f52))) (q (q (w 0x202404582690476 0x191430c802909ee 0x46e03b801b006a 0x46c06c80b70f51) (w 0xc6a05bc01b0fc6 0x183c4e08a5301ee 0x97414b866105ba 0x13dc0ee86a90c42)) (q (w 0x22c42680b70fd6 0x2de00d80770052 0x1fac01a829b0339 0x13dc2a081570036) (w 0x1dd208dc0770052 0xa8413081e900e2 0x2dc2a088230236 0x6e03b80290036)))) (q (q (q (w 0x2de0c3833f0a2d 0x14440a886630115 0x14fc03284f70672 0x6e00d802900ee) (w 0xa600d888503aa 0x1ce42b340659816 0x912032c0650ad2 0x2ecc0324077898e)) (q (w 0xa2045c0290d32 0xf1c551411b98b6 0xa0c151860d1472 0x143c602412981be) (w 0x199c46a84590c1a 0xd406f812905c6 0x1a4c03286130c5e 0xa414f80290236))) (q (q (w 0x2eac1e4809a806b 0x2aa422c86050c1a 0x26e25b80e505ca 0x3965f984c708c5) (w 0x39431381ad1681 0x274430484250816 0x20b2072c0d9177e 0xc7c0728993011e)) (q (w 0x26c5df84590c0a 0x1a4c32784b701b2 0xd403289cd0f2e 0x273c014811b0116) (w 0xfcc2e84029806a 0x1f4c23a821f0a5e 0x1874345868d0c0a 0x19619286b2806b))))) (q (q (q (q (w 0xa6412089df037d 0x1f4006808502f6 0x3ec472408b8542 0x21fc0a287d0811f) (w 0x3960b58b928137 0x196a08dc07b1aa9 0xbb41ab41298932 0x111a09fc28908de)) (q (w 0x47c46641519296 0x11640e6845082a7 0x57607d829282af 0x11820b2c3b70b1d) (w 0x67659e83d90be6 0x1f1a0d6c5fd12a9 0x4043ac41c1827a 0x3400987e70036))) (q (q (w 0x354433d41cd802e 0x77631182b8839f 0x11b4238848709c9 0x172c1b38c2083d3) (w 0x2461fc809083e7 0x19cc33886450d39 0x79402e865c83ef 0x80e16a84f080bb)) (q (w 0x17ec30286351549 0x896248839c843f 0x10e413280fd0171 0x8ae0a287c28173) (w 0x164a120c40d04e9 0x1f1a130c7030ece 0x279442e426994d2 0x9e602c81a884eb)))) (q (q (q (w 0x9ee31d863905a1 0x217214ac2cd0619 0xdd214ec1010036 0x156419c805317da) (w 0x3492029c0830536 0x23c2072c0e50be6 0x1a5c49642a18d2e 0x5143f542a3853e)) (q (w 0x5c00680130f86 0x10b423b8460801b 0x1e1da80068027 0x5e2c085d90041) (w 0x232155c3bb094d 0x123432f408d8476 0xa5c60242ad88b2 0x276c5b38470856b))) (q (q (w 0xae6218862301f6 0xab618f85030559 0x1de2012c0251a01 0x28ca16fc7c30282) (w 0x1b3a171c6450d2a 0x2fc6ae42e587ba 0xc46215844685fb 0xc4e1908587116d)) (q (w 0xe941d4822b1879 0xc4a115c00d0742 0x126427743138942 0xb540b78472862b) (w 0x6842b6431792f6 0x118218ec5390a62 0x13ba191c42d1a82 0xb41c5432f8982))))))) (q (q (q (q (q (q (w 0x14440fe83c30312 0x37422a402d92aa 0x7f607b86b88313 0xcfe07980f70ed9) (w 0x250a1a3c0df04f9 0x2384222434f936e 0xee01d881086af 0x25a1adc3391745)) (q (w 0x2ea21b2c0a107de 0x29fc456435b86b6 0xe6611d82948717 0x11b21cdc5f11449) (w 0x3a1d4c3f307ee 0x20c21f7c4b5095e 0x2d409243f789ee 0x121408b40af815e))) (q (q (w 0xebe1d78198816b 0x1124223831f0e1d 0x62619d818887f3 0x114a204c0d90f6d) (w 0xa7c0844411895e 0x10d40698452887b 0xdc058831881a7 0x2c65358886806f)) (q (w 0x113e1cf83a70979 0x272a22ec29f1459 0x119e03d841709fa 0xdb2237c62316b5) (w 0x8202ec1e500ba 0x16ac46144738e3a 0x11ee03a809688f3 0x2d8a242c36108d9)))) (q (q (q (w 0xe7c604448780f6 0x138430d8aca8917 0xc844d344958b8e 0x56e0ad867c8953) (w 0xffc33c83df06f9 0x11419844ab8996 0x13ba257c37d0706 0x2e72265c4cb07fe)) (q (w 0x3f414744cf86d6 0x15ea268c62304ca 0x1a5459844d98c96 0x2ccc111894e89c7) (w 0x256a111c6450d16 0xa5c15f80cd0306 0x1a44303828a8307 0xf5c0ce42bf8c3a))) (q (q (w 0x25e42f88202833b 0xce01983d287af 0xdb61b683f11651 0xf4e310836b1211) (w 0x19c221bc43712e1 0x3dc52244f18966 0x13f612e829709eb 0x13f627e86a90455)) (q (w 0xa5c07981831495 0x60e27e86210a36 0x9744cc88471495 0x60c06684fc89ff) (w 0x14e434282928307 0x1e340a087ca8527 0xca280c14309fb 0xf3c1e883cb078a))))) (q (q (q (q (w 0x18841b48ba6878b 0x11dc46d4369834e 0x19ec10485d707c6 0x193c559830d0cfa) (w 0x233431b89b50776 0x3741d243cb859a 0x98c48743a5819e 0xc340f38658879f)) (q (w 0xecc62441e7859e 0x242167c00712de 0x3ec19f40918442 0xde0ac80368443) (w 0x16ea0acc62302b9 0x15bc130415d8972 0xcfe192835684c3 0xc720e4c1c909fd))) (q (q (w 0x2ec45a9431d8c42 0x9060d5824086af 0x28404c82170125 0xe542bf8bde8127) (w 0xb3418f844317aa 0x28613281148133 0x45630e891b14dd 0x8aa10bc00d1235)) (q (w 0xc6c0ee43d1801e 0x304443e41dd8632 0x40442f447790f6 0x3e43ba44ff90da) (w 0x6c430450381ea 0x4740a945058202 0xf6c1ec8a20823b 0x204c00d880482a7)))) (q (q (q (w 0x82c107852887b3 0xe041d7837e8a1b 0x143e546828a875f 0x1e52288cdc51525) (w 0xce40164513829a 0xef2016c4f71042 0x112c22384290856 0x146607c8bea8a2b)) (q (w 0x147e3da81490f29 0x148624984a10825 0x1492154c4c70551 0x33da292c5af0326) (w 0x11b4294c36300fe 0xe7c1d384ba8a5f 0x14c62a78b368977 0x14e63098c011669))) (q (q (w 0x242a04ec0870139 0x191434f453d8356 0x152e06a87fc8a8b 0x195a2b4c19d0739) (w 0x15ee24e84ef0766 0x1362016c53f0059 0x126c43344d9874e 0xdf451485de8b07)) (q (w 0x166e267822a8b23 0xad22ddc0f9099d 0x33411542b584ba 0x137c26c45bd96e6) (w 0x17161db8b3889b3 0x123432a85e908b1 0x186c26f8be48b8f 0x2f6421c877c8b9f)))))) (q (q (q (q (q (w 0x304c015822b04ca 0x33ca28cc0fb0a32 0x3f411545d184ae 0x1443445d981fe) (w 0x1e9c00287a48bcb 0x13c02682888bd3 0x17ae0f58276809f 0xc6a2fcc2d51a2a)) (q (w 0x34e22980d30076 0x17ee24c849f0f49 0x21aa282c50510dd 0x40449f429d853a) (w 0x183e2f889b48bfb 0x1f343e288b90f8d 0x29a442c46278faa 0x2ec2e346419096))) (q (q (w 0x171e0b58a830f06 0x772323ca7f0429 0xd062188341019e 0xd0401780dd13e1) (w 0x10c42a4845d099e 0xd0650e8214805f 0x3341108a450455 0x9ca267c25d01b6)) (q (w 0x12341a746498c1e 0xc04518465791a2 0x198e2a480288cc3 0xba2cdc5d90b35) (w 0x215a017c00d01f6 0x13422ecc84f14fe 0x14b63098a090a5a 0x166c11581a71245)))) (q (q (q (w 0x722296c52d0056 0x14b2332c0fb099e 0x19de14f852d81f6 0x19f6080802904e9) (w 0x250a2ecc84b0bb2 0x24fa34cc255057a 0x2722351c2750052 0x276433b86a314fe)) (q (w 0x8aa351c5a508ba 0x43c5b780f300ea 0x84c21ec0d9087a 0x9d4351814b0f56) (w 0x1372109c45d053e 0x84c12f896d0bfa 0x27642d286770bb2 0x273414f854908ba))) (q (q (w 0x198429c421393b2 0x16fc0a5879d05b6 0x152427a85bd0cfa 0x1766403825d001a) (w 0x17f62a480290a71 0x316c29c866701a5 0x133c27a82b5068e 0x34e00685fd04ba)) (q (w 0x1904466897d1125 0xaec4c481610c4e 0x13742df80db0932 0x9d433e85bd084e) (w 0x24fc12e854909ea 0x9f2069c21501a6 0x197a267c25d13c6 0x109c2c084cf0576))))) (q (q (q (q (w 0x133e26e825f0932 0x113c617852b0d21 0x4bc326803b0516 0xad406f818b1816) (w 0x19843098275159a 0x3433684cf04ba 0x152441b884a8077 0xec43688770b02)) (q (w 0x8542ec80d30cda 0x117414f86770426 0xee2d289d9001a 0x584069c5811911) (w 0x36c15d8989025f 0x21ec27a85bd0b7e 0x198c42e418b84ba 0x21ac0c588870202))) (q (q (w 0x62c22d86648317 0x21ec323818b8c26 0x14b443542139012 0x84e10988870202) (w 0x21ac0148a7f110d 0x62c10a8809005e 0x84c42e854910f6 0xec22e89d90b4a)) (q (w 0xee05a8124805f 0x302a017c29f005d 0x34b469a418b8a86 0xbe0c5802e8427) (w 0x62e0808c4d09b9 0x41c2a5806d0635 0x224c014838a88bb 0x4043e440298356)))) (q (q (q (w 0x104621984108717 0x160457a82ad01a5 0x133e4ac89b4855b 0x88a295c4b9024d) (w 0x2efc3cb42238d26 0x12dc3d3452d8862 0xeae00783aa8a73 0xf422a1c1410f19)) (q (w 0x34aa00cc019002a 0x541d543d18982 0x15262d882d08757 0x16f625884b90031) (w 0x12ce25684b30031 0x2f616a80bd0cb1 0x16041cd815515e9 0x16140b78ada82ab))) (q (q (w 0xdd4004835a8737 0x11542ff848713ce 0x2f3c19c8555005e 0x4044fd84dc86b7) (w 0xdd619d837488ab 0x13ba2c2c4b701c5 0x2f82201c403098a 0x141ec435d86ba)) (q (w 0x55e19c815687b3 0x17262e48bcd0d11 0x26e206bc0d70429 0xa7c5aa45d9859a) (w 0x2f62fb80bc8bfb 0x177a2dfc5bf0429 0x852309c5b3157e 0x5dc10a42e185c2)))))))) (q (q (q (q (q (q (q (w 0x9fe13f821482ef 0x8520c0c1810429 0x37c10a427d84fa 0xa06140821481bf) (w 0x852141c2830429 0x36c10a40cd819a 0x5ee0bd821481b7 0x85214bc2970429)) (q (w 0x5f410a425d84ba 0x61e0c3821482fb 0x8520c6c2670319 0x262410a42db85b6) (w 0x190651c82148c4f 0x85216ec2dd0429 0x298c10a46479496 0x198e56482148c9b))) (q (q (w 0x852332cb130429 0x2a0410a4667959a 0x19de5e582148cdb 0x2e8a33ecc050429) (w 0x256c10a46a384ce 0x1ace5ae82148d53 0x852073c0e70429 0x99c0ed46b9998e)) (q (w 0x1af648c821483b7 0x852361cdc70429 0xa6410a46538ca6 0xace13382b28533) (w 0x852060c0c10429 0x22c10a40b7816e 0xd1e1a382148117 0x8520fcc26703f1)))) (q (q (q (w 0x72410a41fd83fa 0xf1613383c48393 0x852019c2670065 0x99c01641838306) (w 0x1b166218214805b 0x55a10ac2b50429 0x24ac0b8415784ce 0x9c13b4171865a)) (q (w 0x289c1c04027818a 0x3541634267836e 0x1a442a2868c856b 0x2c3448b42c78c32) (w 0x7cc2e586030c12 0x1f1a0f9c36709c2 0x162c367432d8716 0x23469f820f07b6))) (q (q (w 0x194c060408d8b02 0x3740fc85168183 0x7e622884590c12 0x77206ec0dd1379) (w 0x14f4141438b801a 0x137c343428381b6 0x13721edc61b0c96 0x17a43d944518202)) (q (w 0xee01d812c88b3 0x41a17dc16305f5 0xe822a2c07301f2 0x21da1d0c0d50196) (w 0x14e616682cb0a72 0x26d42c5c3bb0b1d 0x21aa301c2cd0cb6 0x5343c5464b927e))))) (q (q (q (q (w 0xe8c21080928ca7 0x3540428127074e 0x263a005c00b0012 0x12642ec82cd0132) (w 0x49e33485768127 0x162a1d3c0d70211 0x72c6968d4302d6 0x162e06c8ba88843)) (q (w 0x61428b82010079 0x20544a083d8807b 0xe544434185900e 0x25742bb851702c2) (w 0x2ac13042018036 0x17d452e82f50766 0x348c4668bd31a76 0x21d42d585230476))) (q (q (w 0x2ae27d820110de 0x6c4ae82cd110d 0x1d0c24680ab0a72 0x10940ec848d030a) (w 0x2f241cf83450aa2 0xc64304803d0e9a 0xfcc1af83f1074a 0xe241c885550a7e)) (q (w 0x2f3c24380a90672 0x2ae00686050862 0x61c05b81270501 0xc645e4803d0156) (w 0x18341cf835f074a 0xe442a883890c12 0xce45e7800d090e 0x16c06f8106807b)))) (q (q (q (w 0x14fc218803d06e2 0x121c19c83890722 0x41a055cbcf001a 0x10c41b8805b089a) (w 0xce41c483910a7e 0x2f3c01e800d090e 0x50c3248886816f 0x167405d824f0fba)) (q (w 0xcc135857f0b42 0x2ac1e280b71792 0xe442a8803d0756 0x10cc30483390152) (w 0xce5e7800d090e 0xc1201ec3c10979 0xf40ab80a98aaa 0x15da055c4330066))) (q (q (w 0x238c0bc88010786 0x17fc19c804707ca 0x11e01984330c12 0x105c05bc14d0f25) (w 0xcd41ad83ab110a 0x3401980ab01b2 0x11c2188bcf0866 0x3e1f4800e808f)) (q (w 0x5343c58b770f01 0x16ac6a687428157 0x220c3c6823d0bbe 0xb4055880910fa) (w 0xfb420b83e907d6 0x12341e083ab082a 0xff421886050bfe 0x18945e784330066)))))) (q (q (q (q (q (w 0x17d4292402d808e 0xb5c16982730fca 0x21f444187a910fe 0x14943f040479012) (w 0x9cc0b181690bea 0x8b421d40ab84ee 0x195419782d0824f 0xeb420b83aa8287)) (q (w 0xf4411e86cf0efe 0x22c409381430bc2 0xb5c16282d50f4e 0x6161fe84250156) (w 0x61e16b849f1371 0x1eb43ce81850f61 0xff402380a3030e 0x22643ee80aa830b))) (q (q (w 0x61445088a51026 0x2ec2a8853f007e 0x2f240ab826b0636 0x1f0419c802d19ba) (w 0x10cc00680330862 0xfa41d5402d979e 0x1564471838d0786 0x121c21986090672)) (q (w 0x55e0198bcf001a 0xe3435186fb001d 0x7e4278400f8c12 0x18141d584b30786) (w 0x7e433841858866 0x1e9c0a4878a83f3 0x1eca100c01b053a 0x80444287930292)))) (q (q (q (w 0x18140fc84b70862 0x1e2c11e85e08293 0x7e600d880710ea 0x7e405bc0b71109) (w 0x61420b81490afe 0xb400785550aa2 0xff424384310672 0x2f3c219800d0066)) (q (w 0x1e4452b400f82ae 0x202443e88831112 0xb468c847c805b 0xb6325848d07fa) (w 0x1a7c00d86530539 0x14fc05b802d0d0e 0x105c1f483eb071a 0xd6c1d5841507da))) (q (q (w 0x3c33b80df0782 0x10c4243803302ae 0x342ff86050866 0x2aa007cbcf0672) (w 0x141440388750a72 0x28c211844f0036 0x21da016c3fd0782 0xce43587a7030e)) (q (w 0x8f409381430bc1 0x1ec43bf8403081e 0x61c16287ad0f3a 0x221a051c51f1372) (w 0xcc0518047808e 0xb41c4835f0966 0x2a9a016c03f091a 0x15c01840a3882e))))) (q (q (q (q (w 0x17643ec40318712 0xc41fe84ef0992 0x28c2598033008e 0x123405d87c1005a) (w 0x2f12016c073007e 0x120c01e40318a7e 0xd7423683890966 0xce03980f906c6)) (q (w 0x19040068053005a 0xcc03980311752 0x2e540c48bcf0456 0xb619c800f0b16) (w 0xc12018c6e70609 0x1a7c0184033853e 0x12cc0d6803316ca 0xce42c5838507d2))) (q (q (w 0x3c5ca83c1005a 0xc4054838c8063 0x2f3c115802d00e6 0xce4007858b0312) (w 0xc405483908063 0x2f3c1158073005a 0x3c0c4858b0672 0xe1c0398318805b)) (q (w 0x162c28040318722 0x2f3c0c48031083e 0xb42a8800f001a 0x27f4230400f8672) (w 0xb626285ad06a6 0xc6322868303e9 0x88a019c0450d61 0x7ac2ee403d8c22)))) (q (q (q (w 0x11e164823704e2 0xc52029c2bd105d 0x10141be40578816 0x17dc1fc40a38642) (w 0xe72054c0c313a6 0x354205bc4d309b6 0x14520a1cabf040a 0x3f423a4149807e)) (q (w 0x358a07ec6230872 0xffc2c784ef0462 0x1bac35587050ece 0x12a45ea81730dc2) (w 0x17bc31c863b072a 0x31416684fb0252 0x17c461c41578bb2 0x55e166812902ae))) (q (q (w 0x10ac02280c51a05 0x28c2258a85095e 0x28e20583210952 0x263a0c2c2fd0a29) (w 0x12641668bd50836 0x1adc0a68068830f 0x5c20c4c0bf0d4a 0x1140c44171818a)) (q (w 0x6262058a8506fa 0x142456185ed0955 0x2ec69241ad8a16 0x7d609e832c83d7) (w 0x191436081db0cdd 0x1cd4209847283b7 0x16d426a83e083f3 0xb340aa415382a6))))))) (q (q (q (q (q (q (w 0x2b54221882e82ab 0x18fc13842018582 0x31417e817306aa 0x254c29342238dca) (w 0x95412b81690156 0x2ae13982770bea 0xe0c1be801f0065 0x17ec2c187b4803f)) (q (w 0x8b60a2832c8067 0x8de29983b10a69 0xe220e3c1c705d5 0x17a11ec3c90786) (w 0x5f4175405f8c12 0x93e26388b282fb 0xbaa135c60704f9 0x3d4008407180e2))) (q (q (w 0x70c1754011805e 0x70e0b584ce81eb 0xa0607d82970c99 0xb0624183cd10e5) (w 0xb6a09cc0230271 0x97457f828b0336 0x21423d42d18a7a 0x3dc079821d0f86)) (q (w 0x19341688a190516 0x97417082db042e 0x97413e82970c3a 0x1e6406b8781052e) (w 0x52c0a2814d001a 0x21c057803a843b 0x1e9a01dc1d705c2 0xa5c3d280a719ea)))) (q (q (q (w 0x29c67a87c8815f 0xa64057813d0f8e 0x9740e981770cfa 0x1f0a053c07d052e) (w 0x7f409e80af8d66 0xa5c053864d01e6 0x189c22c4177801a 0x36c073808b02f6)) (q (w 0x193407981770456 0xa5c00680a70502 0xb4422c408b83fa 0x189c11a80fb050e) (w 0x39c03c8283020a 0x187412e80db02f6 0x33408440a7852e 0xa5c05382df01e6))) (q (q (w 0x4f43c040a783fa 0x3404580a7028e 0x1ae413c86c28117 0x39e14b861d014f) (w 0x39c07b80f3015d 0xa5c0a3813d0f02 0x8e40db40af8116 0x1acc087878100c2)) (q (w 0x60448d828b031e 0x35c07b80f30f86 0x187412e879901ce 0x1861758297001a) (w 0x286414589df170d 0x21401d80751236 0x1ea43c6877501ae 0x187412e80f701e6))))) (q (q (q (q (w 0x1840a08297001a 0x29c10e808b015e 0xee30e82970116 0x49457c82ff0169) (w 0x19b425d8965185e 0xb6c333829904d6 0x1af406b86610182 0x97414b800d01e6)) (q (w 0x3ec01d8183005e 0x1843cb89f480c3 0x21661684fc80c3 0xa9a045c297074d) (w 0x22c08480db019a 0xec030829709ea 0xa5c323406184ba 0x1acc042408b81ae))) (q (q (w 0xa5c07b80f30456 0x2be06b8796814f 0x2bc14b80a70211 0x27c43540af8f96) (w 0x1884311884d10fa 0x35c082808b00fe 0x51404287a91112 0xa5c05380af027a)) (q (w 0x1aec160406180c2 0x2c1c34a866311da 0x19940e6861d042e 0x29e32287f68117) (w 0x2be26f84e10031 0xa72060c3a30a55 0x157c17540e7845a 0x5de30d84d8828f)))) (q (q (q (w 0x10f203ac0750569 0x15c43fc4181853e 0x7f630b85fc839b 0xc7211ac56f0a39) (w 0x15bc585426b805e 0x50e104814284f3 0x152213ec02f058d 0xb3432442838b66)) (q (w 0x8de30c8236850f 0x3aa145c4990a41 0xd4c0a940eb8c6e 0x5e2c3801682a7) (w 0xbaa14cc5c70cad 0xa9e31982a5854a 0xbaa15ac55d05d5 0x9241754247848e))) (q (q (w 0xb062ab82ea8493 0xbaa163c56105d5 0x150417542d18aa6 0xb6e2ac82ea85af) (w 0xbaa16fc54705d5 0x93417542e18a9a 0x90e12182ea849b 0xbaa03ec07d05d5)) (q (w 0x1e417540838106 0x1be03782ea80f3 0xbaa0bdc17b05d5 0x6f4175429b8536) (w 0x6ee0dd82ea837b 0xbaa0cdc19b05d5 0x5e417541a18342 0x5fe0bf82ea82f3)))))) (q (q (q (q (q (w 0xbaa0cfc19f05d5 0x71417541bf837e 0x6a60d581a8838b 0x15aa175c1ab0ad9) (w 0x6ac2b343058356 0x6ae0d58564862b 0x3452120c5d50481 0x18ba18cc2d505f6)) (q (w 0xcbe30a831d854a 0x195a19ac60f17ad 0xa5c1a34339859a 0xb7c587429784ba) (w 0x17dc4dd43478342 0x8aa0d7c271035e 0xd6e14d807909a2 0xd7e14d808301e9))) (q (q (w 0xdc6311829b19d1 0x77a1c2c6130d9d 0x9ca121c2490486 0xcc41ef8cb70616) (w 0x1ad4352872504ae 0x1143e080690d6e 0x2f52022c40b0706 0x67c5b040698932)) (q (w 0x3ec085883f06c6 0xdd2124c29b0106 0x2fa411540098012 0xa6c03c8071037a) (w 0xcc634a8896837b 0xdd60e889970e01 0x8aa1c1c6c508ad 0xe1e675810d01ee)))) (q (q (q (w 0xe261a68a151469 0x5d21c6cc9b0a2d 0xa2414782ed0c16 0x18840d0883301d2) (w 0xe1c038822a82eb 0x9cc01181728723 0x1be416282551a5a 0x32c11540238dc6)) (q (w 0xa662c08298873f 0x3fe0cf80ff0511 0x4321d1c2c91a8d 0x301c1cf43a580fa) (w 0xe7e07d810d0212 0xfbc07143a78056 0xec62088c3c8757 0xece07d893b0109))) (q (q (w 0x1834304829308d9 0x3ec30d808f06c2 0x1660dd80588527 0x6ac11d83371299) (w 0x18940c78059034e 0x186c23886091106 0x138400a83bf047a 0x1cc07c85cf08da)) (q (w 0x10745e3405986c6 0xa4414980910356 0x11c431283bf09c2 0x11b427080150c36) (w 0x1cc46f83630b9e 0x364208409181f2 0x140c4e580848377 0x22fc5d883e907ea))))) (q (q (q (q (w 0x2174435861b0862 0xa4642e80d90762 0xdc219bc339110d 0xf1c14843398342) (w 0x217443580d90862 0xa24341862c8523 0x11bc14f847106de 0x2ec4308802f01f6)) (q (w 0x1a0c64981a886c7 0xa3c48082c10602 0x3ec14f8c5b1816 0xcba1b7c611005e) (w 0x6042a1432f8582 0x8aa1d8c8850f96 0x7f6306843503fa 0xc7616086110639))) (q (q (w 0x6fa1dfc0f30949 0x8521e1c161044e 0x6f4086417b82f6 0xf1603c8d54842b) (w 0x4fc25f818f1639 0x42a09fc5ab05b2 0xf264fc819f07f6 0x248a1e6c24d0109)) (q (w 0xa6c07d808f0342 0x714131824287a3 0x11e21ecc29b06e2 0x7a21f0cb6d15fa) (w 0x187c2dd836b00be 0xf96677838680bf 0x18ba160c2c11815 0x2e0a1f4c29f058e)))) (q (q (q (w 0xd6a026c04d00a2 0x86c0d440518342 0x3cc132828f051a 0xbc039807b0eea) (w 0x302a039c29f0c2e 0x1e43ba80f3037a 0x42a10dc61700e2 0x291c21380e903d6)) (q (w 0x86c152802f10fa 0x8520f5c2c110f6 0x86e6058617054a 0x222405882cd0559) (w 0x8ac3e5817b0ba6 0x86c07b80f307f6 0x217460582b51106 0x21f4160887b03d6))) (q (q (w 0x2c642682a5005e 0x8420bdc07d0109 0x7120f5c19f0d92 0x86e144828f079e) (w 0x98c144819b03bd 0x302a0cdc8471236 0x4ba058c0b1058e 0x36c2df827f0576)) (q (w 0x29ac4438a7f04ba 0x36c2e9888881b7 0x3dc07987750f96 0x155443d802f10fa) (w 0x2c45f7855b1106 0xa7c0588073021a 0x302c34b831480e7 0x2c4039802f18b6))))))))) (q (q (q (q (q (q (q (q (w 0xec44fa40db89f6 0xbc01d412f8c4a 0x9cc027894483bf 0xa3414482530352) (w 0x13e166839905da 0x68c0db86c913b9 0x13c1808289031e 0x1ddc3d483970476)) (q (w 0x2174228842703be 0xbc43e8073109a 0xa7c31588830c22 0x4bc05880db10f6) (w 0x220c3768244809f 0x13c444802f10fa 0x221a039c073109a 0x1cc3e58a690e72))) (q (q (w 0xf22027c04f1112 0x1aa2004c1c50012 0x128c443407382fa 0x13c442845b053a) (w 0xa5c002885c8163 0x41206dc04f110a 0x11543d4412f80fa 0x2ec06f80d710ba)) (q (w 0x68416f81c481af 0x67c643819a82fb 0x71c0e2817902fe 0x21f4506887b05a2) (w 0x220c3c6807d02fa 0x8241028231045e 0x5fe14d87eb044e 0x68e18682f30f95)))) (q (q (q (w 0x68a0bfc2cd02fe 0x184166817f0452 0x221422d829d110e 0x68e0588889009e) (w 0x292443d800f1099 0x2214002885d141a 0xb1441741a9809e 0x11941ee846283bf)) (q (w 0x3c14c887a840b 0xafa104c85d109a 0xf8c59f40ef81de 0x6a453388af0046) (w 0x221c0d180b110fe 0x13c442845b053a 0x8bc1a3887c845f 0x18742ea860b04ba))) (q (q (w 0x21ea118c0b11112 0xfec533822f00e6 0xa3c0d0819f10fa 0x217430e85d50462) (w 0x7840278885000a 0x2c4444829b0336 0x68438f40738fd6 0x4e2117c2df0b86)) (q (w 0x4f4138827301da 0xa3c16687cb04a6 0x2c4444861d0d86 0x116c14e8887000a) (w 0x3b6074804f110a 0x3b40c78a1500e5 0x3a4117887d069a 0x1ce14d80b11112))))) (q (q (q (q (w 0x63c0d0838910f9 0x1be40038ad48273 0x85c3b481e10e0e 0x10b41f180ef06b2) (w 0x27fc51a88c10b52 0x1e41df40ef869a 0x5f411785370c02 0x3bc43e82df0b86)) (q (w 0x1fac41a80730272 0x221414e888710fe 0x17540d1845b009e 0xa6c05888890c3a) (w 0x51c0be800880e7 0x2174039884d0106 0x221422d87eb000a 0x21ea004c29b009e))) (q (q (w 0xf3400440738cba 0x28d409a88ae8013 0x165c2be836c81df 0x6940d3862903ca) (w 0x1f2c077887d0cba 0x222430e845b0fd6 0x4d6007884d0162 0x1f2c32e80ef10f9)) (q (w 0x51e0588889050a 0x8cc52c81210d7d 0x34b412b83bb046a 0x26ec5eb8335072a) (w 0x21340a3813502c2 0x17540d184fb001e 0x221414e8887059a 0x13c004885d08b6)))) (q (q (q (w 0x221414e83368243 0x51e42e845b009e 0x784119891b0a1d 0x34b412983bb046a) (w 0x18741668bd7072a 0x21f407787ca845f 0x15fc11781610c52 0x68c05888890fd6)) (q (w 0x21ec007884d0baa 0x221414e88870012 0x21f2117c45b009e 0x1f2c2cb80ef0c52) (w 0xcd40b08135042e 0x3c090884d045e 0x2c4444814710f6 0x221414e88870012))) (q (q (w 0x48642e845b009e 0x21f459e83530041 0x18a43988721109a 0x15fc1dd8765001e) (w 0x196c301816110f6 0x2f5c1018943136a 0x17dc2f785f3085a 0x21fc41a885d0242)) (q (w 0x221c16680090baa 0x116c0278885053a 0x1840278885000a 0x5ac1dd82348243) (w 0x371414389b903be 0x48403082cd04ee 0x221c0d185d50012 0x116c0278885053a)))))) (q (q (q (q (q (w 0x53c07787368013 0x1ab408f842f0ba2 0x1b640cc8ce30fca 0x1c0c37c87010e46) (w 0xf5c0d1887f106a 0x141048241059a 0x24441858710f6 0x221414e88870ca2)) (q (w 0x1f2a077c45b009e 0x221c1cc80ef05de 0x24441845b053a 0x4860b4804f110a) (w 0x101c31c811f094d 0x34fc32c82870606 0x8ec43f88350242 0x2444180050412))) (q (q (w 0x221414e8887059a 0x332208fc45b009e 0x2f5432d827b1ac6 0x3ba090c2cd131a) (w 0xcd4696827714b2 0x141048121023e 0x220c0d188350476 0xa7444382cd0012)) (q (w 0x3be027888508b6 0xdd40e88133056d 0x161c6968bd7052a 0xfda08fc3350b12) (w 0x21f4090c1a105ae 0x213400b8c65068a 0x221c002885d001e 0x116c0278885053a)))) (q (q (q (w 0x47c00488830bae 0x17d42c487030e46 0x20d45eb83351a5a 0x220c0d180b110fe) (w 0x116c14e88870012 0x196200bc04f110a 0x6a40cb85d70bda 0x213443e8139069a)) (q (w 0x6fc16d82d7031e 0xa74443829b038e 0x89c22d804f110a 0x220c11f878d00fa) (w 0x78c01186ef0012 0x221c16681a310fe 0x13c442845b053a 0x21ec077801702c2))) (q (q (w 0x17bc07487fa8047 0x7844bc819b0c6a 0x742b940e98c3a 0x3dc07987750f96) (w 0x2e14344401d90fe 0x74c30381a10d16 0x740cd89010512 0xbb430e829b01d2)) (q (w 0x3bc00b8023052a 0x221c05888890fd6 0xa74004869f1106 0x21ec027845b110a) (w 0x59c046401780c2 0x12341c1890b1a46 0x197c31c8161063e 0x20d451280d30d96))))) (q (q (q (q (w 0x16046ba84fb10fe 0x1442e80d71106 0xa744438009002e 0x76027888508b6) (w 0x7600e82bb01b5 0x81443e81a101d9 0x17bc31c86cf05d2 0x26d418b829b076a)) (q (w 0x7453f8b5717aa 0x35d40d1887f106a 0x2444180170b02 0x221422d829d110e) (w 0x86c07a4017809e 0x288450382e4803b 0x13cc49b867b11a6 0x5bc28340238c6e))) (q (q (w 0xf042e4404f8b1a 0x1664053866b05ba 0x1994140408d8c8a 0x29e443829d0fd6) (w 0x250c50680251b51 0x21fc41a887b08ee 0x2172012c2cb10fa 0x945fd80a9095a)) (q (w 0x16a408a864303c2 0x137c1ed8a9b1736 0x191414e85d50fd6 0x5ac054887a804b) (w 0x138c42e80c31b4e 0xa7424a8025187a 0x2a419887a88153 0x1fac0538025187a)))) (q (q (q (w 0x96443829d092a 0x137c1ed86431535 0x17543f58331187a 0x221c14e87a9092a) (w 0x23843c240a793e6 0x317c08a40a982d6 0x91c04087968163 0x206006819b010a)) (q (w 0x21412381eb037d 0x167c0bc80810f96 0x3ec0cd81bd020a 0x158c30d800d0536) (w 0x8aa040c6250d3e 0x25a038c07100f2 0x7140fd836500aa 0x15603e8247038e))) (q (q (w 0x3407d819b010a 0x852040c0810536 0x20407340978536 0x722040c6250d3e) (w 0xe42066c0f3019a 0x35e12e890b0682 0x1be0cf806f037d 0x91c04383650031)) (q (w 0x1e5c042815d00fa 0x66c0eb81d3001a 0x5dc006829b01f6 0xea44a740db8102) (w 0x1ea40ae8c3d09c2 0x74c0eb87cb027a 0x36c14d80fb0336 0x204006861b02ee))))))) (q (q (q (q (q (q (w 0x12640ab408181ce 0x1543e287d90ac6 0x1f043128085028a 0x3414d80fb0336) (w 0x15604d808113ca 0x88c37285f50275 0xf9c36786fd16d6 0x21405d812e81b7)) (q (w 0xc4c66980db03be 0x5fc0cd802703c2 0xa6c07d82cd1562 0x21f44268883110e) (w 0x3404d805510ba 0x21b202ac0810f82 0x12640c3884b02ae 0x1f044f280db800a))) (q (q (w 0x21aa073c4dd1b4a 0x15407380e9802e 0x62202ac0610102 0x110c00f40818886) (w 0x12c422f401f817e 0x66c3cb83310bb6 0x3424a829b01f6 0x39e0a287c9028a)) (q (w 0x5940b986e50ec1 0x12640138395131e 0x1f641668069030e 0x175407d819b03c2) (w 0x1372076c29b001a 0x26c3e080ed01b6 0x140a280e7043a 0x33406b40db80aa)))) (q (q (q (w 0x2792066c29b0c3a 0x1a5405340d781b6 0xfc3f040a7910e 0x5ec08280bb0d92) (w 0x5fc07d819b03c2 0x1fac43f88350536 0xb34013800510d6 0x33405387770f52)) (q (w 0x15602a80d710ba 0x148a066c29b19e9 0x166400c40d786aa 0x33604180cc81b7) (w 0x8f40fb40e780aa 0x137c25880b081db 0x1254198872f0032 0x8d414340b18d2a))) (q (q (w 0x1449f40ef83be 0x456002886b01eb 0x20c14d8a23070d 0x47c09e8458823f) (w 0x1402a87c90c4a 0x70422c412f81ce 0x154099c625023e 0x10da02ac0e7025e)) (q (w 0x21aa073c01904ba 0x16b406b412f800a 0x161c3bd85ed0e8a 0x263c669865f0cb6) (w 0x14400e40d78932 0xf4c0d080fb0536 0x1864028c2d709ee 0x264405d8044826b))))) (q (q (q (q (w 0x5c4192840b020a 0x5140a687cd0f8a 0xa6c268807113a2 0x146c09a845b01f6) (w 0x1e32022c0550342 0x16f4115840d0016 0xd141b3836b1322 0xa6c2688883109a)) (q (w 0x1a14135400b8342 0x221c3d4800b08ea 0x1c43e58155027a 0x1344144860b10f6) (w 0xa6c1b880511246 0x1864022888301f6 0x72005c0550342 0x8dc51b805b0536))) (q (q (w 0x186427b82d707ee 0x2c08a401d8342 0x7c410b85788017 0x20c14d835f038a) (w 0x15400581a105c2 0x90c0be400b801a 0x307407982ff00e2 0x684300829b0e3e)) (q (w 0x11600685c305be 0xce2005c00b00aa 0x2e005805504ba 0x1372028c00510e9) (w 0x2c07a405b845a 0x2e13a800b01d2 0xbec02383790c7d 0x2f4c2ee840704c2)))) (q (q (q (w 0xbbc1798abd0b52 0x8ec322864f05da 0x111c2f387b8808f 0x10a40c98767091a) (w 0x2a4c13085930ce2 0x177420384010afe 0x341c11d864f17a6 0x348c15e82bb0746)) (q (w 0x167c607818481eb 0x16bc2d6874d0dfa 0x3d415d82bd0b52 0x340238d230746) (w 0x8ec0ca8d070c8a 0xbf405540478016 0x58c58440ab9bd2 0x19c415d830d0156))) (q (q (w 0xc611d86450062 0xc409e84b90f51 0x138426f80190b3a 0x341c43d8195008e) (w 0x220c42680fb0476 0x26c006814510fa 0xc600587c10c36 0x33fc37e83430309)) (q (w 0x102c0ca81270b5a 0x1f3c15e823b196e 0x1a441768d230746 0x16a43e0809b0c8a) (w 0x3712023c23b196e 0x16b4549873505fa 0x123c24b8d07032a 0x11c25f84ef0f9e)))))) (q (q (q (q (q (w 0x8ec2058cb70bc2 0x1f0430d809b0c9e 0xc43e587d50f8a 0x14bc04240318016) (w 0xe2023c0fb001a 0x40c29484d70356 0x641d98c2d0a32 0x343cc804709c2)) (q (w 0x2c6ad80fb0b9e 0xe60188625028a 0xecc36480590121 0xc401c804793ea) (w 0xc6080864b0016 0x1f6468980930f99 0x2ec49d40398f9e 0x12642ec80fb185a))) (q (q (w 0xe418280598fb2 0x5143ea81450c4a 0x21bc50381d08073 0x51402880050732) (w 0x58c2ba85ed0c76 0x126416683950cb6 0x2c33a803909ba 0x65405540398062)) (q (w 0x1f2c1cc8047109a 0x8ec09783d7059a 0x21fc43e8883110e 0x2c0188039106a) (w 0x1f6402b87c48063 0x2fc1884039897e 0x6cc10681cc808f 0x7da028ccb71ac6)))) (q (q (q (w 0x16f44b180918afe 0x16a42e585cd0bba 0x4f417687a904fa 0x8ec00686251a46) (w 0x2442ee40938016 0x2ae312827d0b52 0x32c08b836b0c61 0x21c096812b0d92)) (q (w 0x3ec05582ff1236 0xda436481248157 0xbfc04384f7016a 0x9f43a682eb01fa) (w 0x16f42e581f306ce 0xb2c3d480850156 0x18940a280930576 0x8ec3228031001a))) (q (q (w 0x32dc3e540878016 0x348c176827d0b52 0x9bc69040938476 0x13bc1b3805108ea) (w 0x1e640fb848d0b7a 0x18942058d3f0afe 0xc430c851b0cea 0xaec005823b01f6)) (q (w 0x1f2c16582bd0592 0x2c01880870126 0xc407d8485040e 0x17744b1891e80a3) (w 0x21e2d485cd0d02 0x99413980bb0181 0x1b24096409384a6 0x37840d281a712c6))))) (q (q (q (q (w 0x1ea404485bd0126 0x348c09e808505da 0x69c51d887a8157 0x2ec36480e506d6) (w 0x2d45978542816b 0xa4c0d386c8816b 0x21c05a884d0766 0xaec16587a90b7a)) (q (w 0x186400681450156 0x137c00c80fb0062 0x2c11d805109c2 0x258c1d08b2e810f) (w 0x24c6f081a5034e 0x348c61682ed0112 0x102c0488d3e8113 0x3b2048c7cb0c4a))) (q (q (w 0xd845ec808f090e 0x22415d80910f8a 0x1f2c6ad87990b7a 0xc40068625010e) (w 0x137c00c80fb0016 0xc626e805109c2 0xe6434f82ed0069 0xd607d86250c9e)) (q (w 0xe60a280590071 0xe02028c2fd0fc1 0x213420080630696 0x14401f86c91276) (w 0xbcc1778de90d9e 0x21401c87cb0f52 0xf5c1cc802719a6 0x193c04d87c1059a)))) (q (q (q (w 0x137c00c83ad0eee 0x3ec018803509c2 0x110c0f740318016 0x18ec094403584e2) (w 0x5144414039858a 0x192c01887d50062 0xc613a8061000a 0x1660008a590fc9)) (q (w 0x1124660849704b5 0x2fc215804704ae 0x51405340038006 0x2c43cc40878062) (w 0x22600687c90fb2 0x114401887cb0296 0x24ec4264087810e 0x23e01f81950d92))) (q (q (w 0x24617980511bd1 0x6cc129818f02b1 0x1ca049c1630406 0x18c2f38ce5031e) (w 0x1b2443e893b109a 0x24c048803f011e 0x51404287a901f6 0xbb401880270f82)) (q (w 0x21c166800b0eee 0x2ba443d40738136 0x1cc074408f909a 0x179c3504073828a) (w 0x17140e8875d0416 0x804034816302ca 0x26342228395030e 0x26e406280bf0f82)))))))) (q (q (q (q (q (q (w 0x19d404d82cd0932 0x21c00580310baa 0x18403987cb00e6 0x2461db823480e7) (w 0x12644c781650cbd 0x196425082348127 0x51404440ab8cb6 0x2d616680608113)) (q (w 0x5143ec80b10f2d 0x29e018800d014e 0xef2058c0b50619 0x2c405340b580c6) (w 0x1a54443407380e6 0x1cc3254025804a 0x2444c74073800a 0xe6166803900d2))) (q (q (w 0x1a607d8529071d 0x94044cd5b0111 0x246018800b000a 0x9e40d8834906fd) (w 0x2b541008d2d0776 0x334c3e082331aea 0x17b46ab40a7859a 0x29c37e80ab00a2)) (q (w 0x9c3e082330452 0x12840774051859a 0x154420f8068814f 0x1e343d48051109a) (w 0x17543bb803910fa 0x8cc114823909f6 0x26c018800d0122 0xe601d800b00e6)))) (q (q (q (w 0x1aac3ae830b0125 0x2aea028c49915aa 0xcac39f4069858a 0x250c3d085f504aa) (w 0x224018409182d6 0x2340734089800a 0x22426e8695092a 0xc4005800d004a)) (q (w 0x9601c84f90c36 0x26c028818700c1 0x9da044c2330452 0x5ac1a7808d8886) (w 0xec43d82cd08ee 0x175400580250112 0x9601c80730062 0x22c114830b0121))) (q (q (w 0x1e9c39782e309fe 0x1cc00684dd0296 0x2c00280310baa 0x1440c3803a8073) (w 0x21ac11482330072 0x2c002809b004a 0x9603980310baa 0xc42ea80890015)) (q (w 0x84a01cc08700e6 0x2641bf81b100c6 0x29c4dc403b817e 0xd1416680270076) (w 0x14ec0f28183011e 0x8a443f883509f6 0x1e8201dc5d50466 0xb340b5834f011a))))) (q (q (q (q (w 0x1cc01d887b00c2 0x94018800b010e 0x2e002803910d6 0x2e005885d13ca) (w 0x82012c16b035d 0x13408640318e42 0x2c15c829b01f6 0x286c47440398c36)) (q (w 0x3ec041811b08e2 0x186c00684310536 0x84201cc00b0072 0x9e46a1403b8522) (w 0x1b1c391404d8396 0x1ce4ed800a80a3 0x166a043c33d15d9 0x3ec0d083c509a2))) (q (q (w 0x10c401c80898536 0x37c1e340398016 0x14b43ec408b8862 0x1f32046c00b028a) (w 0x195c25a80d9010e 0x640a282cd0f2e 0x138426f8039011a 0x2c045800b00e6)) (q (w 0x1cc27084df0032 0x10fc22d803a8073 0xe601c87cb0016 0xee4348d5b0f6d) (w 0x1c2039cd5b0f61 0xb7c0d083d909a2 0xa6c07d8104810f 0xf64168818c8117)))) (q (q (q (w 0x23e01c89b0811b 0xaec1858bf70ce5 0x68437882728123 0xb6401387cf0102) (w 0x244311829b01f6 0x5143e087d50fb2 0x9e27484ed091a 0x2dfc04580cb03b9)) (q (w 0x206006829b00fa 0xe434e89d7004d 0x281404640278c4a 0x20407f819f00de) (w 0x93414d80fb16fe 0x3401c878100fa 0x9e0a68145004e 0x22c04080bb0291))) (q (q (w 0x5143c0807d01f6 0x26c01384cb029a 0x1e5c4f289cf011e 0x1be20581fe804f) (w 0x9c0a287d50f9e 0x20604781450f8a 0xe62045c69d0151 0x1442046cbd302be)) (q (w 0x2f4c2c885b10886 0x13dc27d823b1a7e 0x123c24b8123034a 0x193c205861f091a) (w 0x8ec1334091801a 0x323c0c285a900c6 0x13bc05184c31646 0x13dc27d851b0996)))))) (q (q (q (q (q (w 0x1a7404840938816 0x1f0404980390c4a 0x193c30f845b0136 0x2460408027011e) (w 0x123c24b801f0a21 0x24e2d880930686 0x102c27d82af1a7e 0x9c3e0809113ae)) (q (w 0x20430f845b0136 0x2464e789d1011e 0x7c2f684ab0685 0x5ac0728967067e) (w 0x1a74054825e8133 0x9c04880390c4a 0x22443478098814f 0x1f0420580a713ae))) (q (q (w 0x244047809b004e 0x1e840f681ac8133 0xcfc56f850b152e 0x223c23f816b064a) (w 0x23c01387c10132 0x1c6c00140998122 0x10c035874f0d6e 0x8ec4ca814d0372)) (q (w 0x214c427817102d6 0xe01380910132 0x2f4a021c01f1b89 0x13ec2058d3f0126) (w 0x28c161838480d7 0x132c0a885ef0852 0x126c06182d312e6 0x275c03540918816)))) (q (q (q (w 0xec22d809b0c3e 0x9c3e080810006 0x22c3d5406b8072 0x2444eb87b500d6) (w 0x1f0401c86250076 0x146c22d809b004e 0xc03980030102 0xec6ad87a28077)) (q (w 0x10c1a140038006 0x125c24785b5126e 0x17c401a8d508077 0x19fc33c8333060e) (w 0x13a457284ed0076 0xdf405a8380806b 0x11ac1de8b188077 0x13ac01d834506a2))) (q (q (w 0x132c02384bf0986 0x2c440ca81848087 0x1b4a035c7310e6a 0xc240888195030a) (w 0x10a431e89210902 0x2b94277840500d6 0xd402384cb0086 0x3c40564035828a)) (q (w 0x8342f885e7077a 0x56c0b684af0d9e 0x1c9c0898dc50666 0x1b4400f876f1622) (w 0xd0c39887070dae 0x2b9424b848f028a 0x10e04d84e909da 0x1a9c07881131049))))) (q (q (q (q (w 0x110403186af0daa 0xe0438086fd064e 0xccc1ef85b906fa 0x227a035c09b1b8a) (w 0x17c417a830705fa 0xdf4255824b0696 0x10c0358443003e 0x125c2748ae509da)) (q (w 0x10e04d8145091e 0xc6c0da816100e9 0xef41bb803f0096 0x3f42128445063e) (w 0x13ac01d834508ea 0x3ec31184bf0986 0x58c58a403b801a 0x179c03181910372))) (q (q (w 0x1cc439a8b11030a 0x58c0dc404b95ca 0x2a5c2e0830906f6 0x1014025863d1242) (w 0x11c265803b09de 0x1f0401a8c2d0086 0x175422d809b004e 0x188c04781190006)) (q (w 0x356c3c74003939e 0x250c11a40038006 0x66425540358406 0x1d940b482790e42) (w 0xb142108d2d1286 0x18dc0e582551a86 0x302a01dc491093a 0x22ac021c0fb012e)))) (q (q (w 0x248c1b140478c46 0x42c06a822b033e 0x12e00880fb00e2 0x66c17380b303a9) (w 0x18e006829b01f6 0x18a035c29f0fad 0x12a023c047091a 0x22a44568615053e)) (q (w 0x1f3a023c499008e 0x13a45b6804b805e 0x63c6a9804a80c7 0x18c176828909d2) (w 0xdcc02387d701f6 0x11e4e8814500d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,64987585124560023428177973),(2,8120885333),(3,51132458672198),(4,16174022743),(5,17114497145),(6,163),(7,15369674953),(8,136903627702419),(9,51133398310982),(10,119860593524871),(11,786519),(12,14631420108),(13,139102516093015),(14,9408879935014238224424),(15,1012663062797053925633212981269),(16,97926681115946059326627910),(17,21104029996760417836154294109888528428),(18,250090185171618751255503347753),(19,64987585124560023427915816),(20,5152296604368117580712124495601705),(21,12349259909),(22,508963389251969103),(23,2040039),(24,122407428963142300114427974),(25,1135023664799686749),(26,20771459333908819869865572055300554793),(27,896314743211597958),(28,17114521721),(29,172884213855140942837141561659649864146985),(30,9408979025201693687970),(33,136905708199976),(34,140203907670056),(35,4868310666548059690617729182146600),(38,2535578529251724983796537707946037),(39,563005485335617581),(40,2662677),(41,3959857172),(42,1148544363044741160),(43,4612194978517903646793),(44,2150098844208105600424019988127749),(45,117661972267105),(46,77077913371533560258347208),(47,76775312909656195823894663),(48,52),(50,4612194980717128228937),(52,68725651234869),(55,4685981958111477964841),(56,9799016488),(59,4685981958111478079561),(60,9195003944),(62,9731907624),(65,13490004008),(66,144),(67,8892371093251775807528),(68,1040449725718478888),(70,20937876514619369821493974118084976670),(71,118205956694113),(77,107),(78,8892267487368790024334),(79,572013783363952671),(80,986374640124461203),(87,140202699579596),(89,1148557009912299708),(91,123315119551120690450546719),(92,118207835963539),(94,563017029201076269),(99,144296340892054186415794374466761719857218),(102,14430052392),(104,139102516387987),(105,563012082606768164),(107,20771479601470397970209789569287733252),(109,1139543212782469326),(110,125908847075461),(112,554003234219024457),(113,990909029500035205),(114,3726625148993387438100),(116,1753184),(117,69827377463343),(119,309518863433985395795408814100),(142,69827377209365),(143,13490167848),(144,127008962560040),(148,563017030140862524),(153,7896161337177730089000),(155,628947897750361596845895303334),(159,7932928696498439200871),(161,69825900978223),(169,572025879065714767),(186,8523224494210546327592),(192,136903493132433),(195,563005485268770869),(197,53332153114644),(206,56630687965263),(208,15503515688),(221,14698586269),(223,6789194543930004275240),(225,563009333827641385),(226,8560118009300832550952),(231,572017632728301606),(234,16643981409),(236,2031736),(237,42540468506038256780661755525161254965),(239,68723436593172),(242,1148550411634647238),(243,68727664525357),(244,9372053993164111397014),(250,139102583947293),(252,1248986027458586655322505057374892405438300176),(254,1121513419364794500),(259,1638472),(264,10469769247),(268,1044962122512343215),(271,1130521714037350462),(272,10134519894),(274,1010196854899879905402200621122),(277,9798992004),(278,139102583947361),(282,33853944789819433645621292),(292,9150553444991277924392),(295,572025878663061566),(296,1144046259566682256),(300,360328107061862407),(303,15301640289),(308,954832948380229716),(310,1035883995898568791),(314,1736788),(316,277331515718263861816842534956),(321,314474553079813667132507963450),(324,104465954029718),(325,2535578531065224425210870703341584),(333,1515560),(336,1148554810352017592),(337,17114800369),(338,16711622696),(339,140754200363048),(340,572025878663061551),(341,2211045119104011747347490360803356),(345,860291444220592181),(346,136905372803112),(347,51682885394454),(355,136904835670056),(359,572025877320769606),(363,128108608659496),(394,8855486620552901754921),(396,4686035973815725793288),(398,140204444524584),(401,563009333156831302),(406,139102583947294),(407,136904567349288),(423,4612140932571314167849),(427,74357424376962982666748052),(428,13503584177088541343790),(430,968387732828618887),(433,77078208586985037171851414),(439,1148554809546825906),(440,118209446723624),(453,118207298977924),(454,71335072956957909446852756),(460,563012079989465129),(461,508963389520125997),(462,15053020595190753755202),(463,118209849303172),(466,101165137272872),(467,118209849303190),(469,959379983817744517),(471,97926681115942210632744964),(476,563000536124137532),(481,6789149491433337847845),(485,4686036000755170132021),(488,127008023060520),(491,563012079385419817),(496,7932775561465785278526),(498,14295695496),(500,136905708085288),(516,1144031413340717084),(528,110016861775403971802210345),(552,8322211925),(558,63776814436899185663033489),(563,7637857377803532640389),(564,563012082002927669),(567,14899929298),(579,950370033166598281),(581,17047478477),(586,1148557009375387855),(614,139652338819167),(616,118209849376915),(622,2064508),(642,1139537163924217958),(646,56629546967087),(649,138548129792097),(650,32039928803546089866297350),(652,14430052536),(660,64987179291709346206105745),(664,140204444623077),(674,118210990080135),(677,86321730297989),(692,1010191112391524742975638306882),(701,563017030140936269),(702,1148555905367113890),(706,1139527817203261573),(722,1966192),(723,15435874401),(748,68725651185684),(753,314473646016437503046470615084),(754,1144030862041358423),(756,963886878959804444),(757,490925348289355796),(764,572025875709927444),(789,1148554810352246968),(804,563009331076177940),(805,1753174),(814,1148550411634647206),(844,55529297059881),(863,3099179116718851145732),(868,86321663098976),(871,262470492037476332793191841836),(878,77380587498685011130130452),(889,1148557009912430812),(895,135120634614169604),(896,1819512527466643500),(897,1842030525603495980),(898,14352044320389790793794),(917,125354795368545),(920,14942340130748496445506),(921,1026900988382969956),(924,16980582641),(926,1139540462795194525),(929,2080894),(934,9408965508355497230498),(955,68725181423645),(967,10469777436),(971,1278049),(976,454900949786730537),(988,15089819494550180372486),(992,67),(1010,2150098844208105591415721020260358),(1023,8560329672983143260247),(1111,463922444504809545),(1114,232759024621416237632183123972),(1120,463922444504735766),(1126,69827377725500),(1140,7933005284632488460420),(1148,17181909207),(1151,120960709206164),(1155,563012082606874641),(1158,1841988741812600838),(1177,118207634505758),(1179,314470321470415540720478142508),(1180,14362001437),(1181,110510986133649),(1183,14362091606),(1184,69827377725493),(1185,454896551270432809),(1187,101165606961285),(1198,572010484829143110),(1204,454892702644117542),(1210,117656267702335),(1214,454914145604223049),(1222,68725651431484),(1233,108307600261140),(1240,17046683745),(1245,391858250309730311),(1250,136905372770519),(1252,16912449633),(1255,13422567496),(1256,16107044961),(1261,14899929301),(1266,14227873876),(1274,1278048),(1285,14430027923),(1296,69827377872990),(1306,463918595878494230),(1324,26391030702085),(1331,463926292795432998),(1333,140204713124024),(1334,69827377872958),(1343,563012082606710825),(1351,123314603042287727034376258),(1367,69825297080351),(1386,8389361723),(1427,563012082606932016),(1430,8523395679379461947524),(1445,572025879736934494),(1452,563012082607030325),(1455,1139547611097391288),(1456,118210789048486),(1470,463922444504834121),(1478,120960709206212),(1496,1108003719927685270),(1503,139102516822173),(1504,139102651064477),(1513,62129789599785),(1517,120960709206173),(1531,130299711848496),(1541,2040040),(1542,16711983305),(1544,463926291520200745),(1558,1179745),(1573,572025879535558743),(1614,1139547611097530583),(1616,9482747966750479745108),(1627,508967237542551600),(1648,963883583378350217),(1649,391853304319385607),(1655,117110337503365),(1664,2150190453584401461496005454520324),(1671,12349145109),(1674,69827377856572),(1678,50583374045252),(1685,563003286044237904),(1686,68723436593188),(1687,572013783632502857),(1697,68726724976693),(1708,508960090515800137),(1709,53332018634781),(1723,572025877991931983),(1746,8389484597),(1750,16912310325),(1762,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x12e124862307d1 0x188c025804310a9 0xad464e4043808e 0x21a021c04303aa) (w 0x10c4f24047801a 0x137c06d40439782 0x3424a86f3007a 0x76c2d182b28097)) (q (w 0xf40598693015e 0x3430a802f0de6 0x10e0218796807b 0x1e5a01ec04b0079) (w 0x2792025c48d17b6 0x2724025c04b0932 0xbc2d340438086 0x1ae14f83a680c7))) (q (q (w 0x219a039c06303a9 0x27942468bc117b6 0x20618a8c0a80eb 0x1d602580750f2d) (w 0xd8a043c0fb00d5 0x303407d836f0c1a 0x2a3c5e9408b8c2a 0x24418785088123)) (q (w 0xe6c4b481930e06 0x16ac0b584f30d32 0x30343d540918476 0x1edc03780910f46) (w 0xcc3d787b1007a 0x10fc247849b010e 0x754021848d00ea 0x328447c403d80e6)))) (q (q (q (w 0x123405d88ff0baa 0x219c65086dc80eb 0x1d424685d517b6 0x10c02581d5007a) (w 0x217c2a78c9c80eb 0x123403a8bdb10ce 0x1d601e81d50096 0x24664e854f0e55)) (q (w 0x24604889c51121 0x24e5c6831f1821 0x219a04bc29f16bd 0x1d404880970126) (w 0x7540258043091a 0xca021c03d00e6 0x10c21f80870e72 0x4fa019c1d5007a))) (q (q (w 0x27d201ec0fb053e 0xe7a021c033010e 0x10c442404b8536 0xac02540338066) (w 0x15f2015c29b01f6 0x345964043801a 0x1d6006874c8097 0x14a2048c00d090d)) (q (w 0x3422e4093801a 0x3600688e8812f 0x6fa04cc0cf00e1 0x9441b5810b006e) (w 0xa6c023403780e2 0x4240658070808f 0x10e404b40a3821a 0x50c0db409786ae))))) (q (q (q (q (w 0x10c03a40a78326 0x24cc06a87988087 0x5140a5810f021a 0x4403882a500eb) (w 0x3ec09f40a983b2 0x2a443e88831112 0x2a60ec82a5005e 0x43407c8cef0455)) (q (w 0x2ae00882a500e2 0x2b64488d0f0bb1 0x2b44f280651391 0x29ac0088071065e) (w 0x2ae05589d1054a 0x220c43d8b59110d 0xcc0548a6b0156 0x2a60ec82a5065e))) (q (q (w 0x1c415280751099 0x460ec80a90022 0x18c03780870f6d 0xf4444406f8296) (w 0x44017806f10fa 0x1ac3d8403d83b2 0xf407d87d5027a 0x22c040403d83b2)) (q (w 0x440ec803d005e 0x24c2384011840e 0x4414f8518807b 0x25044e4401183b2) (w 0x221a035c9b10e72 0x222403587391282 0x76400882a300d6 0xb5c29940118066)))) (q (q (q (w 0x1962019c4f70342 0x1ae31b88cd0556 0xf92037c29b02e9 0x20604180758536) (w 0x1c406780f30211 0x3a203ac29b00ea 0x224a041c0110f2e 0xb1c1534087981a)) (q (w 0x364038810e8117 0x20c0688071854a 0x4407489c903b2 0x4403980e88153) (w 0x2efc06e81fc8157 0x4640ec84090052 0x7f45df4029896e 0x5143e2858501b2))) (q (q (w 0x440ec80e90106 0xa45fb86f2815b 0x2b41b980770816 0x192c04184b70156) (w 0x3a4054823b03b2 0x60428940298022 0x114c07181fc80ef 0x1dc0ec40a981b2)) (q (w 0x4404180e90052 0x2174008805a8053 0x4432584510052 0x7f406e83148053) (w 0x3640178c0b0152 0x12dc0688bbf00e2 0x20c01488a510ca 0x440ec864b08a2)))))) (q (q (q (q (q (w 0x11a41a680c68053 0x9b2038c40b0f82 0x3c3e64077805e 0x7640c080848153) (w 0x1dc02b40838106 0x764017886110a2 0x192c07480290106 0x13a4038402f8022)) (q (w 0x1c64016870480af 0x3564695849d0042 0x102c1a687c100ae 0x1ee412c8a34805b) (w 0x1304262839d0316 0x126468e88af0642 0x102c6d2802d084e 0xa44e787c1069a))) (q (q (w 0xbc008864b01d2 0x20c0328274805b 0x3a401689cf0052 0x20c4f2402d8022) (w 0xc745ac87cc805f 0x1264327808b0d36 0x3a401781d90052 0x3a40a2802d0022)) (q (w 0xb3406b40578022 0x29fc2ec80bf018a 0xbc24c806300ae 0x44016837301d2) (w 0xa62d2802903b2 0x31a016c0eb0fc9 0xbc074405789ce 0x13345be402f8022)))) (q (q (q (w 0xbc008864b00e6 0xa429881d880c7 0x25f40a287cd00c6 0xbc21384510932) (w 0x4407480110c96 0xa84315884e80c7 0x2334043885880cb 0x1264166806303b2)) (q (w 0xbc008864b08a2 0x1c414f806480e3 0xa4004806303b2 0x240c380110c96) (w 0x192c01784510052 0x188401940098022 0xa628288988023 0x2abc17c81310561))) (q (q (w 0xbe31b82c504aa 0x24dc367850d14d9 0x54c69782cf0bf2 0x1ffa019c1df069a) (w 0x17ac32440638342 0x13cc027406585aa 0x26340038056809f 0x141a688c1146a)) (q (w 0xee41be40578012 0x2572038c405093a 0x1aa039c637017a 0x54c6978033023a) (w 0xce1668009000a 0xaa4380803b00d1 0x1b3a01dc009000a 0x7e40268067014e))))) (q (q (q (q (w 0x34b4011404d859e 0x1cc401d804d02d6 0x146978153059e 0x15a2011c34d0012) (w 0x1411a80210646 0x1c0c391834d0012 0x1d940ce80308043 0x1c009842104f2)) (q (w 0x2400280691a86 0x19c0fc4013869a 0x8c027831900e6 0x146978153059e) (w 0xc32011c34d0012 0x382018c2290a1a 0x1c3b8865b06b2 0x4c01087030726))) (q (q (w 0x3402003c023069a 0x304453389430652 0xbd40e74007800e 0x892009c5b70326) (w 0x15fc1c64021893a 0x34b46a1848d02c2 0xb34016402380d2 0xee03280ee805b)) (q (w 0x70c1a783bb0049 0x11c43e4025859a 0x251a023c0e91106 0xa6c051822100f2) (w 0xa22026c9390f4e 0xe941b88b61006e 0xa6c0d080fb09a2 0x175443e80090072)))) (q (q (q (w 0xf2a01bc04d008e 0x1d0a023c7c112ea 0x241c3e24045808a 0x1363c087d90f9a) (w 0xfcc67082190389 0x6840088121026e 0x13dc16b829b0c42 0x2640864011803a)) (q (w 0x5c01b401d8212 0x24fc2188088802f 0x4201bc51b002e 0x18c01b845b008a) (w 0xdc28d801705ae 0x1f41e18b268023 0x134166840b01a6 0x1f643e287cd0faa))) (q (q (w 0xa6c02281a1028a 0xdc00d851b002e 0x1ba008c0110012 0x5c0088045898e) (w 0x4604080370a36 0xde28d8045002d 0x146c00b800b1361 0xdc022c0090022)) (q (w 0x11428d84dd008e 0x4428d8017045a 0xdc1e88026806f 0x2428d80170022) (w 0xebc02880c88023 0x605280010082 0x4403a80550bc9 0x4a43e340378012))))))) (q (q (q (q (q (w 0x18dc03a82cd028a 0xcc4244041806e 0x1409988630f82 0x1d40048041002e) (w 0x27c1964017806e 0x4401480371092 0x1d400b84dd08a2 0x7d42f440298012)) (q (w 0x5c26e8029023e 0x1c0a00bc0750012 0xbdc05b802f03ce 0x21c43e486370f82) (w 0xb34075865b0942 0x15443c863710b6 0x24008801700ea 0xa2c04a837e8053))) (q (q (w 0x1ee4221801f06a2 0x178c2da85f9073a 0x212c0148a211696 0x128424987a7023e) (w 0x21c43e0865b0eee 0x18dc42d82cd10de 0x4403a805510f2 0x16a008c0170012)) (q (w 0x46074801100ea 0x740134017819a 0x4407d829b0012 0x8440158010803b) (w 0x1f2a008c017003a 0x460088017003a 0x1e5a001c00313c9 0x2401c84e50376)))) (q (q (q (w 0x188c07d84311762 0x1ec083401793b6 0x139424480b90716 0x188c01c846f1762) (w 0x762a2800901f6 0x7421c8091020d 0x11243e3401d81f6 0x10941ae831f028a)) (q (w 0x341c5847103d2 0x2401c80cb01aa 0x356c3cc400d8176 0x7400681450f8e) (w 0xc00b80fb0c46 0xd72001c009002e 0x7a4212885d1346 0xf405d80d90d92))) (q (q (w 0x5043c6893b0126 0x188c01c87cb0422 0x36001800901f6 0x282c05083670031) (w 0x1b4025838b0916 0x2401c8107012e 0x5e07d854b0c46 0x12e428a83d50029)) (q (w 0xaec39e8671091a 0x4c44187e50b2a 0x39443d821f07c2 0x371401f802d110e) (w 0x17a009c0110f82 0x2174009887d034e 0x2ec06c86c90206 0x1e342a5839f002e))))) (q (q (q (q (w 0x1f2c17b82110282 0x2404d80fb0072 0xe001800d109a 0x2401c808f1111) (w 0x6c3ec40038006 0x3600180090f92 0x35dc024890d0041 0x17dc12b82b712ba)) (q (w 0xbc42488283006a 0x131c4668d150af6 0xaa431b824f1896 0xb3400887c1028a) (w 0xca44dd86be8027 0x1e8413b85f704ae 0x56008816b1286 0x3200bc0a90f89))) (q (q (w 0x3600180e9028a 0xeaa00cc22d01d1 0x24fa00ec33b08ce 0x7e00180e90006) (w 0x860018c2d01d1 0x9e27d8145002d 0x8cc52c80010dfd 0xc403880070076)) (q (w 0x514002834d00ae 0x4400f87c1059a 0x27402140018012 0x10640d283f107ea) (w 0x170c02e865d03ca 0x3c00187db0f9e 0x9c0a280010faa 0x3a4006801309f6)))) (q (q (q (w 0x7c00d8dad0006 0x1cca000c0210012 0x41c07980f7003a 0x44012884f00fe) (w 0x364004801f000a 0x1c00a825e800f 0x3416680050002 0x2400f800301d2)) (q (w 0xc074878f0042 0x4400a80248003 0xb34004801f000a 0xc7c67188b4800f) (w 0x2b54011805909d2 0x32dc046820f00a6 0x1f0406c80170816 0x1c6d68013000a))) (q (q (w 0x6c0a283d70476 0xc07480010732 0xb340088009003e 0xc0748797001a) (w 0x3a400381450f9a 0x3a40a5800d0006 0xc00c40018006 0x7c002800110ce)) (w 0x2c43482690012 0x2400f80050002 0xc2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h112 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4021,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),Z2017,(R u121 Z2938 121)⟩,⟨⟨Z186,(R Z4136 u112 112),Z186,Z186⟩,(R Z1339 u122 122),(R Z2299 u173 173),Z3245⟩,⟨(R u76 Z593 76),(R u91 Z1597 91),Z2551,Z3524⟩,⟨Z926,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2764,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1169 85),(R Z2058 u112 112),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z405 u80 80),Z4158,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u76 Z1434 76),Z2346,Z3317⟩,⟨(R u16 Z687 16),Z1723,Z2613,Z3639⟩,⟨(R u91 Z971 91),(R u101 Z1890 101),Z2798,Z3948⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1214,Z2122,(R u57 Z3124 57)⟩,⟨Z477,(R u32 Z1504 32),Z2383,Z3415⟩,⟨(R u32 (R u16 Z785 16) 32),Z1761,Z2677,Z3742⟩,⟨Z1037,(R u101 Z1933 101),Z2832,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3188⟩,⟨Z502,Z1543,Z2425,Z3488⟩,⟨Z883,Z1799,Z2693,Z3813⟩,⟨Z1076,(R u37 Z1971 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4025 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2025,(R u121 Z2942 121)⟩,⟨⟨Z288,(R Z4140 u112 112),Z288,Z288⟩,(R u91 Z1388 91),(R u101 Z2317 101),Z3259⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R u32 (R u16 Z1614 16) 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3560⟩,⟨Z930,(R Z1866 u108 108),Z2768,Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1187 32),(R u57 Z2070 57),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1452 21),Z2353,Z3322⟩,⟨(R Z720 u80 80),Z1728,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3645⟩,⟨Z985,(R u101 Z1898 101),Z2806,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R Z481 u12 12),(R u32 Z1511 32),Z2389,Z3424⟩,⟨(R u16 Z792 16),Z1771,Z2681,Z3747⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),Z2841,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4123,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1293,Z2209,Z3204⟩,⟨Z512,(R Z1547 u96 96),(R u16 Z2439 16),Z3495⟩,⟨Z897,Z1810,Z2697,Z3820⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z2908,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u151 151),Z2034,(R u121 Z3026 121)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4146,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u91 Z1392 91),Z2332,Z3263⟩,⟨(R Z639 u5 5),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3610⟩,⟨Z942,(R Z1870 u108 108),Z2777,Z3914⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4082,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1191 32),(R u121 Z2093 121),(R Z3103 u108 108)⟩,⟨(R u65 Z440 65),(R Z1470 u157 157),Z2365,Z3327⟩,⟨(R u16 Z728 16),Z1735,Z2641,Z3661⟩,⟨Z1001,(R u37 Z1907 37),Z2814,Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1232 u96 96),(R (R Z2164 u108 108) u122 122),Z3166⟩,⟨Z492,(R u32 Z1516 32),Z2395,Z3430⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,Z2685,Z3755⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z2855,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4127,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u108 108),(R Z3209 u122 122)⟩,⟨(R (R Z537 u12 12) u27 27),(R u32 Z1557 32),Z2488,Z3501⟩,⟨Z903,Z1817,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2925 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2047,(R u121 Z3036 121)⟩,⟨⟨(R Z401 u80 80),Z4152,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u91 Z1424 91),Z2341,Z3301⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3632⟩,⟨(R Z962 u27 27),(R u37 Z1879 37),Z2793,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1199 32),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z455,(R u85 Z1488 85),Z2375,Z3353⟩,⟨(R u16 Z734 16),Z1752,Z2646,Z3668⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1912 37),Z2826,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4113,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1254 57),(R (R Z2169 u108 108) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z498 76),Z1525,Z2401,Z3470⟩,⟨(R u85 (R u65 Z862 65) 85),Z1788,Z2689,Z3773⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),Z2875,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4132,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1331,(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z547 76),Z1569,Z2537,Z3517⟩,⟨Z922,Z1825,(R u101 (R u85 Z2742 85) 101),Z3870⟩,⟨(R u85 Z1107 85),(R u101 Z1999 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,Z2019,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z187 76),(R Z4137 u112 112),(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1340 u122 122),(R u101 Z2304 101),Z3247⟩,⟨(R u76 Z605 76),(R (R Z1603 u79 79) u96 96),Z2560,Z3525⟩,⟨Z927,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2765,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4043,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R Z2061 u112 112),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u76 Z1436 76),Z2347,Z3318⟩,⟨Z715,Z1724,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3641⟩,⟨(R u91 Z979 91),(R u101 Z1891 101),Z2799,Z3949⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1215,Z2135,Z3129⟩,⟨Z478,Z1506,Z2385,Z3417⟩,⟨(R u16 Z786 16),Z1763,Z2678,Z3743⟩,⟨Z1039,(R u101 Z1934 101),Z2837,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z151,Z4118,Z151,Z151⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198⟩,⟨Z503,Z1544,(R (R Z2430 u79 79) u112 112),Z3489⟩,⟨Z894,Z1800,Z2694,Z3814⟩,⟨(R u21 Z1077 21),(R u37 Z1972 37),Z2886,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2028,(R u121 Z2943 121)⟩,⟨⟨(R Z296 u69 69),Z4141,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 Z1389 91),(R u101 Z2320 101),Z3260⟩,⟨(R (R u76 Z615 76) u108 108),(R u32 (R u16 Z1620 16) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3599⟩,⟨Z932,Z1867,Z2770,Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1188,(R u57 Z2074 57),(R Z3100 u122 122)⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1456 21),Z2354,Z3323⟩,⟨(R Z721 u80 80),Z1729,Z2627,Z3647⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),Z2811,Z3953⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4104,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u76 Z486 76),(R u32 Z1512 32),Z2390,Z3425⟩,⟨(R u32 (R u16 Z793 16) 32),Z1772,Z2682,Z3749⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),Z2849,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4124 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1294,(R Z2217 u108 108),(R Z3205 u122 122)⟩,⟨Z525,(R Z1550 u96 96),(R u16 Z2444 16),Z3496⟩,⟨Z898,Z1811,Z2698,Z3821⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),Z2909,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2035,(R u121 Z3027 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4147,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u91 Z1393 91),Z2335,Z3291⟩,⟨(R Z642 u5 5),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3611⟩,⟨Z943,(R u37 Z1873 37),Z2778,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1193 32),(R u121 Z2096 121),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2372,Z3328⟩,⟨(R u16 Z730 16),Z1737,Z2642,Z3663⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2815,Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,(R (R Z2166 u108 108) u122 122),Z3168⟩,⟨Z495,Z1517,Z2398,Z3445⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,Z2686,Z3756⟩,⟨(R u85 Z1060 85),Z1957,Z2856,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4128,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2221 u108 108),(R Z3210 u122 122)⟩,⟨(R u91 (R u76 Z541 76) 91),(R u32 Z1561 32),(R u57 Z2490 57),Z3503⟩,⟨Z906,Z1818,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),(R u57 Z2926 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),Z2049,(R u121 Z3037 121)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R u91 (R u76 Z1428 76) 91),Z2342,(R (R Z3314 u96 96) u112 112)⟩,⟨Z677,(R u101 (R u65 Z1703 65) 101),Z2594,Z3633⟩,⟨(R u91 Z967 91),(R u37 Z1885 37),Z2794,Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1200 32),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨Z459,Z1500,(R Z2376 u112 112),Z3357⟩,⟨Z736,Z1753,Z2674,Z3670⟩,⟨Z1024,(R u37 Z1913 37),Z2827,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1256 u27 27),Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z499 76),Z1532,Z2402,Z3471⟩,⟨(R u85 (R u65 Z868 65) 85),Z1791,Z2690,Z3774⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4133 u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1336 u122 122),(R u37 Z2285 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u76 Z548 76) 91),Z1573,Z2541,Z3519⟩,⟨Z923,Z1831,(R u101 (R u85 Z2745 85) 101),Z3871⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z2935 121),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4023,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),Z2022,(R u121 Z2940 121)⟩,⟨⟨Z284,(R Z4138 u112 112),Z284,Z284⟩,(R u91 Z1372 91),(R u101 Z2311 101),Z3257⟩,⟨(R (R u76 Z612 76) u80 80),(R u32 Z1608 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3557⟩,⟨Z928,Z1850,Z2766,Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),Z2064,Z3052⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u76 Z1440 76),Z2348,Z3319⟩,⟨(R Z718 u80 80),Z1726,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3642⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),Z2802,Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4101,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z479,Z1507,Z2387,Z3418⟩,⟨(R u32 (R u16 Z787 16) 32),Z1765,Z2679,Z3745⟩,⟨Z1040,(R u101 Z1935 101),Z2838,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z157,Z4120,Z157,Z157⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199⟩,⟨Z504,Z1545,(R (R Z2432 u79 79) u112 112),Z3491⟩,⟨Z895,Z1801,Z2695,Z3816⟩,⟨(R u21 Z1078 21),(R u37 Z1974 37),Z2899,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),Z2030,(R u121 Z2944 121)⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1390 91),Z2329,Z3261⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2579,Z3606⟩,⟨Z934,(R Z1868 u108 108),Z2771,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,(R u57 Z2076 57),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z429 u137 137),Z4167,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1458 21),Z2361,Z3325⟩,⟨(R Z723 u80 80),Z1732,Z2630,Z3649⟩,⟨Z990,Z1905,Z2812,Z3954⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4105 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1227,Z2150,(R u121 Z3144 121)⟩,⟨(R u76 Z488 76),(R u32 Z1513 32),Z2392,Z3427⟩,⟨(R u32 (R u16 Z797 16) 32),Z1773,Z2683,Z3752⟩,⟨(R u21 Z1050 21),(R u101 Z1939 101),Z2850,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4125,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1296,(R Z2218 u108 108),(R Z3206 u122 122)⟩,⟨Z530,Z1553,(R u16 Z2450 16),Z3498⟩,⟨Z899,Z1813,Z2699,Z3823⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R u57 Z2923 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2043,(R u121 Z3028 121)⟩,⟨⟨(R u16 Z371 16),Z4148,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u91 Z1422 91),Z2336,Z3292⟩,⟨Z651,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3612⟩,⟨Z946,(R u37 Z1875 37),Z2790,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4085 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1194,(R u121 Z2100 121),Z3105⟩,⟨(R u65 Z443 65),(R u85 Z1478 85),Z2373,Z3351⟩,⟨(R u16 Z731 16),Z1749,Z2644,Z3665⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2823,Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),(R (R Z2167 u108 108) u122 122),Z3178⟩,⟨(R u76 Z496 76),Z1518,Z2399,Z3447⟩,⟨(R u21 (R u1 Z847 1) 21),Z1784,Z2687,Z3765⟩,⟨(R u85 Z1061 85),Z1958,Z2859,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4129,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,Z3211⟩,⟨(R u76 Z542 76),(R u32 Z1562 32),Z2511,Z3505⟩,⟨Z908,Z1819,(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨(R u85 Z1105 85),(R u101 Z1997 101),(R u57 Z2927 57),Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u85 Z1167 85),Z2050,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z403 u80 80),Z4154,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u91 Z1429 91),Z2343,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u16 Z683 16),(R u101 (R u65 Z1704 65) 101),Z2606,Z3635⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2796,Z3943⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,Z1201,Z2112,(R u57 Z3117 57)⟩,⟨Z466,(R u32 Z1501 32),(R Z2379 u112 112),Z3359⟩,⟨(R u32 (R u16 Z780 16) 32),Z1755,Z2675,Z3689⟩,⟨Z1025,(R u37 Z1914 37),Z2829,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4115 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2185,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u76 Z500 76),Z1533,Z2406,Z3473⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,Z2691,Z3810⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3982⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4134 u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1337 u122 122),(R u37 Z2287 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z554 91),(R Z1579 u27 27),Z2547,Z3521⟩,⟨Z924,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3872⟩,⟨(R u85 Z1109 85),Z2011,(R u121 Z2936 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),Z2023,(R u121 Z2941 121)⟩,⟨⟨Z287,(R Z4139 u112 112),Z287,Z287⟩,(R u91 Z1384 91),(R u101 Z2313 101),Z3258⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u32 (R u16 Z1609 16) 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3559⟩,⟨Z929,(R Z1865 u108 108),Z2767,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R u57 Z2067 57),Z3096⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1449 21),Z2351,Z3321⟩,⟨(R Z719 u80 80),Z1727,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3644⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),Z2803,Z3951⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R Z480 u12 12),Z1510,Z2388,Z3420⟩,⟨(R u32 (R u16 Z791 16) 32),Z1770,Z2680,Z3746⟩,⟨Z1041,(R u101 Z1936 101),Z2840,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,Z1288,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3200⟩,⟨Z505,Z1546,Z2437,Z3493⟩,⟨Z896,Z1808,Z2696,Z3817⟩,⟨(R u21 Z1080 21),(R Z1983 u167 167),Z2907,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2031,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z332,Z4144,Z332,Z332⟩,(R u91 Z1391 91),Z2330,Z3262⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u37 (R u1 Z1666 1) 37),Z2583,Z3608⟩,⟨Z936,(R Z1869 u108 108),Z2776,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1190 32),(R u57 Z2080 57),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),Z2362,Z3326⟩,⟨(R u16 Z725 16),Z1734,Z2639,Z3651⟩,⟨Z992,(R u37 Z1906 37),Z2813,Z3955⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1230 u96 96),Z2161,Z3158⟩,⟨(R u76 Z489 76),(R u32 Z1515 32),Z2394,Z3428⟩,⟨(R u16 (R Z799 u12 12) 16),Z1774,Z2684,Z3754⟩,⟨(R u21 Z1057 21),(R u101 Z1940 101),Z2852,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z173,Z4126,Z173,Z173⟩,Z1305,(R Z2219 u108 108),(R Z3207 u122 122)⟩,⟨(R (R Z533 u12 12) u27 27),(R u32 Z1556 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z901,Z1814,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨(R Z1102 u150 150),(R u101 Z1988 101),(R u57 Z2924 57),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2044,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z400 u80 80),Z4150,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u91 (R u76 Z1423 76) 91),Z2340,Z3295⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3613⟩,⟨(R Z957 u27 27),(R u37 Z1876 37),Z2792,Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),Z2374,Z3352⟩,⟨(R u16 Z733 16),Z1750,Z2645,Z3666⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2824,Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z497 76),Z1519,Z2400,Z3449⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2688,Z3769⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z2863,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z180,Z4131,Z180,Z180⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3231⟩,⟨(R u91 (R u76 Z546 76) 91),(R u32 Z1563 32),(R u121 Z2516 121),Z3506⟩,⟨Z920,Z1822,(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),(R u57 Z2928 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4041 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2056,(R u121 Z3039 121)⟩,⟨⟨(R Z404 u80 80),Z4157,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u91 (R u76 Z1430 76) 91),Z2345,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u16 Z684 16),Z1712,Z2610,Z3637⟩,⟨(R u91 Z970 91),(R u101 Z1889 101),Z2797,Z3944⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,(R u32 Z1202 32),Z2117,(R u57 Z3118 57)⟩,⟨Z469,(R u32 Z1503 32),Z2382,Z3412⟩,⟨(R u16 Z781 16),Z1758,Z2676,Z3694⟩,⟨Z1036,(R u101 Z1932 101),Z2830,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,(R u121 Z1268 121),Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z501 76),Z1536,Z2420,Z3475⟩,⟨(R u85 (R u65 Z875 65) 85),Z1798,Z2692,Z3811⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3984⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4135 u112 112),(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1338 u122 122),(R u37 Z2290 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z558 91),(R u91 Z1592 91),Z2548,Z3522⟩,⟨Z925,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2753,Z3896⟩,⟨(R u85 Z1111 85),Z2016,(R u121 Z2937 121),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
