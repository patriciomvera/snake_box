import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2752569 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 26941189333009) (lf 123709890863261) (lf 3539285)) (node (lf 927837190414786694) (lf 136901614280873) (lf 876643) (lf 1245219)) (node (lf 10478020867438799962132) (lf 175925887369248) (lf 8523833403) (lf 139653010145376)) (node (lf 96218610196615) (lf 5302181903) (lf 3522833) (lf 96218610196615))) (node (node (lf 11074117765) (lf 3557187603) (lf 1843297) (lf 3391845)) (node (lf 1220629) (lf 12550824091) (lf 15906480301) (lf 17046896766)) (node (lf 999903581216882830) (lf 15369543813) (lf 139105067180221) (lf 999903581216882830)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 3457321) (lf 10920940892388331913224))) (node (node (lf 13356032135) (lf 103916265447589) (lf 59930162520101) (lf 3244399)) (node (lf 117110136348821) (lf 68723570810909) (lf 140203773452495) (lf 1925283)) (node (lf 1859747) (lf 1613961) (lf 141304358985919) (lf 1859747)) (node (lf 3288703013) (lf 186922681647172) (lf 3473719) (lf 3288703013))) (node (node (lf 92919001391241) (lf 101717107957927) (lf 61029808136231) (lf 3375485)) (node (lf 12416393367) (lf 8523341879) (lf 811091) (lf 15302418532)) (node (lf 125905424130181) (lf 5436448781) (lf 1157564759124410592) (lf 125905424130181)) (node (lf 3288719399) (lf 2040021) (lf 3293511) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 3288702993) (lf 1826911) (lf 3473751)) (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 1925347) (lf 12215058486)) (node (lf 6936696433977169445004) (lf 811075) (lf 16980599003) (lf 2031723)) (node (lf 127004935774343) (lf 13893165199) (lf 3195163) (lf 127004935774343))) (node (node (lf 1105927) (lf 12550840499) (lf 1585320401457250336) (lf 3539301)) (node (lf 46732801187861) (lf 4094124085) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 6509830161) (lf 1630279) (lf 139104127525053) (lf 6509830161)) (node (lf 6789194545579406164104) (lf 1712273) (lf 3244331) (lf 6789194545579406164104))) (node (node (lf 1188959098322862084) (lf 846777897163571348) (lf 13134568226422340206660) (lf 3482023)) (node (lf 47832446984199) (lf 139100906021021) (lf 17248936173) (lf 17046986878)) (node (lf 29139809902597) (lf 745551) (lf 1153061709118554302) (lf 29139809902597)) (node (lf 7315365933) (lf 1531270608053633044) (lf 3375425) (lf 7315365933))) (node (node (lf 15944059559941) (lf 855785096552530086) (lf 13208364209916567142438) (lf 3506557)) (node (lf 1270064574820999186) (lf 17114325179) (lf 2056419) (lf 16913031292)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 3227907) (lf 8412490009117514285188)) (node (lf 7449600047) (lf 16711950489) (lf 3260747) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 11879702673) (lf 69825498701911) (lf 3318163)) (node (lf 1543675923) (lf 8254906427) (lf 68726792429613) (lf 14362542166)) (node (lf 8117414157133615890572) (lf 1859779) (lf 16846119099) (lf 8117414157133615890572)) (node (lf 8486285992611741450374) (lf 53331750412305) (lf 3522845) (lf 8486285992611741450374))) (node (node (lf 4764917767) (lf 12550824083) (lf 6913040483) (lf 3457383)) (node (lf 86321931657363) (lf 68723570860061) (lf 13503516619794991923246) (lf 12080930868)) (node (lf 10805780625) (lf 15503843527) (lf 1139548160517701820) (lf 10805780625)) (node (lf 828759099802173576) (lf 6107619411) (lf 3391797) (lf 828759099802173576))) (node (node (lf 92919001325703) (lf 1499191) (lf 129757741858980) (lf 3506547)) (node (lf 10268893319) (lf 139100905906333) (lf 140753462198448) (lf 16644472884)) (node (lf 55528894275589) (lf 1695939) (lf 141304359002361) (lf 55528894275589)) (node (lf 15906250925) (lf 1540282755446358086) (lf 3522881) (lf 15906250925))) (node (node (lf 112710479126669) (lf 855784546461073558) (lf 127008761233574) (lf 3408255)) (node (lf 12550643867) (lf 17114325167) (lf 1728691) (lf 16644735060)) (node (lf 56628003282983) (lf 14832738445) (lf 3350935) (lf 56628003282983)) (node (lf 16040468655) (lf 8255135771) (lf 3211601) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 17114603743) (lf 3514795)) (node (lf 14161191059) (lf 12685107355) (lf 15906676941) (lf 1245291)) (node (lf 999887088542466190) (lf 11953868503918561476612) (lf 208915598884924) (lf 999887088542466190)) (node (lf 10920688686960707141640) (lf 14027448465) (lf 3309863) (lf 10920688686960707141640))) (node (node (lf 11208351879) (lf 1387141674136125460) (lf 1876069) (lf 3342697)) (node (lf 99516339658901) (lf 4094009373) (lf 16040911023) (lf 14362632278)) (node (lf 811043) (lf 1630405) (lf 1720444884832075838) (lf 811043)) (node (lf 1433773) (lf 14430134419) (lf 3522869) (lf 1433773))) (node (node (lf 9731907717) (lf 1396146124410372118) (lf 1892455) (lf 3187075)) (node (lf 12282159251) (lf 1564735) (lf 140753327751344) (lf 139650191573046)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 17249067233) (lf 95119098552453)) (node (lf 12684992653) (lf 14967038151) (lf 3293509) (lf 12684992653))) (node (node (lf 11745239183) (lf 101717107875993) (lf 197919140266024) (lf 10201726992)) (node (lf 14698373275) (lf 175926021685296) (lf 8523849851) (lf 16644751446)) (node (lf 56628540203047) (lf 6376005711) (lf 3547567) (lf 56628540203047)) (node (lf 16040583343) (lf 14698569883) (lf 3391829) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 3288719377) (lf 139103322218653) (lf 3359063)) (node (lf 82209907429036952849072136) (lf 136901614280857) (lf 1007723) (lf 1335448)) (node (lf 10478020867438799912972) (lf 565315) (lf 8255135803) (lf 15772450916)) (node (lf 127005338443943) (lf 14027448519) (lf 3522835) (lf 127005338443943))) (node (node (lf 11074183301) (lf 3959873587) (lf 193520556818512) (lf 3424613)) (node (lf 46731190509587) (lf 16845856923) (lf 139104127590605) (lf 10940022812)) (node (lf 1318945) (lf 125908377247941) (lf 141304224653533) (lf 1318945)) (node (lf 101716168335525) (lf 15101206733) (lf 3522857) (lf 101716168335525))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 59930430971973) (lf 3285391)) (node (lf 7822122132367603810436) (lf 68723570745373) (lf 140203773452463) (lf 2031651)) (node (lf 1351717) (lf 114362498449544) (lf 141304358887615) (lf 1351717)) (node (lf 4094042157) (lf 1531270608053633044) (lf 3506487) (lf 4094042157))) (node (node (lf 10268844169) (lf 105015777091751) (lf 13208364209916567371846) (lf 3391869)) (node (lf 12416393365) (lf 8523341871) (lf 811059) (lf 15436636262)) (node (lf 125906229502117) (lf 7315497029) (lf 3162371) (lf 125906229502117)) (node (lf 4228259887) (lf 1745049) (lf 3342663) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 3288670225) (lf 53332690034775) (lf 3490135)) (node (lf 7674638256168252850316) (lf 1116994424494424216) (lf 2056427) (lf 1245251)) (node (lf 8117288054694580748428) (lf 1614019) (lf 16980598971) (lf 2031851)) (node (lf 127005875364007) (lf 16040845519) (lf 3244315) (lf 127005875364007))) (node (node (lf 1543577607) (lf 12148170899) (lf 193520556703776) (lf 3359079)) (node (lf 46732801122309) (lf 4094124061) (lf 1957999) (lf 123155772080156)) (node (lf 10805813401) (lf 56630687948871) (lf 1153060609606910172) (lf 10805813401)) (node (lf 828759099802173604) (lf 5839167571) (lf 3309867) (lf 828759099802173604))) (node (node (lf 1188972292462395396) (lf 828761849185206420) (lf 13134568226422340206628) (lf 3359091)) (node (lf 1252030384766599174) (lf 103915996946589) (lf 17248919729) (lf 98967321215016)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 1153061709118423230) (lf 55528894308389)) (node (lf 7315234829) (lf 186922681532436) (lf 3408193) (lf 7315234829))) (node (node (lf 24740957921293) (lf 855785096552530070) (lf 131407143297191) (lf 3539325)) (node (lf 1270064576834273307) (lf 12819292335) (lf 2056403) (lf 17047249022)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 3252619) (lf 8412526040113556504708)) (node (lf 11879702695) (lf 2039961) (lf 3293515) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 69825364451415) (lf 3375457)) (node (lf 82814444134824463330082835) (lf 8254873627) (lf 13429720636300764741676) (lf 15033630816)) (node (lf 14966841505) (lf 1613893) (lf 2072701) (lf 14966841505)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 3227941) (lf 8486322024707295297670))) (node (node (lf 4765048839) (lf 1482805) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 99516071190675) (lf 4094074925) (lf 13503584176538449985582) (lf 12215148598)) (node (lf 88521223381137) (lf 15503909063) (lf 1153060608667254972) (lf 88521223381137)) (node (lf 828759099802157192) (lf 6107586579) (lf 3424565) (lf 828759099802157192))) (node (node (lf 10268778631) (lf 34638307581975) (lf 125909249589412) (lf 3539315)) (node (lf 12282175639) (lf 851282596235411612) (lf 130857723101360) (lf 139650057355316)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 17249067261) (lf 88253503491431971867082756)) (node (lf 12684992677) (lf 1540282755446358038) (lf 3547567) (lf 12684992677))) (node (node (lf 112711552868493) (lf 101717107974313) (lf 130857387475110) (lf 3441023)) (node (lf 14698127515) (lf 1144019321196298414) (lf 137454121795762) (lf 138552693194836)) (node (lf 30239321546759) (lf 15906480269) (lf 3416479) (lf 30239321546759)) (node (lf 12819226791) (lf 12765696389844703002650) (lf 3244369) (lf 12819226791)))) (node (node (node (lf 4630683653) (lf 797232803100295312) (lf 140202699612375) (lf 3539297)) (node (lf 14161207443) (lf 16845873339) (lf 15906676909) (lf 1925272)) (node (lf 999903581619568790) (lf 11953940561512599404548) (lf 208915598770236) (lf 999903581619568790)) (node (lf 10920940892388331929636) (lf 15101206735) (lf 3375401) (lf 10920940892388331929636))) (node (node (lf 13355835527) (lf 1387137825643986964) (lf 59930430972003) (lf 3178861)) (node (lf 99516071190661) (lf 8389107757) (lf 17114718415) (lf 15033720928)) (node (lf 1351843) (lf 1712327) (lf 1720444884831944766) (lf 1351843)) (node (lf 1925293) (lf 14698569875) (lf 3359031) (lf 1925293))) (node (node (lf 92919001325701) (lf 1396149973036613654) (lf 61029942616135) (lf 3219847)) (node (lf 12282159239) (lf 4228341815) (lf 1007715) (lf 14228676692)) (node (lf 125905692598437) (lf 1679437) (lf 17249050873) (lf 125905692598437)) (node (lf 15906349229) (lf 999917328870719638) (lf 3342661) (lf 15906349229))) (node (node (lf 13892722831) (lf 136901614297257) (lf 197919140249640) (lf 123154966773776)) (node (lf 981886983818403986) (lf 175926021685280) (lf 8389615707) (lf 15772418144)) (node (lf 56628540137479) (lf 7449747535) (lf 3383707) (lf 56628540137479)) (node (lf 16040452239) (lf 123709890977949) (lf 3424597) (lf 16040452239))))) (node (node (node (node (lf 1335429) (lf 3288703017) (lf 139103053652125) (lf 3408215)) (node (lf 6493974569610265067656) (lf 136901614182553) (lf 1941739) (lf 11275534376)) (node (lf 103914654638235) (lf 581699) (lf 114248139091603012690067514) (lf 16644866148)) (node (lf 100616656707719) (lf 16040730831) (lf 3178773) (lf 100616656707719))) (node (node (lf 13221666949) (lf 3691405331) (lf 1585320401457250336) (lf 3457381)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 139104127590573) (lf 13087506460)) (node (lf 2214830097) (lf 125908377182341) (lf 141304224653501) (lf 2214830097)) (node (lf 92919941079177) (lf 14027432081) (lf 3162411) (lf 92919941079177))) (node (node (lf 22541129293831) (lf 103915996881045) (lf 57731139018789) (lf 3309935)) (node (lf 1237015) (lf 103916399665309) (lf 131407143362735) (lf 2031779)) (node (lf 29140078370853) (lf 647245) (lf 140203773386943) (lf 29140078370853)) (node (lf 7315267629) (lf 186922681647124) (lf 3522871) (lf 7315267629))) (node (node (lf 11342585993) (lf 101717107859607) (lf 13208364209916567371814) (lf 3416479)) (node (lf 6789122479188201341064) (lf 12819325111) (lf 679987) (lf 2031683)) (node (lf 125906229436549) (lf 7315496973) (lf 3187075) (lf 125906229436549)) (node (lf 7449485359) (lf 2040033) (lf 3162443) (lf 7449485359)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 69825498701915) (lf 3539287)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 1941613) (lf 1597592)) (node (lf 8117414157133615939732) (lf 1630403) (lf 17114816731) (lf 16913465468)) (node (lf 127005875298439) (lf 16040714383) (lf 3277083) (lf 127005875298439))) (node (node (lf 4764803079) (lf 12550856883) (lf 9445746397716005126304) (lf 3408231)) (node (lf 10182836931262867980292) (lf 8389107771) (lf 69826438291535) (lf 16644276252)) (node (lf 10805813393) (lf 56630687883271) (lf 1153060609606910140) (lf 10805813393)) (node (lf 792726454291169416) (lf 6107603027) (lf 3326251) (lf 792726454291169416))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 13134550210374361710628) (lf 3391859)) (node (lf 10268893331) (lf 139100905971885) (lf 17248690353) (lf 16644374568)) (node (lf 55528088969221) (lf 1695949) (lf 1153061708313116862) (lf 55528088969221)) (node (lf 11879686309) (lf 1761367) (lf 3440961) (lf 11879686309))) (node (node (lf 86321394720901) (lf 828762948696850582) (lf 130857387704518) (lf 3359103)) (node (lf 1270064576834265106) (lf 140200551833775) (lf 2056371) (lf 123159530176596)) (node (lf 1368103) (lf 13758931085) (lf 3293443) (lf 1368103)) (node (lf 12819243183) (lf 1117015867253227672) (lf 3342667) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 69825364418639) (lf 3408225)) (node (lf 10134659219) (lf 94905178124558541550665754) (lf 13429788191944845393964) (lf 15302066276)) (node (lf 14966841499) (lf 55531042086981) (lf 208915598884972) (lf 14966841499)) (node (lf 1384489) (lf 1513254010252525584) (lf 3309861) (lf 1384489))) (node (node (lf 10134560903) (lf 33538661834773) (lf 15504023779) (lf 3178857)) (node (lf 99516339626131) (lf 4094074909) (lf 17114718439) (lf 1597603)) (node (lf 303139) (lf 15503777927) (lf 2089087) (lf 303139)) (node (lf 876591) (lf 14295916691) (lf 3473717) (lf 876591))) (node (node (lf 11342520455) (lf 1396149973036711974) (lf 1062975421309026468) (lf 3252619)) (node (lf 100615582834823) (lf 1135011022429913260) (lf 1153052362329948336) (lf 13087719478)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 17249067257) (lf 88255274378863047984037892)) (node (lf 11611185293) (lf 1540278906820018198) (lf 3178821) (lf 11611185293))) (node (node (lf 112711552966797) (lf 101717107974297) (lf 57731273498665) (lf 3506559)) (node (lf 12550627475) (lf 4228358177) (lf 17181909176) (lf 139652204838996)) (node (lf 56628540153895) (lf 1695823) (lf 3449251) (lf 56628540153895)) (node (lf 11745419407) (lf 14967087323) (lf 3342673) (lf 11745419407)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 17114587355) (lf 3309923)) (node (lf 14161240211) (lf 12819325083) (lf 16980484301) (lf 2031768)) (node (lf 999903581619568782) (lf 15369609413) (lf 141304224768221) (lf 999903581619568782)) (node (lf 10920940888539839889416) (lf 14027448465) (lf 3408169) (lf 10920940888539839889416))) (node (node (lf 11208417415) (lf 11363464594523139899412) (lf 57731139264549) (lf 3309933)) (node (lf 117110136316053) (lf 8389107741) (lf 17114718383) (lf 15302156388)) (node (lf 1368227) (lf 1630345) (lf 1720444884026638398) (lf 1368227)) (node (lf 1532079) (lf 8043744303020015894674) (lf 3408183) (lf 1532079))) (node (node (lf 10268778629) (lf 11437260579116744491030) (lf 57731273252903) (lf 3277179)) (node (lf 118209782145159) (lf 8523341883) (lf 1007699) (lf 14362894422)) (node (lf 99517145063557) (lf 5436448837) (lf 17249050849) (lf 99517145063557)) (node (lf 15906218125) (lf 2040023) (lf 3162439) (lf 15906218125))) (node (node (lf 11745222791) (lf 136901614297241) (lf 893035) (lf 16644177936)) (node (lf 1286173) (lf 1441185969645944864) (lf 8389615675) (lf 16644833376)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 3178761) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 121510733455517) (lf 3473749) (lf 1450033))))) (node (node (node (node (lf 1597573) (lf 26941055115281) (lf 8265136760400524181660) (lf 3424599)) (node (lf 7674566190327676371080) (lf 833265998702641304) (lf 1958123) (lf 12080840756)) (node (lf 121506572230797) (lf 680003) (lf 17114833147) (lf 16644882534)) (node (lf 127005875314855) (lf 16040714439) (lf 3211543) (lf 127005875314855))) (node (node (lf 13221798021) (lf 12282405043) (lf 193520556818464) (lf 3506533)) (node (lf 46731190509573) (lf 1548349) (lf 139104127393965) (lf 116558702215196)) (node (lf 6509830173) (lf 8412670172895966150788) (lf 141304224522429) (lf 6509830173)) (node (lf 101716705222823) (lf 1843409) (lf 3195179) (lf 101716705222823))) (node (node (lf 22541129293829) (lf 846777897163571364) (lf 59930162274341) (lf 3342703)) (node (lf 47832446984211) (lf 139100906021045) (lf 9372022478413690945710) (lf 16912769148)) (node (lf 55528357437477) (lf 745549) (lf 1153061709118554334) (lf 55528357437477)) (node (lf 7315234853) (lf 1531270608053633044) (lf 3391803) (lf 7315234853))) (node (node (lf 11342651529) (lf 105015642742935) (lf 13208337187768711561254) (lf 3441021)) (node (lf 1270046982634954770) (lf 140200551866551) (lf 1666398938913718322) (lf 2031811)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 3195139) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 1843353) (lf 3244363) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 11879702697) (lf 53332690001999) (lf 3391835)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 68726792429645) (lf 14228324436)) (node (lf 8117414157133615939724) (lf 1728707) (lf 17114816699) (lf 17047683198)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3440925) (lf 6715398561535624495238))) (node (node (lf 2617434119) (lf 12282388627) (lf 1859683) (lf 3424615)) (node (lf 10182981046450943836164) (lf 68723570860085) (lf 69826438291503) (lf 138548935098396)) (node (lf 15100813469) (lf 12027736546106338197510) (lf 1153060609606779068) (lf 15100813469)) (node (lf 828755251310133384) (lf 5704933395) (lf 3375413) (lf 828755251310133384))) (node (node (lf 9731907719) (lf 846777897163456660) (lf 129757741859012) (lf 3424627)) (node (lf 100615582834835) (lf 139100905971869) (lf 140753462198480) (lf 100067638165556)) (node (lf 55528894341157) (lf 1679555) (lf 1148555359906676926) (lf 55528894341157)) (node (lf 12685025453) (lf 52232641372183) (lf 3506497) (lf 12685025453))) (node (node (lf 95118293082253) (lf 855785096552431766) (lf 130857387704486) (lf 3383707)) (node (lf 10537361555) (lf 17114325175) (lf 1859763) (lf 126458065109076)) (node (lf 30239724216359) (lf 15906611405) (lf 3326211) (lf 30239724216359)) (node (lf 11879702671) (lf 1794139) (lf 3178833) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 11879686289) (lf 140202833862875) (lf 3490145)) (node (lf 10403094675) (lf 12819341499) (lf 16980484325) (lf 15436284006)) (node (lf 855771900466610318) (lf 55531042021381) (lf 1711436586065690684) (lf 855771900466610318)) (node (lf 26940786663461) (lf 1712335) (lf 3211559) (lf 26940786663461))) (node (node (lf 11208302727) (lf 1387141674136125476) (lf 8634112179769926238370) (lf 3211625)) (node (lf 86321931657349) (lf 8389107765) (lf 16040911055) (lf 14228414548)) (node (lf 319523) (lf 8486466157489704943750) (lf 1720444884832075870) (lf 319523)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 3506485) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 1396149973036711958) (lf 129757741613220) (lf 3449251)) (node (lf 118209782161559) (lf 1135011022429847708) (lf 140753461969072) (lf 16644489270)) (node (lf 99517413531813) (lf 1794243) (lf 141304358969569) (lf 99517413531813)) (node (lf 15906218149) (lf 1540282755446259734) (lf 3227973) (lf 15906218149))) (node (node (lf 9731956871) (lf 136901614297269) (lf 197919140266084) (lf 3539327)) (node (lf 14698111123) (lf 1441185969645944864) (lf 2056315) (lf 123159664394326)) (node (lf 56627600613383) (lf 5436465223) (lf 3514795) (lf 56627600613383)) (node (lf 16040452263) (lf 14832853203) (lf 3375445) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 3691421747) (lf 17114587343) (lf 3375461)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 16980484269) (lf 16912679036)) (node (lf 999903581619536014) (lf 13758931077) (lf 139105067180253) (lf 999903581619536014)) (node (lf 10920940892388331929608) (lf 1712333) (lf 3424553) (lf 10920940892388331929608))) (node (node (lf 13355901063) (lf 1387141674136010772) (lf 59930162520133) (lf 3342701)) (node (lf 99516339626117) (lf 68723570810925) (lf 16040714415) (lf 15436374118)) (node (lf 1466531) (lf 1712325) (lf 14093884496544365527102) (lf 1466531)) (node (lf 1053944579064430754) (lf 1744981) (lf 3424567) (lf 1053944579064430754))) (node (node (lf 11342520453) (lf 105015777091763) (lf 56631493189671) (lf 3309947)) (node (lf 10268893333) (lf 4228309039) (lf 1007667) (lf 15033983072)) (node (lf 125906229469349) (lf 7315529805) (lf 17249018081) (lf 125906229469349)) (node (lf 1433647) (lf 1761433) (lf 3211591) (lf 1433647))) (node (node (lf 13892706439) (lf 101716973658265) (lf 909419) (lf 10470227996)) (node (lf 33537319477269) (lf 175926021586976) (lf 8523833435) (lf 138553498501216)) (node (lf 100617059377319) (lf 7449731143) (lf 3211529) (lf 100617059377319)) (node (lf 3288719401) (lf 139103053766813) (lf 3490133) (lf 3288719401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf42282c4830a09 0x9aa388c32b081e 0x5741274713844e 0x13e429d4715817e) (w 0x1c661d583d28e2f 0x1c6e0e981d50211 0x1c7628a84dd0781 0x188238fc4dd0a75)) (q (w 0x19bc30147218cca 0x1c9633785ba8e47 0x1854393c6650cc5 0x1cae277846e8e53) (w 0x170c29d84df04ad 0x182c2ba85770ce6 0xeac1e2472d8c0e 0x1cc6337866c8e5f))) (q (q (w 0x2d408447338cc2 0x10c4231473581de 0xfac1f186f08e6f 0x1cee1f0868e8e73) (w 0x1bf239ec7390d3a 0x1a4a39fc3eb07ce 0x1d0e34e874187ca 0x19bc2fb47458e7e)) (q (w 0xf0c3a4c6030e8f 0x172a3a5c3ab07a2 0x19bc309474d8cca 0x139a3a8c66d0e9f) (w 0x1b32325c57b0c96 0x6fa3a9c27f0506 0x195c2d9475585e2 0xf9c1ef86f68eaf)))) (q (q (q (w 0x18c432486088eb3 0x163432185e88eb7 0xbbc137475d8696 0x1d86177826a8ebf) (w 0x18543b1c6650bf1 0xeac21283c30ecb 0x10963a786028787 0x186430b474f87a2)) (q (w 0x16c23b4c5cf0ecf 0xa4c076476b8e9a 0x195c2fd40ed87e2 0x40c1e4858f0527) (w 0x1b2c14286d08793 0x141c29643f18ea6 0x1b2e170853a8b1f 0x16223b6c66f0b91))) (q (q (w 0x161c06545898cb6 0x161e39285c88197 0x6fa3b7c12b022d 0x4ac08c477182ae) (w 0x1dd62dd82548ee7 0x1dde36880bd0de1 0x17aa3bcc4970a65 0x6dc1a585ab0c22)) (q (w 0x121c25e81be8ef7 0x1dfe11582488efb 0x16b23c0c157049d 0xf422d6c1b70ae2) (w 0x61413747838e3e 0x1e1e167852e8f0b 0x16c23c4c1cd037d 0x1b9c008478b8cca))))) (q (q (q (q (w 0xa1436b46e78d8a 0x1274299478d84f2 0x18642db478f880a 0x1e4e11d87918bfe) (w 0x1be23cac21f078e 0x17f23cbc3df07d6 0xf1c3ccc6250c92 0xb3c124479b889a)) (q (w 0x1e7e0bf826e8f3b 0x19b23d0c2e7037d 0x18642ff476d8eda 0x1e962a884f48f47) (w 0x6ba3d3c28109e9 0x18aa3d4c13b027a 0x13fc29d47ab8cde 0x13c6278826c8f5b))) (q (q (w 0x6da3d7c3ff06b1 0xe1c26345ab8b56 0x1ec610a81b2898f 0x134238fc71f07a5) (w 0x1e723d9c1b303ae 0x33c008479d844e 0x1b6637586d901aa 0x199a2c3c58705f5)) (q (w 0x195c33347578eae 0x13e439986ca8f6b 0x95439286608f6f 0x1ee627c82e10a32) (w 0x1eee34382770d11 0x1eec13e82830d9d 0x1b3e17082548507 0x9523ddc5c905f5)))) (q (q (q (w 0x198a2c3c2e10b0e 0x1efe17d87bd8e9a 0x66c2d886650b39 0x1f0628884f28b63) (w 0x1e0a3e1c5550d41 0x15d42bb86730c16 0x104412a85bf0b86 0x195c303478385c2)) (q (w 0x1b2c1e886730f8b 0x10443c184df09ca 0x1f1e28385468f07 0x16fe33986570b7d) (w 0x15a23e4c53b04aa 0x42d487cb8caa 0x1f3e16681be8f9b 0x1f3a2cfc6570b3d))) (q (q (w 0x1f2c2f347cf858e 0x145a3e5c34b0002 0x198c28c47d1891a 0x1ca428c47d38ae6) (w 0x1dc63b8824a8fab 0x179a3ebc21f046d 0x89c12547d98caa 0x1f7620883d08fb7)) (q (w 0x113a3bac57b0ee9 0x87c12a47df8946 0xb2416881be8fc3 0x1ebe20287ae8fc7) (w 0x14ea3f2c14b0899 0xa7417947e78ea2 0x15ba08cc11f0232 0x8ac04f429d8ae2)))))) (q (q (q (q (q (w 0xbce26581b2813f 0x11222b7c50d09e5 0x17e431083c109c2 0x74c0df45718ae6) (w 0x1c4c125824905ca 0x8b42794621844e 0x1fae3b384228fd3 0xf443f6c7230cc1)) (q (w 0x1fc630c860a8fdf 0x2d43bf47f38b86 0x1fd611681be8eff 0x109c28c82f50e2d) (w 0x15d430986610ce6 0xf4430186070af6 0x1a7c20884f905eb 0xeac2aa855b0d42))) (q (q (w 0x1a3c19483330d22 0xeac17a47f787c2 0xccc34842f589f2 0x1fe617087e08667) (w 0x6fa3fdc0a90789 0x14242858359094e 0x1ebc3f185330a5e 0x60c0c58286894f)) (q (w 0x8cc34d813d094e 0x145424684ce894f 0xcec253869f09f2 0x11ac18684f50662) (w 0x1fec33f86610fee 0xf44301857b0bee 0x1a3c1d583290822 0x1e0c14144a787c2)))) (q (q (q (w 0x5b419484a709ea 0x1ca421544a78fee 0x1a8425383328e53 0xadc33085188667) (w 0xa042dd86870af6 0x98c344818f04aa 0xf642a682d903e6 0x13941d5869109ea)) (q (w 0x1040b6813d09ba 0x15ee19d84d6894f 0x13d423585bb834e 0x1fbc28c47af8fee) (w 0x10241ec84f70d22 0xa1c131854d0a92 0x1fbe1198329056e 0x4f40c781eb0af5))) (q (q (w 0x1fbc14147fd8082 0x129c3d787fd04a2 0x11ac1f0868f0666 0x1f82253c7f709ea) (w 0xf4430585770b86 0x1da417d47af85b2 0xa0434347ef884e 0x1a240c783ab0f5e)) (q (w 0x98c20481f30d22 0x13d42a3854907b2 0x5b409e83290a0e 0x129c34f43d98082) (w 0x1a3c3fb833307b2 0x109a199c46b07c2 0xadc11c43d98e9e 0x1d3e1d583d0894f))))) (q (q (q (q (w 0xbea3d7c7bf0a31 0x12841ac476b8ed6 0xc3426b84d10706 0x1f563ea84268707) (w 0x1fde26b81d1099d 0x12a23fec425084d 0x63a3ffc4cf0fee 0x13d42bd81eb034e)) (q (w 0x133a0d3c041027a 0x6fc2bd81d10676 0x7462a4848b0a1e 0x62c0e8826309e9) (w 0x69e235813d034e 0x9620e8c50f037d 0xa4c333446b8fe6 0x146426e83c49003))) (q (q (w 0x15dc33385ff1007 0x15de2d985b70aea 0x15a62b585690001 0x15ae2ba85fb0789) (w 0x146411c866709ca 0x1d243ee45758aee 0x14622d9c3ab078a 0x3c408d45fb856e)) (q (w 0xbd620882f48bff 0x1452402c5ad0c8d 0x2841e5480786c6 0x202e11382469013) (w 0x17122d1c5790b45 0x60c0df45c58af2 0x15e62bc85b8901b 0x202a2dcc7cd036d)))) (q (q (q (w 0x9dc3ed47cd82c6 0x20462bb8238901f 0x16a40db481389be 0x200640083c48b53) (w 0x6fa2f3c5e70695 0x146a162c2cb058a 0xa6c3b847bd8f7a 0x14623b8c48b09da)) (q (w 0x17e433183c109ba 0x1c842ce46638ae6 0x205e0118248902b 0x202a40cc1d30491) (w 0x3c4152481b84ee 0x207e13b8712903b 0x14ea410c4a508a1 0x2096367882389be))) (q (q (w 0x158e2b285630001 0x15962b985f90789 0xf522b9c6490b41 0x122c0e845a188d6) (w 0x122e20e854e83a3 0x1ff43ee48278a1a 0x141c2a447fd8822 0x20ae1d587dc9053)) (q (w 0x9623a6c74d0bf1 0x13941ea482d843e 0x13e417087ae905f 0x15be1dd856e9063) (w 0x1462419c2b70a2d 0x1094214483589be 0xba42a743d787ae 0xbfc3b4842a906f))))))) (q (q (q (q (q (q (w 0xcce1f583329073 0x21a41dc0d301c9 0x19bc2cd483d80ae 0x21062ad84d6907f) (w 0x2042421c0f30219 0x8da408c2c10152 0x4e4402476b8ed6 0xdec0f484e70962)) (q (w 0x11f40e482af046a 0x146421185370e2e 0x184c33986510a2a 0x19bc32b86190cc2) (w 0x16cc30186070c16 0x181e27c83ab1056 0xa8615182a109e5 0x20f2151c4110c0d))) (q (q (w 0xa6416a460780da 0x1946287883685ab 0xc02040c1f50101 0x10ac30b86190b9e) (w 0x19be10583008c2f 0x97612e87f307a9 0x1b2a402c1d305ad 0x20f6208883789f2)) (q (w 0xccc0d383e50e01 0x211613b84f4834f 0x69c199855f0e01 0x21262d1819a908f) (w 0x69e0d38555108d 0x211e11d84e30895 0x14fe23184db0a7d 0x19ca425c0790119)))) (q (q (q (w 0x157c27a484d8cae 0x188e3da8622909f 0x1ed611388171035 0xf12301c83f0c05) (w 0x205e38c87498e92 0xf52400c8010a31 0x199431648518eb6 0xfc020826c90a7)) (q (w 0x21562708466807f 0x119a42bc43508dd 0x182c27186190c66 0x112212ec3d504ba) (w 0x2134317460b8f32 0x18be3a3866c8c33 0x17e2318c6490c61 0x20fc31545f990a6))) (q (q (w 0x189632486248c57 0x92c12482971009 0x192605c824e8c67 0xf52336c18b04d1) (w 0x7c127474790aa 0x125c2964799803a 0x1e260f68788900b 0x152241fc0a10789)) (q (w 0x13bc123484d89d2 0x92a42ac45110a7 0xa74000485989de 0x216e0c6826c853b) (w 0x23242ec079023d 0xbb43d0485f80ee 0x21860b2824a8f43 0x9b2431c1f704d1))))) (q (q (q (q (w 0x2196113871303e6 0x1192433c50b037e 0x206412548698862 0x17462e985d09033) (w 0x1882435c7a10e25 0x13e428c462190ca 0xdc01c808490db 0x21c604c84f290df)) (q (w 0x2600480030185 0x14f2439c03d04d1 0xc7422746198c32 0x10d423648758932) (w 0x205e1d5881690ef 0x15342a584bd03a1 0x21ee16c854a90f3 0x21f626f84f704ae))) (q (q (w 0xc6c1a587d90bad 0x89c06987608fb3 0x19443aa887890ff 0xba42a54755896a) (w 0x5a2440c1d1037e 0x202441c02103aa 0x4ec44140818072 0xcde18683369107)) (q (w 0xef221bc311086d 0xc2c19343bd861e 0x63e09e818e864f 0x6420c9c13d0325) (w 0x12142544191827a 0x5a609d8168890b 0x5aa0b3c13b02cd 0x121c263416b8276)))) (q (q (q (w 0x12a613a887e890f 0x1252263c13b0f11 0x11f4249449588fa 0x4de09b817c8927) (w 0xcba0bec3030635 0x4d40a9431b860a 0xcbe23f84b282a7 0x12c218cc3030631)) (q (w 0x120421944b188fe 0x4d609a81548867 0x1ed20aac6c90db1 0x4cc303448184ee) (w 0x12ce10a87b28267 0x20ddc1bb0705 0x159c00043838ada 0x24e2c180928003))) (q (q (w 0x6da2b3c5a5036d 0x171c14a41b78b4e 0x15b62f2834a852b 0xd2a2c1c5e90695) (w 0x17b41a545a58bd6 0xfce30783f28697 0x139a219c61d0865 0x193c27345a78c9a)) (q (w 0x139e32984e68b8f 0x14122f2c65d0a09 0x199414a45058cbe 0xfce33283f2852b) (w 0x171a2d3c6650b4d 0x174c2c845c78cae 0x16062e985808b23 0x1772049c5d30125)))))) (q (q (q (q (q (w 0x19642b345d38cb2 0x15b632c856c8acf 0x6da000c65b0001 0x19542c941b78cb6) (w 0x175e32a85d68b27 0x17622c1c6430b05 0x18442f045d98c22 0xe0e30883828bbb)) (q (w 0x422d2c6110b49 0xc3c008435186a2 0xc2e1858010861f 0x42186c30d0021) (w 0xd3c00843118622 0xd5e1ab8010869f 0x422f0c6e10021 0x1ba400845e98db6))) (q (q (w 0x17b637580108bd7 0x42303c6dd0021 0x1b8c008460f8daa 0x187634680108c23) (w 0x42321c6df0021 0x3c1ac40118d4a 0x193635a8358801f 0xd62003c00706b1)) (q (w 0x1b04326400b8016 0x10de0a0843686b3 0x10ca188c1410621 0x1af42f041398272) (w 0x178635b85e88867 0x17b22f4c6c70bd5 0x1ae430345eb8d92 0x181e359860e8bdb)))) (q (q (q (w 0x1872307c6bf0c21 0x1aec32146118d06 0x4635180108c3b 0x1b9a321c14b108d) (w 0x1c2c003800b001e 0x35406786e68c9b 0x194e2e282568c9f 0x143c40c82d70491)) (q (w 0x8ac125465589da 0x1e84135465782be 0x7141b1877a8cb3 0x196e225844d08fa) (w 0x1976113815d0495 0x13c62788185061d 0x1a618b80690791 0x6bc13482e7098d))) (q (q (w 0x61c25a872b0362 0x197e396871885cf 0xc62332c023048d 0xeb43e5468d8baa) (w 0x50c22646a3875e 0xf0405084e1049e 0xf2e3b187210796 0x16e2270c8130ae9)) (q (w 0x152a0b8c17102ee 0x10343d641778a0e 0x1a960ba88688aeb 0x109a35ac2291039) (w 0x103620685750ea2 0x14ba35bc22504ad 0x7340b446b98a16 0x1af61b7852e82d3))))) (q (q (q (q (w 0x23a360c17304b1 0x217a363c06d00b2 0x1bc04246d5809e 0x120c28a46d980ee) (w 0x1b7627e85188db7 0x1b5437342b18562 0x79429c46d58d8e 0x18ec24a46df83c6)) (q (w 0x17ba370c47d0ada 0x12522b6c3950ada 0xbbc0bb45ef838a 0x1b6e23e86da8dc7) (w 0x15c2374c1c30a35 0x1b722b8c48f062a 0x12d426946dd855a 0x1cae01884668dd7))) (q (q (w 0x7960f281e110d1 0x1122395c02f0e55 0xd1c1ca44498862 0x11fc29b47898692) (w 0xea41a144838906 0x1ece013830a8f5b 0x10ca3dac4310c95 0x10ce003800f0016)) (q (w 0x153a374c1c50dd1 0x154c29747cb896a 0x12d423948138a0e 0x1ece09d87b2908f) (w 0x217e166849f0b1d 0x11ba43fc2bb0b71 0x8142d54885896a 0x154c42f488783fe)))) (q (q (q (w 0x1b5609686d49113 0xf02445c4e90a9d 0xffc326488d875a 0x1864352488f880a) (w 0x67e315819e8c33 0x5d422688150339 0x1914258462b8862 0x1a941bf84668963)) (q (w 0x19160ba843108ea 0x11c423681f7037d 0x14bc24f84e90a16 0xe7c32648158a66) (w 0x1efc4364891872e 0x224e285852c8f7f 0x5dc3e381f91101 0x127c296485f90be))) (q (q (w 0x1f5244ac1bf0f9e 0x2c3d9489789f2 0x151c274846e9133 0x11b244dc555096a) (w 0xccc44ec54709d2 0x226e2aa889b096a 0x11ca3d7c2bd0f5d 0x166a44fc4b70662)) (q (w 0x192c2fb48a18eea 0x1c9439888249147 0x229633b853c904b 0x109a453c4ab0a79) (w 0xb3c3c747698ed2 0x67c23348a98ab6 0x67e23a843102ea 0x91a455c5510b1d)))))))) (q (q (q (q (q (q (q (w 0x198a456c13f0276 0x4221e5c3cb054e 0x95a441c24d1106 0xc02457c5c90e4a) (w 0x122421b48b18f7a 0x12263b283c4886f 0x19941244765884e 0x1af635e88aa8ccb)) (q (w 0x14da459c7630781 0x14da3a8c4270ea2 0xba42a448b589f2 0x85c10881d1037e) (w 0x1ffe25d87fe916f 0x22e10880790115 0x152625e82f10a91 0x2112336c2eb0cd9))) (q (q (w 0x22dc26b48b98ab6 0x54e0a9844c916f 0x194410a820f037d 0x18f245dc4b509a6) (w 0x18f6249817d0bb2 0x22f631387a30781 0x1d8c24783150e39 0x5e412a471d8e4e)) (q (w 0xddc23148bf85be 0x5fc134437b86f6 0x153c25584649183 0x119628c84f709b6) (w 0x14d423681a708dd 0x230e04d83bc834f 0x14aa462c127084d 0xa6407d48c7892e)))) (q (q (q (w 0xa6624c84d881f7 0x2326213842507a5 0x13e43e9c7d30ce1 0x1f52465c2c10e2e) (w 0x137446448cd89ba 0x234642c8452919f 0x17562b185d502f9 0x23a394c7290a35)) (q (w 0x58c22848d380de 0x1c8c38c48d58936 0x11b4199846e91af 0x236621a84508667) (w 0x113a46dc55509e9 0x7ac04248dd886a 0x7e4431408580f2 0x89c439881e90c7))) (q (q (w 0x237e2ad84f490e7 0x109a01ec03d0321 0x10d419947e78fce 0x152c43181d091c3) (w 0x1f32431c7a10a9a 0x2fc43047cd8596 0x102c1d888c891c7 0xaec37483008763)) (q (w 0x1044170872c8dd3 0x239620888c48e5b 0x1532473c7910471 0x7ec08f48e9897a) (w 0x1c8c3ee41fb8a9a 0x1efe15e87be91d7 0x1304476c33108d9 0x9fc0af824e91df))))) (q (q (q (q (w 0x151e25a854691e3 0x1532479c0a90471 0x183247ac4bb083e 0x212431446538ca6) (w 0x23de28385489093 0x23e632585af0471 0x23ee098806101c9 0xbea47ec55102ed)) (q (w 0x82c17f48af915e 0x1fc433a883691ff 0x14e617085389203 0x6b207dc10501f5) (w 0x125c22841058432 0x87c17082569207 0x14b41208450920b 0x1e0e0ba8782920f))) (q (q (w 0x10b2484c21f0b4d 0x125c449490b874e 0x239e47383c69127 0x19a4486c2b70a35) (w 0x22962e288a4921f 0x23a345c3eb0d15 0x2012488c3a500e2 0x135a489c507059e)) (q (w 0xe142684915872e 0x154c47b438589b2 0x217e2a9885e91ef 0x115a345c68b0dc9) (w 0x12fc26849178286 0x125c2a9852a9233 0x61c136491b8a0e 0x247e277826c923b)))) (q (q (q (w 0x92a490c34101c9 0x922491c15f0166 0x57c3ed492584e6 0xadc17d492784e6) (w 0xd341cd87fe9253 0xba435a434d8ab2 0x6fc0e882c50737 0x178235ac2170422)) (q (w 0x16e22f0c0b30176 0x22fc12c82db0122 0x8a412347ff84aa 0x9c0b3492b82be) (w 0x114422781d3004f 0x125c3bc852b09d2 0x7ac0d741d38ab6 0x13e43a8492d8366))) (q (q (w 0x294055829c925f 0x2c00786109263 0x20a2499c69b000e 0x740d449358f42) (w 0x18c07240238046 0x3243608134926f 0x16ac2d483830b26 0x8dc0e3851a9273)) (q (w 0x24ee393878b057e 0x1f5249ec3770635 0xa7c438493f857a 0x8e0e7802290e3) (w 0x6ca428c85108cd 0x62c42b494180ce 0x250e0b1882090af 0x21524a2c4b51051)))))) (q (q (q (q (q (w 0x155c27a485582be 0x13e420885368aaf 0x245625d8914928f 0x1b0a0d3c4b5034d) (w 0x1e8c1e246c387d6 0x1b0c34049498b6e 0x1b0e033883a8d03 0xf0241dc06701c9)) (q (w 0x9ec27a494b8626 0x253e116881c929b 0x21ca09cc3090271 0x154c4a2430984ee) (w 0x178605e85e090e7 0x244a32ec2730cb9 0x9fc49149138aa6 0x195628386549247))) (q (q (w 0xd3235ec5070d79 0x49c3d7434d86aa 0x1a6053806886ab 0x18aa30cc4750c31) (w 0x8ac491462b88ea 0x1a9623a86a48f5f 0x19f235ec5510d79 0x1b9a491c6cd00ca)) (q (w 0x43a4a2c6cd00aa 0x1f92087c36906da 0x3c44c436d8862 0x24439585b88fcb) (w 0x8ec11b81e3051a 0x15e43f082590336 0x5d410f85c50b46 0x70c11b45b98d02)))) (q (q (q (w 0x168c2bc85b90336 0x66a0e1c175043e 0x11d40f281e91142 0xe0a0f2c6a502ea) (w 0x96400d872b0122 0x1c84392823b089a 0x87c2ce859b0f16 0x11d40a584310d16)) (q (w 0x8ea2dcc68102ea 0x87c2bc81c3002a 0xebc27341c38d16 0x17bc1c1831909f6) (w 0x112c32d801706c6 0xb40e18629089a 0x18ec2dc819d0336 0x1a2c2d585670bb2))) (q (q (w 0x5d423a84670c8a 0x52c10f81e50862 0x5e34086a508fe 0x79628183b309cd) (w 0x13f418c86a309cd 0xd8c2f386e10bae 0xeb434643198d02 0x140c0f284e70ac6)) (q (w 0xd8c0e280170632 0x70c314844d0896 0x1a9423f86450d16 0x119c0ce802d0336) (w 0x1a04218817508ea 0x70e320832e802f 0x17520e2c1510475 0x1e4411f41e58d02))))) (q (q (q (q (w 0x14b41538319878a 0xebe25b8332875b 0xece28483ff0f0d 0x11fe26f84e51001) (w 0x6ba219c7030865 0xf6a272c051030a 0x7941e043b7876e 0x31c112825887b7)) (q (w 0x1d8c40383c08b73 0x6c43f45d58e4e 0x1d8c1e283c10a32 0x2b22ebc6810e4e) (w 0x2b634085630b0a 0x6a213fc27f1075 0xadc3dc45d98302 0x109438c45ef843e))) (q (q (w 0x32405644258846 0x10042164641818e 0x89c49243a38746 0x10b615d85188803) (w 0x5c2322c5e30635 0x1a042b141718d02 0x634080008ac7 0xa7232dc6810d45)) (q (w 0x1a042b4429d8d02 0xe0e34083828ad3 0x16b22d5c6810b55 0x1a042d445ad8d02) (w 0x159e34085668b53 0x1dea0dbc681036d 0x1a04443468d8d02 0x1b8634087fe8d47)))) (q (q (q (w 0x24e2381c6811261 0x6140d846818d02 0x156c379477b80a2 0x1ffe2ad894c8f0f) (w 0x201e05880b70dcd 0x21fe1c18599026d 0x1a32443c3830b55 0x134a44cc56d0412)) (q (w 0x15f2450c1d7039a 0xe0c2ca457d8ac6 0x102c3b24925826a 0x1c005861c9263) (w 0x133a37dc6fb001e 0x2b249cc49d073e 0x24401885a7046a 0x1c6400d80ff087e))) (q (q (w 0xf0428c851507a2 0x1d8c39387c5078a 0x24bc4a386710ce6 0x10441d5868b09f2) (w 0x254614e834a846b 0xc54048803106ee 0xf4438c84230036 0x1f143b383c50782)) (q (w 0x19c433986750ec6 0x24ca1bbc4110756 0x1842339c40507fe 0x1e6612387990456) (w 0x14b42998509080d 0x7740ed81108f8b 0x203609e880c92a7 0x24924aac27510c9))))))) (q (q (q (q (q (q (w 0x249611b82390032 0x202a065c0010195 0x244056495784e6 0x103c20585e692b3) (w 0x1fd60bf87f492b7 0x257613d826f04d6 0x1fd613787f50cb1 0x218605d827510c1)) (q (w 0x1f82479c2b511e5 0xf4135495f82ea 0x2124225403d84d2 0x258619484729093) (w 0x113a322c29d0c89 0x392013c451004e 0x6c3204963816e 0x13341a149658782))) (q (q (w 0x1c2c1f5869a92cf 0xf1423f88a28d37 0x15f4024470b857a 0xcb406487468afb) (w 0x228e05280ca8e8f 0xf024b4c16d0ff1 0x1da4180496b8756 0x25b60a582368ed3)) (q (w 0x18ea4b7c22304a9 0xc5c22645678ace 0xeac2ea4971829a 0x25ce05c827e8bab) (w 0x15a24bac05b12c5 0x65c3f049778192 0x5ec3a3419785f2 0x23fe09488fe8e8f)))) (q (q (q (w 0xbe24bcc0ab0ad1 0xc541e040ff81fe 0xf441bf88b492f7 0x1dc19b48b5882a) (w 0xe261a1808d0712 0x6724bec93d07a1 0x118429e497f8066 0x13e42ea834a9303)) (q (w 0x8fa4c1c413082a 0x12c24c2c2b3029e 0xbc441444b18bba 0x156448545dd8986) (w 0x261e11185aa9217 0x231a4c4c49709b1 0x9d43ce498b8a0e 0x9d4136479d8172))) (q (q (w 0x219e34d8866931b 0x6824c7c18d08e1 0x26320d0c0150032 0x8042d4498d844e) (w 0x1a2c05588a28403 0xdfc27f834a9147 0x12524c8c53d0a76 0x52c321823f0392)) (q (w 0x190e34580ca8393 0xa3429d49938062 0x12d443b428d8a02 0x80610382008a77) (w 0x672103c49708ad 0x16a410081e10afa 0x5c40cd868b0ad2 0x24432141718d16))))) (q (q (q (q (w 0x192a100c03103c3 0x192a281c5a90a06 0x16a2148c2550522 0x137c28a457d828e) (w 0xb6016897e90ef 0xf54017802b0339 0x4f4134402b805a 0x10d4442402d827e)) (q (w 0x2656274844e92ff 0x6fa35bc0c70d6d 0x1a6c31041bf8d36 0x1f8e34d87e28c43) (w 0x1d52162c69b0589 0x1a6c26347558d36 0x1e8634d87a0898f 0x22023e7c69b0f9d))) (q (q (w 0x1a6c43548818d36 0x196634d865890d7 0x1a173c69b05cd 0x1a6c00540078d36) (w 0x3e34d800e8017 0x205242fc69b10bd 0x1a6c44a48158d36 0x22ee34d88ba912b)) (q (w 0x218a45bc69b116d 0x1a6c49a48638d36 0x1ad634d86b4926b 0x25723f2c69b0fc9) (w 0x1a6c406495d8d36 0x1a6e34d87f4901b 0xa42325c2230c95 0xd7421542918446)))) (q (q (q (w 0x2b414e81270696 0x192a3fac01b0d16 0x36c137464b89fa 0x266616f85aa932f) (w 0x181e003800f0c0d 0x1142468c15f11a1 0x24ec492499b8936 0x56c24d8456933b)) (q (w 0x1a6e177869a933f 0x13b42a549a181a6 0x268e06982ef0ec2 0x23a24d2c5491101) (w 0x269e3e788e985e2 0x6fa4d4c4310895 0x1df42a749ab85e2 0x1f623bec4ed0452))) (q (q (w 0x137c11b49ad86c6 0x1a7c2fd8686935f 0x24940e082f88bf7 0x117c09b41c1846e) (w 0xf3c12b825905be 0xaa415985aa88bf 0x26be4d78518924b 0x26c609f813b0495)) (q (w 0x23c64d889a711e1 0x15320fdc2f103f5 0x2a434349b385e2 0x4ac41d49b58cfe) (w 0x154c4d38812936f 0x1e841628780934f 0x3543c2478185da 0x83c10a81be8f0b)))))) (q (q (q (q (q (w 0x255a0d6c1ad1373 0xb940df49bb82be 0x7f417b49bd85d6 0x13640f887ce937f) (w 0x12741cf89390a5a 0x26e425e84d49383 0x14b41b382c70f9e 0xd9e283849d0a56)) (q (w 0x25ca4e1c15712ad 0x1f402149738256 0x254c29849c58302 0x44410687e292a7) (w 0x8361d08071011e 0x271e36383270711 0x19fc05a80bf0c21 0xacc0a782369393))) (q (q (w 0x273615485aa9397 0x13424e7c0311145 0x20a4e8c4b5042a 0x2c30340838406) (w 0x2476113891c8c0f 0x1f4622882a70fa1 0x6fa4cbc185132d 0x26f43cf49d3854a)) (q (w 0xb3616689d58f9e 0x275e02880d101c9 0x18724ecc1e7026d 0x1f4230ec0d901b6) (w 0x6b23e8c24f10b2 0x199416387cf02fe 0x6ba4edc15d003a 0x1d8c4bd49dd8312)))) (q (q (q (w 0x23c0ea816a92f7 0x17fc0df41d58d8e 0x1b7c17c49df937a 0x26f43f189528dbf) (w 0x13a4277827105d6 0x1dec17284c692a7 0x14f2172c78509ca 0x1b12263c7e113b2)) (q (w 0x139609d86b1101e 0x206416289bd1181 0x1b9a358c2270492 0x1a72460c0db01b2) (w 0x104439f89d9909e 0x2786208873f0d26 0x9a40bf82c50801 0x1e06113870f0f02))) (q (q (w 0x1b4a4f1c3130685 0x1ac44f2c6d111b6 0x12a434e49e789ca 0x55435049e98e1e) (w 0x284128862102ab 0x27ac2aa886293d7 0x27a4407881902ba 0x218e20480a1044e)) (q (w 0x1b4c4da85551345 0x27844f388630da2 0x1b4e05084e50812 0x284358c4e50d61) (w 0x232410083d890c7 0xf9c13f86fd0246 0x1ab434e80a701a6 0x1b4c12883ab10c6))))) (q (q (q (q (w 0x239437f42018142 0xbac134427f8d5e 0x21b413f87cf02fe 0x1c9c3098863109e) (w 0x31438c86050e46 0x8041248621054e 0x1b4c05084e5044e 0x1b441f586868403)) (q (w 0x552100c20104ff 0x5fc432826905da 0x203c124815d058a 0x55611382510f02) (w 0xc3a176c64f10d5 0x1b4e21b84f30136 0x1e841848269030e 0x5744f5865510d6))) (q (q (w 0x5544f4880f1032 0x27940508227124e 0x55605084e50402 0xbac4de82c51385) (w 0x614460826f0403 0x1ac405a80bf0dce 0x122447242eb8d8a 0x13e438544898756)) (q (w 0x92440c89d48cab 0x1c1c21886550e1a 0x1b1411388c1123a 0xeac32e89270e0a) (w 0x61413646558d5a 0x34c05d80b30dce 0xaf4400470b844e 0x276c460480189f2)))) (q (q (q (w 0x200438686c5044e 0x1e7c4e948638756 0x55c04b89bd10ce 0xb3433289570186) (w 0x1b1411383bf10c6 0x1ab4400870d0e16 0x55417586550756 0x614460826c812f)) (q (w 0x1e0405a80bf0dce 0xb3604b86c5044e 0x89c3b0865d1181 0x1eac334846485d7) (w 0x205c2fb87a30812 0xa9c3e7870d078a 0x1c1c33286c50756 0x9a40b6817f030e))) (q (q (w 0x31404a80c305de 0xbac3b08227077e 0x25c38782cd0952 0x1ac204bc22702aa) (w 0x80413442cd8172 0xbae11382c502fe 0x104421244658d06 0x213c1a1861d071e)) (q (w 0x1ecc1868269034a 0x89c06280db137a 0x119440d88ad02ae 0xb3435880b5017e) (w 0x4f410041a5812e 0x89c0d2881f04da 0x5fc0e841a5812e 0xc44187826909e6))))))))) (q (q (q (q (q (q (q (q (w 0x55c06d89bd0bd6 0x2d411382eb1036 0xbbc0164201817e 0x21aa016c2010d92) (w 0xb142f5881b02ae 0x2194136813d030a 0x279c05a80bf005a 0xb604b8227034a)) (q (w 0x69611388191379 0x5fc0c387710da5 0x5740d2830904d2 0x89c493880f0492) (w 0x8c4de41a5812e 0x259c0d9402384ce 0x230c1a9894d066e 0x8061e6843709e6))) (q (q (w 0x99e22b82f31089 0x80414d87b105ad 0x80611383bf04ce 0x1abc244884f0dfd) (w 0x61c3e7820084cf 0x94011826902fe 0xc240815d003a 0x69404a80df0186)) (q (w 0xb404b8227077e 0x26c406980c2803b 0xefc00e800d000a 0xfa437d4005805a) (w 0xd5c1a783510912 0x4605d80b30022 0x99c1d588010cfd 0x26443384f2803b)))) (q (q (q (w 0x26ec0618157086e 0x743e784811036 0x4f40c286210022 0x1448e886504da) (w 0x25c1138155077e 0x1f3c3194011805a 0xbbc350401d8492 0x1ed2012c0b30047)) (q (w 0x10cc23f85f709ee 0x17a41e2845509e6 0xd3c1a8830b0c1e 0xeac278831106ae) (w 0x30e1368185027a 0x9406180bb0045 0xa5c3e781bf03b6 0x7448e82a7048a))) (q (q (w 0x207c432826d027a 0x21c42f54023844e 0x55c21b869b037e 0x8c240881b1376) (w 0x9b409e8185003a 0x1448e881f10ca 0x55404b802d0022 0x1b42002c27f044e)) (q (w 0x14008c27b04e6 0x761f3869c800b 0x8e06680d10dcd 0x9620889010e31) (w 0x1bf2016c10f064d 0x3140128097803a 0x11ba061c0050dae 0xfec32640df8972))))) (q (q (q (q (w 0x1a7405c89b6821f 0x239437e40c38186 0x1a7433483e70ece 0x30c35682bd0a32) (w 0xd3408740c389f2 0x43e2ac890b0746 0x5560df81d10735 0x10e40978419021d)) (q (w 0x43e061870f0a26 0x57438a892d0589 0xfb436280670046 0x6c2097c3cd077e) (w 0xfb20c3c20f0302 0x4bc1e683bf12e6 0x10843a2410f821e 0xf0419489e2825f))) (q (q (w 0xe3c391829307aa 0x146c39486610cce 0x69609383ab057a 0x146403484db02a5) (w 0x10ac31286690ada 0xf0430a85fd0f46 0x54e15e81270796 0x1a3416f820305f9)) (q (w 0x186c30985d10c96 0xe3c1d4842b0cfa 0x119c0bc868c8403 0x182439386310562) (w 0x1c1c19483d50c0a 0x10fc10088bb0686 0x256c2c981530626 0x6942468491091e)))) (q (q (q (w 0x23241d88409081e 0x49c36281950756 0x7437e8067057a 0x1a2c061870f0d5a) (w 0x1436b810f0d3a 0x15a418b81528187 0x1244247895b0b26 0x54e207840b0756)) (q (w 0x1d9c1e287f50781 0x146c33386690526 0xeac205840f02a6 0x12c0414153857a) (w 0x8042bf85ab0702 0x41c1867d071e 0xc5c47d84910686 0xf2c41f851b0626))) (q (q (w 0x16043b187270ae2 0x136c27d84fd0652 0x1f541ec861b0c2a 0x6541d58153084e) (w 0x1bf403382bd024e 0x1a7434586ad003a 0x32406380c5021e 0x12e00286d70186)) (q (w 0x2ec12285d90dcd 0x8a041c0e50166 0x30e16789730e2a 0x1c3c20486c510bd) (w 0x49c1d588c90822 0x1b9a087c0c30d5a 0x20c05980bb00a2 0x25ec4c840839076)))))) (q (q (q (q (q (w 0xddc3fe861502a7 0xb84472840d0822 0x19320d2c1270756 0xd9c48a8201883a) (w 0x6943878553134e 0x4c433e8069053a 0xa9c3e7820f0106 0x1ab409386c50756)) (q (w 0xa740a940838186 0xddc3fe80a70c2a 0x1224472840d0822 0x54e09383ab05c2) (w 0x12f4203841d0a99 0xd9c3e7808305e2 0x54c38785530d8a 0xefc21080c30d5a))) (q (q (w 0x101c20e89a48107 0xd9c0418813034b 0x31436285531112 0x3240a9870f0a0e) (w 0x30c356810f018e 0x1c62041c3bf0842 0x1a72061c4110e5a 0x1b5c34580970106)) (q (w 0x12e002804b0e1a 0x16c0fb81f10351 0x275c17886e70a9e 0x43e3b1872e8107) (w 0x8a416b81db08a1 0x144c0af824b10b2 0x193418e88d08353 0x4ac041841f083a)))) (q (q (q (w 0x1b1412782c50f5e 0x57c05c824b09da 0x57c0d4824e8107 0x6cc16f89be8353) (w 0x146c1b281cb0d1a 0x164433481030562 0x18043d180510ba2 0x28405d883f0dce)) (q (w 0xec4464840f0352 0x20c35682bd024e 0x1a741d5815f0f5e 0x198a041c0250e1e) (w 0x103c3ae41cb8626 0x146428d836501da 0x19a40818101118a 0x1d8c3d185910c2a))) (q (q (w 0x28441f89310c02 0x1ab415e81270352 0x314063869d12e6 0x1a2c1d580970106) (w 0x12c38280050dae 0x13602686d88107 0x1142076c2cf0c91 0x93c42c88f10a4a)) (q (w 0x12940df410182be 0x27143e788551256 0x14439183d50652 0xf1437380230bee) (w 0x1b141d580a10176 0x40438741a98f5e 0x49c46484090822 0xeac07686ad0352))))) (q (q (q (q (w 0x7437e869d02be 0x240a080c70d0e0a 0x6fa0d4c15f10b2 0x10bc49582459042) (w 0x5b40c084670f9e 0x109c38383cf035e 0x1443d5861513ba 0xf1437385f70ec6)) (q (w 0x49c0d480a10176 0x1bf43d786c50756 0x57c07686ad07ce 0x20c38681010d3a) (w 0x912025c04b0e0a 0x7ac3e7892b10a6 0x552028c1af0366 0x1d1c14e4083858a))) (q (q (w 0x93a05dc7110696 0x256a076c0b9058a 0xfac02541018ad2 0x60645e844c82ab) (w 0x1460af87a900a1 0x19120d4c5c70ccd 0x16f412b42458066 0xcb40bd825c84cf)) (q (w 0x9ce427804a84bb 0x19c432283170795 0x104417a883706fe 0xb3611a80c9018e) (w 0x19c439386dd0bad 0xb3425784f9106e 0x104411a80c70192 0x1a2434583ab004a)))) (q (q (q (w 0x1a4c34f8695000a 0x1a82012c27302aa 0x12c012823591b6 0x324464402582aa) (w 0xeac051812702a6 0x15443d341538822 0x12c46f802484e7 0x8a40ab81be804b)) (q (w 0x132114c249049e 0x1eac05d404d8426 0xcac1eb424f8e46 0xf1405087d0859b) (w 0x1c5c33887630e4e 0xeac17084f90822 0x1a2434f8693046a 0x554002884f02be))) (q (q (w 0x1fba11ac0250096 0xb8409286930822 0x19e432b82a71392 0x1a2435086110f32) (w 0x17c03283e502be 0x8d4028827300aa 0x5540258005004a 0x9630583c0800b)) (q (w 0x1452002c00504fd 0x943d184db0cd2 0x12e24783150782 0x6540aac3f10d39) (w 0x41211ac0050502 0x4160ca867d1246 0x1452139c4730e0d 0x180433583c1135a))))))) (q (q (q (q (q (q (w 0x12ac4b0870685af 0xfc411a868685d7 0x14fa002c195000a 0x18243f886310cea) (w 0xcac20a84ad07a2 0x126418e8456846b 0x80620f820085e7 0x1e52187c2e91371)) (q (w 0xb8c36f434d82a2 0xd3e3d1890e85c7 0x11ca1a8c32907a1 0x157c00e43538956) (w 0x6cc265845686af 0xd9602f81610642 0x267c0ad83410f61 0x58419084568703))) (q (q (w 0x2c18e83428737 0x1b9c4a2803b00fe 0xe8e3c5899c8077 0x8dc36e82df0d01) (w 0x15e4393893b04ae 0xadc30686050b8a 0x15e40e043cb843e 0x15e44ce41c18ba2)) (q (w 0x1c0a1ebc60d0c0a 0x169411c81390e8e 0x169c2ea86310fe2 0x1054209878b1306) (w 0x197c2de85c10b86 0xeac27c82e104ae 0x1cba09cc21f056e 0x25721fdc5b70f46)))) (q (q (q (w 0x111c4864413937a 0x1e2c3938663046e 0x40220ac21f056e 0x9641ea87190066) (w 0x2ac20a85bd0c0a 0x1b5c10f84e1014a 0x1b941d580c501a6 0x2242019c69d056e)) (q (w 0x150c27988a10776 0x1b9c117826b0a82 0x1dec0d9843702b2 0x1a6c10a806705ce) (w 0xe52080c6c504f2 0x108c2fa84258252 0x1c442058703084e 0x2941d580bb0e8e))) (q (q (w 0xdf412240bb8156 0xeac1ea871904b2 0x1d3c49e8422848b 0x15a42f1837d92b6) (w 0x2ec12280c90e06 0x185431680a50156 0x105427085bd0c0a 0xcc08086d7043e)) (q (w 0x1b941d587050096 0x1c3434e82b70ac2 0x4061ab86fd000a 0x1a7401180e106c9) (w 0x8540ad8940885f 0x10ce36282790d36 0x6b444881610075 0x47c07880f301de))))) (q (q (q (q (w 0x96416c816d0236 0xcb41d185bd04ae 0xf2c38c83d50812 0x1b1437281950756) (w 0x138405580a50872 0x87c40886ad056e 0xd7c1a783c08077 0x70416b41ad86ba)) (q (w 0x118c23484db04a6 0xd1c0d68423079e 0x18b445f80bb065e 0x191c38885bd0c2a) (w 0x32438183d70746 0x10e437281950076 0xadc27080ab014a 0x1a741d5812b00ce))) (q (q (w 0x1410f88110d5a 0x80432881be8077 0x60c19c82f3133e 0x12d44bf853b0346) (w 0x4ac41d803b0e0e 0x138440880a10d5a 0x10bc21986d7043e 0xadc29a869d0202)) (q (w 0x1b1438686fd0ac2 0x1c62080c357000a 0x68e208886d0fda 0x15aa122c21f0489) (w 0x21b401886671146 0x96615b83ab05ea 0x169c11b84410a2d 0x96216bc78b0e4e)))) (q (q (q (w 0x10440d1886d0f6e 0xd1e1f581008673 0x10be1a383570d25 0x96615b82590345) (w 0x10fe00282510f86 0x1054338883d0f85 0x1a54002843f0d12 0x10fe0808347085e)) (q (w 0x122201fc03f0619 0x1e4447944418152 0x1d92226c21f0ff6 0xd1c34f44558822) (w 0x187221fc43f08c7 0x40421f827b06ca 0xe04209446586ae 0x10fc23286bb04f6))) (q (q (w 0x1a821abc3570202 0x9ec0d188db01a6 0x18421c0c2b7018a 0x13bc11784530642) (w 0x56c1778761132e 0xd1c35086830d36 0xe0413d825104b2 0x14080843f06ae)) (q (w 0x64e0f5819284b3 0x19da1a3c1b3035e 0x20f401781c18382 0x87c2f780c305c2) (w 0xbe15b84e1014a 0x10bc1f586890f86 0x140ca82590d16 0x118c21f84390202)))))) (q (q (q (q (q (w 0x9662b384928203 0x4e412b82d70b79 0x87c27c82b70756 0xba42ff413985c2) (w 0xeac025803285af 0x3841a34033800a 0x1c6424d84090eaa 0x1c141e5839b02c2)) (q (w 0x34403386c50066 0x4e438780230026 0x1b5c27080a50dca 0x1415b80c501a6) (w 0x20f2009c70d0202 0x1c3a019c86d0e66 0x224209cc2b70672 0x1b9c26c822f0ade))) (q (q (w 0x6cc3bd815903ae 0x10cc1738215086e 0x19c36282790d36 0x15a42ef837c82b3) (w 0x2ec12280c90002 0x16f430286150c5a 0x2941d584150096 0x12e15b84e10156)) (q (w 0x14ec25a85bb12fd 0x12c382803b0e0e 0x1ab4050812b1076 0x56436b844d09c2) (w 0xadc37281010756 0x14d4009870d000a 0xee4be84228027 0x1a743a280130271)))) (q (q (q (w 0x1362009c0050e1a 0xf940094139873e 0x75e194834282b3 0xb9e00981011299) (w 0xfac349804b0d11 0x12e002868b0026 0x1a2219cc3eb0d25 0x6a42fd435787d6)) (q (w 0x165c2de845f10fa 0xcb420480010746 0xeac1e583d50e32 0x2ac052821f0466) (w 0x13620d4c2b709c2 0x22041d482190936 0x4a420481fb0cf2 0x6b421584230246))) (q (q (w 0xe8c30a862d0176 0x6a406280c907ae 0x1a0c34a86970d42 0xbc27080a507d6) (w 0xeac19c8357043e 0x1a2c0098101032a 0x2ee0258005056e 0x1a543508435034d)) (q (w 0xce41ab802f07d6 0x4c0ca804b0176 0xb9c0ac80050d16 0x12e1f5869e805f) (w 0x1a52009c02f0026 0xcac4a8402f87d6 0xb9437340bb865a 0x4ac41d89750162))))) (q (q (q (q (w 0x1104356810181a6 0xf9c00281598dfa 0xd0c078802c8353 0x1f8c26689b90082) (w 0xb649681b3035e 0x16bc0d8872512d1 0x50c0b5823b042a 0x28405886e7005a)) (q (w 0x314095883b12ea 0x6a436b821f0186 0x8cc1df84410d5a 0x19c3628013000a) (w 0xb61f386fd0872 0xd9432780c30dad 0x5ae1f380c50dfa 0xffc1e0889113c5))) (q (q (w 0x12ac23082728353 0x20ac29e816d0652 0x18143388255035b 0x20ec05085650b7a) (w 0x1b5c10f82e10256 0xeac22086ad02b2 0x5ac1f386fd0822 0xb6002802d0e0a)) (q (w 0xaa412e87030471 0xd2c2c185e505b6 0xeac3c5897b0b4e 0x1410f80130a26) (w 0x10d41a341598862 0x564133416b88a6 0x1c3a0acc005043e 0x4c016825d8aa6)))) (q (q (q (w 0xd4c383402d8d3a 0x14f40b682ea84cf 0x4c2ae86fc84e7 0xb9e18b834c85cb) (w 0x972175c703053a 0xd1e17280130822 0x131c2fb846111d5 0xeac1bb83c10a7a)) (q (w 0x165c17081950ff2 0x2ac06180c90002 0x16f21a6c005014a 0x22321a9c3ab1166) (w 0xd4c1a685750c5e 0x1fcc3ee434d85c2 0xddc11a8991098e 0x140ca83ab0696))) (q (q (w 0x41410c81d4846b 0x1f24094816d0cfa 0xfbc27f840d1122 0x165c1a68315046a) (w 0xb8406487030002 0x8cc2a9870f0186 0x4ac03386e50026 0xb9422686ad043e)) (q (w 0xeac016869d0f1a 0x1405580a5068e 0x194c38c41058872 0x10c40bc850283ab) (w 0x185412a89cb0076 0x1d8c2e285790e46 0xee10f86010bee 0x20ac29e8461098d)))))))) (q (q (q (q (q (q (q (w 0xf020bcc7230e62 0xd4c3fc81790bee 0x87c0ea80c90756 0x5e43fc43538e1e) (w 0x108c30d86130b8a 0x1c3c1a981e506ba 0x42cb81950aa6 0x2ac10f81d50192)) (q (w 0x9720f2c0a50dca 0x1408281e505c2 0x1a74016878d0026 0x5e2082c34705ca) (w 0x171400087f90b2e 0x1e5430085f702a2 0x32417083ab078e 0x8d20bcc0c3018e))) (q (q (w 0x165c14e831505c2 0x140bc83170002 0x31c37280c9032a 0xec1e241e58186) (w 0x15a42f181e50077 0xeac0bc8317053a 0xb843728005032a 0x79606180c70192)) (q (w 0x181433881ad0ff1 0x1c3c170810f0b7a 0x1417280130aa6 0xd1c016869d0f1a) (w 0x4a4180402d820a 0x5ec19685a0820b 0x9762a38706835b 0xb7c44342e5835a)))) (q (q (q (w 0x272c122874705b6 0x15e439187ab04ae 0xf0430085f70b8a 0x1b8c36b821f0dca) (w 0x2941d5802d0026 0x15a2122c0050156 0x91418a895b05ca 0x141c37280a50156)) (q (w 0x1c3c37186d7043e 0x102401680130822 0x5da122c3ab000a 0x18042e2825705b2) (w 0x1b5c10f83ab078e 0x1c3c00984090dc6 0xb96002802d0822 0x1414075809309cd))) (q (q (w 0x5640d682db0ad2 0x4c28983ab0862 0x163412e8005043e 0xc5c4ad85a50b06) (w 0x113412282e5062a 0x102c20786e50756 0x1c3c37186d70a0e 0x102401680130822)) (q (w 0x22fc1974093800a 0x1c3c2a387070e6e 0x18042fb85c50f56 0x191c1a583150782) (w 0x31c175821f0dca 0x1b5c04983cf0192 0x102c38785070dc6 0x10243a28411081e))))) (q (q (q (q (w 0x1b9400980050756 0x235c2fb4093805a 0x56609586ac81d7 0x402122c70f0882) (w 0x241412ec6d70f1a 0x110430686ad0b8a 0xb96002870f0e32 0xbae05082790d85)) (q (w 0xbac00280a902b1 0x21cc3834159902e 0x2940558383035a 0x205c10f86e50756) (w 0xb7c2bc89cb0b56 0x75430682d905b6 0x56436b821f0e32 0x1a74009800505ca))) (q (q (w 0x1faa0acc0970126 0x15d409486750f12 0xd3418a8235081a 0x166438185f505c2) (w 0x1405280ab0706 0x836202820c846b 0x20ec3c680c90469 0x31437280a1048a)) (q (w 0x1b5a172c0050e1e 0x1104356810103ca 0x1e32175c0050e1e 0xbac172870f03ca) (w 0x24e410041e585ca 0x141c2a384b505cb 0x12541af842285d7 0x6043b1814f0c2a)))) (q (q (q (w 0xdea012c3c1004a 0x184c30484230c62 0x53e1a5824f0e22 0x4a430987890845) (w 0xca43a783d90e46 0x53c1f788910686 0x10c40128313062a 0x144c1d582eb0e0e)) (q (w 0x29401686e50026 0x18fc2fa80050156 0x53e16d8998804b 0x1c0c0f280670049) (w 0x31441d878d0192 0x4ac00286e50142 0x9600280a90d5a 0x5b41e285f910d1))) (q (q (w 0x19c25981b10956 0x127c10a89d10e0e 0xeac36b878d0d36 0x26144e641818d8a) (w 0xf1430085790472 0x1c1c08785bd117e 0x31c173838305d6 0xeac0c0821f0192)) (q (w 0xb43728013000a 0x56401281e5018a 0x9634e8093012e 0x14bc3f182f10a95) (w 0x5aa049c5070d8a 0x3840b0805b0642 0x1c1434e802301a2 0x104438786e3004a)))))) (q (q (q (q (q (w 0x1d14204802d0026 0x586252858e82b3 0x7ec16b87e3037e 0x1ab4095815902d7) (w 0x1c3c37186d7089a 0x141d584090822 0x1a7401686c50026 0x5663a280250e0a)) (q (w 0x1ab20c0c2451075 0x1d14002844104ba 0x13bc48141e58d3a 0x34c4d0876102b6) (w 0x1b5c3c681e50e1e 0x1c1434e86c50026 0x704365415b804a 0x231c3bc84f7054e))) (q (q (w 0x6540e0c2e1043e 0x1c1401686e50026 0x31c0648159004a 0x56c3a280050186) (w 0x1f8c4dc891883cb 0x26e41c241fb8592 0x7ee24b81fb1126 0x8e620283ff0c9a)) (q (w 0xb4362801303ca 0x113435680250e0a 0x7961d5800502b6 0x24c29584a30401) (w 0x21ec0ea40938a0e 0x1014100816b018a 0x79438785070126 0x87c22686ad0256)))) (q (q (q (w 0x141d5815902b6 0x1a7401686c50026 0x6fa012c0250e0a 0x9c4277822d01be) (w 0x2654295402d937a 0x1c3a049c4a3063a 0x56620484110dc6 0x56e012855b0025)) (q (w 0x16aa0b5c3eb0d41 0x75615982a9117e 0x15944708671114d 0x10443a241e58d2a) (w 0x93e14288de848b 0x97601280130e82 0x702164c3eb0049 0xbc0e0c1fb0ce6))) (q (q (w 0x1a2406180c9046a 0xb24341867f0ffe 0x56c0128013032a 0x1434580a9014a) (w 0xd5a0fdc25d048a 0x4c01282358ffe 0x9761f58696848b 0xb264c8834906ed)) (q (w 0xd1e14e84110c8a 0x1fc42e28675098d 0x16641a387dd0c1a 0xb9c0bc8383062a) (w 0x97427a828503ca 0xb8420881950756 0x97606180c70192 0xc542ef803b0695))))) (q (q (q (q (w 0x5e4000829d0ad2 0xb8420883ab05ce 0xee06180c70192 0x19c43fc89810e9d) (w 0x7ec08785bd0c0a 0x143a282e10822 0x1d14122825d048a 0x56c01280050d16)) (q (w 0x107c303425d83f6 0x9740b54347883a 0x107c440425d804a 0x14b4339849f0693) (w 0x141c2a487e30a5e 0x12941a4434d8d06 0x1f8c297852d0ce6 0x24a1a4c6830a0e))) (q (q (w 0x107420f89330ce6 0x24e1a482f111fa 0x9741f5834d0cfd 0x9400983ab089a) (w 0x16002824502b6 0x6b2009c46b07a5 0x1e4c1e2415b8192 0x16dc3d187fa835b)) (q (w 0xe2c1c68118848b 0x1c941484119898a 0x1e2c39081c884bb 0xa461d587648393) (w 0x1c6a1a4c4e30f35 0x104440b435381de 0x1f3c0b0888086cb 0x8fa0b0c17705e2)))) (q (q (q (w 0x20740df4177848a 0xdde0c5802c848b 0x135a1bec3eb0d09 0x12dc2674381896e) (w 0x7121c2c64d1122 0x6fa0e2c0ab1292 0x148c088407d80fa 0x86229844f0042)) (q (w 0x4e06481730025 0x1b9c0b9c05d12c5 0x9bc135818d045e 0xc5c1a481c48737) (w 0xd1416443498156 0xb2605587030c8a 0x8619080b70041 0x1b9a1d1c05301c9))) (q (q (w 0x59422943cb80a6 0x130c23743cf8642 0x18c44b8801687af 0x16f42e087210ae6) (w 0x5e10f814b0862 0x916138818b0489 0x1c432683990da9 0x43408880f301de)) (q (w 0x104e1d389888733 0xf5e0df880d07ad 0xe0220ac31d0fbd 0xa1c27a4381872e) (w 0x26443ee442f87d6 0x6fc33986b88867 0x10fe34184b9096e 0x14b433984e9075d))))))) (q (q (q (q (q (q (w 0xcc440a43af8a66 0x1b14284851f0c9a 0x14cc1ff838488bf 0x12d424f8934870b) (w 0x10bc34186a11156 0x98c122446387d6 0x14bc339889f04ca 0x10fc19984e909de)) (q (w 0x110433f868309ea 0x10fe1f583e50d26 0x19fc21f849f075d 0x10bc34386930882) (w 0x14ba1d7c3eb07ca 0x6fc326850b07fe 0x1e3c36284b9096e 0xc9c03d8132887f))) (q (q (w 0x7ac10d80630686 0x193426b889f0662 0x117c29783ff1122 0x1e3c1df849f087e) (w 0x1104356878f070a 0xebc368869d0e8a 0x118c175870e8267 0x127c0df41338266)) (q (w 0xe1617481be8437 0x22ac43985dd093e 0x5bc14685aa875f 0x19d43fc82371396) (w 0x18343f885c50af2 0xe0c0d682c90fba 0x4c170814b038a 0x31c1d5821f0822)))) (q (q (q (w 0xbc38240138186 0x7161fd823e805f 0x1fdc131833b108d 0xa3625a8873126a) (w 0x8442e881050cf1 0x1f74420860d03fa 0x62c23983290676 0x110433f87e30972)) (q (w 0x1a0c343828d0d42 0xfac27a842f0e8a 0xdda082c2a70756 0x1ab43f182d101a6) (w 0x212a146c6c50882 0x18c1d482c98422 0xb843b581290cfa 0x1b5c3f1812b043e))) (q (q (w 0x1d14220828d0d5a 0x52c34e82eb0e1e 0xa9c08286c50da2 0x912017c133005e) (w 0x62c13081bf0a16 0x1b1406989bd005a 0x1c3c34e84410d5a 0x156c2ae86fd0aa6)) (q (w 0x4ac4de839a805b 0x1ab401686c501a6 0x154c387869d0882 0xb62ad855d0dfa) (w 0x44407980750c99 0x1d92082c88f021a 0x134c10b867d0252 0x4ac0828397096e))))) (q (q (q (q (w 0x1ab420883ab093e 0xc432241338882 0x19f409487fd1192 0xe5c25b84d3042e) (w 0x294095810506ea 0x11641d581330156 0x110435684110dca 0x11c2099c49f0d3a)) (q (w 0x193c19a818d123e 0x4cc07180b7100e 0x1a7422086ad005a 0x157437e85530e1e) (w 0x1cc4219402d8ab6 0x8ec14e85af0e46 0x31c10f83ab05ce 0x2de20882e10cbe))) (q (q (w 0x3bc071c05d0795 0x4e00986d68267 0x1b943848459005a 0x157437e85530e1e) (w 0xbc2ad86d10e0a 0xb41468012805b 0x1c1437e870f0d3a 0x154c38486e50da2)) (q (w 0x1164017855b0aba 0xb62a982ea8027 0x1342017c4b711d9 0x253c0df424583d6) (w 0xbbc47b841f06b2 0xffc3c785070dc6 0x127c2ad85070a5e 0x97c27942619156)))) (q (q (q (w 0x101c1fa83f711fa 0x141c29782610d7a 0xefc27a827d0d42 0x97e210855b086e) (w 0x5ac3d283eb050d 0x97e009874504be 0xac38c81e10789 0x189c2d187230f46)) (q (w 0xeac20886290c3e 0x4a410b867884c3 0x12ac25f8751037e 0x133c26c84f70a16) (w 0x984225848d0a5a 0x10c40a583970692 0x1a0c33f867308ea 0x156c1d586970d2a))) (q (q (w 0x14da146c4410822 0x1cc442487dd08c2 0x135c30f81fd0e46 0x6fc1cb84bf0896) (w 0x1a0c49984750862 0x10441d5814b0d2e 0x13dc284850b0d2a 0x14bc246849f093a)) (q (w 0x9f4128828d0a66 0x4c3a2855b09ea 0x156c217425f84be 0x156c12f842e851b) (w 0x94414184f484bf 0x97c217855b0693 0xd34350425f8ab6 0xeac29483ad136a)))))) (q (q (q (q (w 0xe6e25e893486ef 0x26d435086830fc6 0x112c3148579047e 0x127c34b84750862) (w 0xf2e0a582a7091a 0x1a821bbc3770a55 0x52c1e583770a0e 0x156c27a827d0d2a)) (q (w 0x1f8c168839a86ef 0xf2e23a89a88737 0xeb42da848d0c4a 0xdda1fbc14b047e) (w 0x9821bbc25f0026 0x12fc26742618156 0x14ac339839707f7 0xfdc13083cb091a))) (q (q (w 0x110433f814b0756 0xac06543f788ea 0xc5c11087230ae6 0x1e6c47c85af0b6a) (w 0x10441d5823f102e 0x91211fc68b0296 0x844363424583ee 0x48c09486790752)) (q (w 0x36c06c88c90c22 0x14841228271018a 0xb444de83f709da 0x1a5c341867f0fc6) (w 0x156c1d584f504fa 0xa9c220841104a2 0x13d413e869487ef 0xddc3a2855b07ee)))) (q (q (q (w 0x97e146825f0026 0x161c17d876d1045 0x97c13f428d85c2 0x1e3c10086e284bf) (w 0x154c15a83778d5a 0xc660a583ab0632 0x1b4418c80a906ed 0xc6612f85530e0a)) (q (w 0xe6c35680a902ed 0x1b141d58319054e 0x97c36887050296 0x5de12f870f0aa6) (w 0x5c418cc2210359 0x1e6c18b82b30552 0x5c623a84310296 0x5c411f84df0359))) (q (q (w 0x205c2ce862d0e56 0x11d40a583ab0aca 0x1f720b8c4110862 0x784018872b0eb6) (w 0x41c4de876e847f 0x18c03d808700de 0x8fc46481290cfa 0x14cc1ff88910c9a)) (q (w 0xf2c24680d30256 0x1a740b880ab04c2 0x104422086ad0f1e 0x52c36287090756) (w 0x1d14128843108ea 0x2e3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,761166618121920597),(3,119860593524869),(4,954848893111279751),(5,119860593524871),(7,119860593524883),(8,101717107875892),(9,626467483757011201843094265897),(11,770030140307300700825265283113),(14,2031841),(16,5213205735017699649397080919842949),(17,136349710737540),(18,9150346227178059522133),(19,8707894651362471149736),(21,846840451219166216171825692679),(22,140204713115879),(23,15503999183),(25,4686035998007800332343),(29,1416241616613740103339403075900731061398994964),(30,69520245219352135872135336),(31,60150848751903525773131908),(37,16913473660),(38,6383334645811997974663),(40,9335083926778918805640),(52,250089580634849888059726635013),(62,837764099563708551),(64,113260906021007),(65,9408654724793481052317),(66,6457112614906776092808),(69,936844940499099788),(73,77380661434361469344129176),(75,2031712),(79,7748447747163028619411),(86,19949194611137382822494212),(91,11601851323299758926556389393315879047665710956550),(93,2150190460839210870385628521054212),(97,4685909891720541560854),(101,2435213424755130548228),(111,127008761045158),(113,136349710696585),(117,1535779155819012118),(118,55617266207344130883035289),(125,981888633421389970),(127,11806195456741503901717),(128,9150413823508030398617),(130,626472620880123856324564066452),(135,229254013558804),(140,76775608129641511350698134),(151,225),(153,1116979029653790857),(154,10773348923201055662084),(155,10847144907794660253702),(156,140753327726768),(167,1819512527802261548),(169,21103644618596734156301656859059920917),(170,136351857410088),(172,77380587624830883626475607),(173,3800421137435417001991),(176,77380661434350473758285986),(179,810742502202318980),(180,1026918033095172228),(181,17047691390),(184,2854839792377125167303917021765567844496875561),(185,6789122481387425939589),(187,5132014185696784582573841227358249),(188,1416234810301726839448864548010525579949703188),(190,1459221259950268420),(192,345768094591924648322981725776511136079925),(195,828758550046113927),(199,819750800968704134),(200,1035923583082487942),(201,1035927981732978822),(203,792375319181330021054232731685),(207,31133566412661804285370376),(208,10920940892388331790341),(209,38388006895679902000316438),(210,42540468498603966751884245023749062812),(211,140204444541154),(212,6896645737863001515347799857340498),(214,3136315816840482029588),(219,1769972931565568044),(221,9445804942310728138925),(223,102266259734690),(224,12857055410932861375252452066854799989369339051371380074496006),(225,1783494729120989230),(226,3210116307782694371348),(228,8458666062551884109352313714712596),(229,1878109354898137148),(232,1148555905367113890),(233,9335174023513095176360),(234,1000349247404781043806372274226),(235,114362363740231),(240,243207025671061508),(242,338959621994873725807108179561842047696916),(253,51081801829151545802530837),(256,140204377366732),(259,139103590449316),(262,5131957236223072967631589717713032),(269,1139541010336301218),(276,56826302738953897734586516),(282,139104932405302),(284,633901773822821832425634807965),(287,172880724449112798089225266716009757319172),(290,140753327480999),(295,139104932405401),(300,32947139744644019507281964),(302,15237452002731508555814),(303,626472923923199467674380443689),(304,485944323567143996809849141547726381809685),(307,1117001570380013670),(313,945861148100779050597792333863),(319,1474612),(321,136901613240372),(326,4685896366076239069216),(328,3579091736499086163988),(329,3449173),(330,126035017979635242799349786),(332,1153047412648550576),(334,1842008532686258180),(336,124258908332187),(337,314474552673922235021151223861),(344,208915598368797),(354,851279847053607069),(356,936844940499099784),(358,255044968012293734397450125334),(362,1135011022027194523),(363,9408839379524223475862),(369,14094753694022032130095),(370,9445881522749135765727),(371,30528513261087326856183813),(373,1153061709319962855),(374,5172628522808001532572920202862724),(377,15369609380),(378,4686035998007800537158),(388,1121500773102297223),(389,887298196832829572),(390,896305396087570564),(391,1148522920219582626),(392,124804368744580),(396,3136315816839542374419),(397,1468229558850871302),(403,1026937276964839556),(407,1648386740299874350),(409,1121527164602957921),(411,1035945575865442438),(412,16711942240),(419,1148540514217672758),(420,140754199961652),(421,15053020595190753755202),(422,1153061709319217304),(423,187475122028597),(424,1540340480276619346),(425,6383316631413488517267),(426,563017030140674077),(427,16711598134),(428,119860593524899),(434,4685909891720541290516),(435,77380661434337276867190946),(438,107598235332395619655786537),(445,13208337187768711651407),(446,16711483432),(448,140752992198832),(449,1823994134176776196),(450,1148522920018280610),(452,569517103277352646072343863432),(460,614084757342395914175250595985),(461,77380661434328480908329117),(465,6789122479188201341063),(470,5192923331761277002917761473871892),(471,77380661434361469478600866),(472,436899197472735254),(473,1153060607526084765),(475,999919528229519510),(478,981902380739747986),(481,240188780588241035894852943892),(484,210474592166844174227206209548),(487,125909249466501),(491,77077544414110445611589794),(492,3579091736498885148704),(493,6896266878942124295345860362944516),(504,101715093651496),(505,15385134048311459332122),(509,1153051260939264175),(512,846777347407683732),(518,572010485097414688),(521,1153060608197533872),(522,139103590695117),(530,12396648911232129663009),(534,208915598884909),(535,1153058406019793064),(544,4685909891720541544477),(548,13134568226422474448964),(550,382851051994652701),(554,38386973832974678278537236),(575,562996686692442132),(577,210015244607582),(578,1135037413527748780),(579,1144045712428294318),(580,4685909891720541347860),(581,1148555359906652350),(595,1387177408264028180),(596,140200014946457),(600,1472738107891236910),(624,562996686692458516),(626,100616253898804),(627,1945622115810689074),(668,1720444884832075831),(675,1153061709118496990),(676,140754603163823),(683,140204444491960),(689,1751936540138848260),(690,229253879316500),(692,1787965337157812228),(694,32039854998555396720312336),(698,1720444883154198590),(699,1391681010038964244),(700,3547445),(701,140753461895344),(702,119687567306487366009823269),(708,3219739),(711,1153061709319864508),(712,3547421),(719,3449129),(721,3547433),(722,14942340130748496445506),(724,1783483730447679532),(725,1819512527466643500),(726,1842030525603495980),(728,11400556238304780271652),(729,4685909891720541683732),(732,1396163716931960851),(735,3137847),(738,3547447),(744,3547457),(745,3187015),(746,15385147574503235821645),(750,1153061709319823535),(752,815235655193903188),(755,14610298737421724516418),(757,1143994578694602878),(758,963850593599782998),(759,572025875844210726),(769,2810153),(776,83572682702980),(779,436893148346974240),(780,314470019239010186554421731369),(784,6789226077373598974100),(785,3121509),(789,31133566403654604560826376),(791,3137877),(792,3481959),(798,4021840609817492029444),(800,215421516141055859897210675204),(801,243207025469734916),(802,30830486412040401280090116),(806,136354073264332),(807,1116993323170717828),(808,140203706269883),(811,8449437547607555735699),(812,77075810226508334890238102),(813,262468981064678267941168398340),(815,38386863152510234679238678),(817,1878069769795043388),(822,1040432681274720431),(823,1441184868859117585),(825,1139532215585317016),(837,67),(838,262470492037476332793191841836),(849,1819512527466668073),(850,13208364209366676987945),(858,9408654726442077364369),(859,1396163717401862163),(862,1148557009912176828),(864,11437229051169969717255),(871,1396185707164614694),(874,9150521906049991196817),(877,25502392427),(878,25502392379),(880,421967749342159458715783104809592705564676),(883,136349240836228),(884,1711543788650209312),(885,1148547662855405744),(897,15089819494550180372486),(904,12618036870511105556559),(905,855785096552554646),(906,6936804533563372576901),(908,1540282755446382614),(909,6383316631413488566420),(910,1878069770868924493),(911,115465033918152339079282710),(912,3416421),(913,3383639),(914,3383607),(915,3416445),(916,4612172460518827065376),(917,13208337187768711176199),(918,12655038445049581330454),(919,186922815889428),(920,3383679),(922,6936791011218812985484),(924,1253460),(925,16711352404),(926,84),(927,1253472),(929,1245280),(930,96),(932,188571949088788),(933,3468379745758919294996),(934,2793793),(935,1540282755446382662),(937,101716973527080),(938,9445881510652762488994),(939,3121461),(940,10268442710),(943,1148519072331514006),(944,1148519072331612310),(945,3416405),(946,3579091735399373209620),(947,3514721),(948,436900844928368672),(951,7010469897823791005838),(953,8191061518541202309262),(954,1860020734655873062),(955,1116976830227316788),(958,77077212210584783945040034),(959,846777897163399315),(961,38387195238940657773371433),(962,7010591510957722378375),(963,1157562007659970644),(965,3416373),(966,101716168220726),(967,1153060606586618013),(971,1253462),(973,257522057164249056065618214932),(974,1139511323186667673),(976,1148522920622260386),(977,3514709),(978,140204713124024),(981,3383655),(982,108864805675144),(984,828757450534715528),(988,4686035977664687652902),(989,226503556562976),(990,176480005750844),(991,572025876313800733),(992,1017933926403367090),(994,633901773380077451713015414940),(995,1153061709319880926),(996,38387896201690914952200230),(997,1148555359436914878),(998,8449437548707872874653),(999,1139514621721690274),(1001,210564866326588),(1002,4612235510914549776416),(1003,1387141674270367780),(1004,262473514794756239832709087236),(1005,828762948898160788),(1006,12618144956902162448454),(1008,1396149973036736550),(1009,1139514621251829917),(1010,981897982156251301),(1011,4686022487209387999264),(1012,1126024165750956215),(1015,436900845062684704),(1016,3514711),(1019,140753461969069),(1020,1396185707164639270),(1021,1531270608053510173),(1022,4685909891720340357152),(1023,139104932520105),(1024,4686035991410394767380),(1025,14021056788617746677780),(1026,1153060609606852796),(1028,186926976639044),(1029,846777897297813668),(1031,1121496924677243028),(1032,562996686222671901),(1033,140204712886460),(1035,423386199433068564),(1036,828761849185280148),(1037,1121499673590669476),(1038,9224227824150620029085),(1039,1121500773102297238),(1041,1720444882952634419),(1042,15237582613717973393446),(1043,140203706245310),(1044,1153061709319880894),(1046,1396146124611698710),(1047,1540278906014556182),(1048,572025876179771424),(1049,1711436586065690677),(1050,208915598377011),(1052,436893148481191968),(1054,14093884498192760496183),(1055,186926976639058),(1056,1139547610896007344),(1057,8117553784115428565140),(1058,140754199961781),(1059,140203236311206),(1060,267426484283635801780595769380),(1062,1153061708313157822),(1063,16711950520),(1064,257522661627167870579594543126),(1067,1071983720276615343),(1069,8523224525002509566087),(1070,8191210148874247389329),(1072,8449433044008532385925),(1074,828762948898250902),(1077,77075810226509984157679766),(1078,208915733127228),(1079,6494006103054195196039),(1081,140204712976574),(1082,15369781453),(1083,208915598770227),(1084,9445881505702812680354),(1087,252559716987521837668862312452),(1088,9445881505701738938530),(1089,4624854909797813294788254985568404),(1090,140203236540582),(1091,262463237744553761983627837444),(1092,140204712566957),(1093,1148548762098712766),(1095,1139547059999326365),(1096,16644784337),(1097,1153060608197230779),(1098,77380587633839737786450082),(1099,4686035998008270094368),(1100,2150158271677774314969489413120046),(1101,1148554809681100897),(1102,9445881514501657575622),(1103,15503843494),(1104,130855843766437),(1106,1400689310483333182),(1108,1139547608681193629),(1110,103366442524835),(1111,2287666511357552099350),(1112,563009331076136992),(1114,115465033918169381509677135),(1115,9445881514500113580177),(1116,139104932520117),(1119,1396172513025081391),(1122,193520556818461),(1123,1153060609606852828),(1124,3579091736498884837398),(1125,4686035996356855111709),(1126,4612122919273859874848),(1127,4538335942979289874454),(1128,8449491592453157101716),(1129,62870636653085369849487496),(1130,125909249466541),(1132,129757876101284),(1133,17114800312),(1134,129757876101316),(1135,16980582584),(1136,1121527164602982497),(1137,8449437547608159789189),(1138,1585336894333050909),(1139,25692699239116721896177684),(1140,140754602934447),(1143,140203236540623),(1146,140754602811582),(1147,17114833071),(1150,1148557009912316094),(1151,1441205211233591313),(1154,1396185707164639254),(1155,633901773896640338319736512693),(1156,15385134050509878386741),(1158,208915598770229),(1160,7563957791726800871560),(1161,1148557008569802909),(1162,140754602811568),(1163,129757741613093),(1165,140204712960220),(1168,7268845915344198615188),(1169,136348636086288),(1170,1819512527668027438),(1172,1441220604396478496),(1175,4686036005155297280032),(1177,119860593524888),(1179,6789122479188201341073),(1181,1878069767647412269),(1182,1468229559052197894),(1183,4612235510914549547037),(1185,1139536614974202029),(1187,14093884498193632993367),(1189,186930197864530),(1190,140754199961769),(1193,42041440018426925176632528130437988500),(1194,824258249356419222),(1196,19949194611138482535448580),(1197,119687567288493311217205314),(1199,11437445230550093045801),(1202,56493954600969034386773374402056871957),(1205,186922815889476),(1206,11363649245956354228265),(1207,1396149973305188390),(1208,107598235323386772274356229),(1211,119989097627488584571437060),(1212,119989023840511190087385094),(1213,1878056575655624781),(1219,14905446623357811671084),(1221,1153061709319807196),(1222,824258248752439446),(1223,1040455772025577607),(1224,8276168942867201469388755357417534),(1225,319785261900906500),(1229,125909249400996),(1232,77075810226505036154028185),(1234,9445881521098122952866),(1237,1148522920823586978),(1239,14020912673427993042980),(1240,101167217795220),(1241,1153061708313116847),(1242,810733705034899477),(1244,102266461036706),(1245,1031427681043259561),(1246,105015642783906),(1248,9445872513897727434914),(1251,313097664906103861118466553564010214727816),(1252,815235105438089244),(1253,1387164214124494893),(1255,3136266277794537988117),(1260,15101001880),(1263,549700692219197857197966205078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ec39582210ac5 0x15e40e486310476 0x52c30686050c12 0x32a0e4c43108ea) (w 0x7243ee80310632 0x1e6c18a83170a26 0x11d421883ab0296 0x39a065c411102e)) (q (w 0x15d42f882dd0b12 0x15b41ca84ff07e6 0x184c33a842306f6 0x1c8c3f881290c62) (w 0x1c6446486050c12 0x9841b6823f062a 0x110406580ab014a 0xeac2ae86fd0822))) (q (q (w 0x11d40a586e50e12 0x18c16440e78862 0x4a4211867d071e 0x1c6439188c90c26) (w 0x8fc34e87e30256 0x110406586ad0156 0x1b1437283ab0822 0x712065c43108ea)) (q (w 0x32c04b41c58296 0x9440bb80e702e2 0x97c38387050da2 0xeac0d640cb8026) (w 0x16c44e540e7843e 0x39c05586e1040a 0x87c0ba801702b6 0x52c23a80cb0dae)))) (q (q (q (w 0x1b9436887050e0e 0xeac009825f0e12 0x5e0e684d88027 0x32e0138451067e) (w 0xfd40e787a111f9 0xbcc19f840709b2 0xe6c1d6814308ae 0x1a0c35085070b1e)) (q (w 0x10840e984970756 0x237c13e855b077e 0xe2c10b89de81cf 0x133c26c8679097e) (w 0x1a0c09181290ce6 0x109c33f80c5071e 0x104422087190846 0x9f42ad849701ce))) (q (q (w 0x18542fb872311be 0x74c1d583c50ec6 0x32e065844e81cf 0x39e00980e70e89) (w 0x133c40284bf0fc5 0x19cc065839709d2 0x9f407389b50d06 0x156c46f81d3092e)) (q (w 0x9fc2ad842f0026 0x8841b080ba81cf 0xf243a583c307de 0xbcc189840711ce) (w 0x524383812708ae 0xa9c17586ad0286 0x262c2c7839b075a 0x125c1d583bf0a0e))))) (q (q (q (q (w 0x108436286e50e12 0x5c228414982b2 0xffc2748891004e 0x5e24b85330a5a) (w 0x9c413480d30515 0x9c12284ef137a 0x1ab400b82d10fc6 0x524387844102b3)) (q (w 0x52636886c5092e 0x5c601381cd08a1 0xa5c01e873f0515 0x201420181cf05a6) (w 0x13a42778435118e 0xe9c26781f102e2 0xf624b86fd0826 0xf40a480a902b1))) (q (q (w 0x39c36886c5092e 0xfec326403d8026 0x231c20283ff1122 0xb443f1802709d2) (w 0x5e3628497002e 0x1b5c00b844d0d59 0x1b4400983ab007a 0xffc298401781ce)) (q (w 0x26f4152403d8a12 0x85c08384ef037e 0x23404381710422 0x1a7433e807b00c6) (w 0x1d9432681230252 0x1bf4362851d080a 0x125c01e88910aba 0x17dc3988536810f)))) (q (q (q (w 0xc4c45083c70956 0x13dc013844f08a2 0x2244043853109d2 0x154c3878497007a) (w 0x134c0798890810f 0x7ac0fa81f70ede 0x1a740698271020f 0x1f8c01384ef137a)) (q (w 0x125c1d5808705a2 0x110435684110d8a 0x157437e85530e1e 0x14c02140878da2) (w 0x3bc08f830b04c6 0x1c6c1c3838d0716 0x8408289211142 0x1b14013844f08a2))) (q (q (w 0xf4448812b01a6 0x7ac2694021892e 0x9c440e81bf097e 0x3ac0d44043937a) (w 0xa4029804103c2 0xa634e83ab0322 0x121c29e862f0351 0x23fa020c70f0956)) (q (w 0x115c33e894b0e9a 0x125c26988a1042e 0x104099877281d7 0xb64075838d0716) (w 0x10c0dc802904e2 0x10d429884050c9a 0x224401084e909de 0x1b1424b83ab007a)))))) (q (q (q (q (q (w 0x2ac05082510822 0x1104356869d01a6 0x1bf42a9870f010e 0x254a010c6d10aba) (w 0x1f8c01389bd020e 0x4ac010852705a2 0x21c050869d01a6 0x110435686c5092e)) (q (w 0x157437e85530e1e 0x9cc3ee40218da2 0x1814338895f0fc2 0x9e17084110b7a) (w 0x81c373835302cd 0x394490805d00a6 0x9c2b280a10256 0xa24061869d018a))) (q (q (w 0x110435680210dae 0x15742a986fd0e1e 0x4c07386d1002e 0xdf436640138756) (w 0x26aa009c013002f 0x5b4239402185d2 0x14f419486cf0956 0x1c8c39887dd1046)) (q (w 0x104430085f70b8a 0xe44214402785c2 0x1674302802a8053 0x49c049867e8057) (w 0x180c0cc404187d6 0xbe42b285ca8087 0x168c0d040538756 0x2741fc83bc80bb)))) (q (q (q (w 0x21e11687e9054a 0x218204ec41b076d 0x9e43c240e7844e 0x416183865a81d7) (w 0x2562056c68b0159 0xc1432241078d16 0x52613c89a08267 0x8a20acc55306cd)) (q (w 0x26c43104167915a 0x5de18187d882e3 0x2ea08cc4c10231 0x15441d740bb860a) (w 0x726032820c8373 0x26420e6c5530699 0x4b41cc41d3860a 0x41608283da83c3))) (q (q (w 0x1320fac281109d 0x4fc3be404d825a 0x74e24181d2827f 0x4a049c5510125) (w 0x5040dc41f79172 0x15ec42341b9834e 0x6e43e781f303da 0x12d40d388730282)) (q (w 0x6e6009816b0aa2 0x22244e083471349 0x7ce35985510a0e 0xbc449987cf0d79) (w 0x1f1c414841f083a 0x17dc3d586a50956 0xeac1e286830aa2 0x5842048290840f))))) (q (q (q (q (w 0x154410386950082 0x7cc34b87450d06 0x6e40fb816b0d0a 0xba444a40418026) (w 0x1061f5804082c3 0x6e6119828311bd 0x1f920f9c497120d 0x237446c8509063a)) (q (w 0x237c24b81f3005e 0x6fa0f9c4350ab6 0x7c626c84cf03e2 0xfac34980270e5d) (w 0x1f22103c3ab07ca 0xe0c2d58223051e 0x14c424814d028e 0x210426781fd091a))) (q (q (w 0x31c30c84ab095e 0xb8420880c30192 0x11d421881750ab6 0x1a5449983970d26) (w 0xecc1f586970d32 0x14e1f2855b1152 0x51e33f84890e89 0x81c1f5868b00a6)) (q (w 0x14e00980410372 0x13a41cb894303e1 0xecc29688931266 0xfac34182cf1152) (w 0x51c0dcc4970ab6 0x4c02083eb00a6 0x74c3a7404186fa 0x31c3918731053a)))) (q (q (q (w 0xbe432f85c90192 0x8d4020405385c2 0x11340e6867e828f 0xeac14286870d42) (w 0x5aa0f8c1470082 0x86a0f8c1f10f4a 0x1f8c29785330a16 0x11141a280b6840f)) (q (w 0x1044345803b02f2 0x70201dc0c30192 0x1a0c34581950ab6 0x117434b40b78d2a) (w 0x18140f287e10fba 0x1401d810f0b7a 0xb840ca83ab0d32 0x51c3a2824f0822))) (q (q (w 0x51e13f804103e2 0x51c0bcc28111bd 0x172417b40418082 0x706020869c828f) (w 0x1b9c0a1805b0f61 0x3ac10e822f047a 0xbbc0a487610af2 0x1fec15a870f0c02)) (q (w 0x1bf408086ad0882 0x10436886c50756 0x704069801304f2 0x1c3a075c1c107ce) (w 0x1b440ca803b005a 0x4c01280eb0dae 0x52602086fd0e12 0x11142e281d511cd))))))) (q (q (q (q (q (q (w 0xe0c1e281ad0c02 0xeac10f815b05ce 0x2454187854c835b 0x23a410341d58976) (w 0x205c20481d5111e 0x31c2a980410d8a 0x1c1c01d870f035a 0x940ca86e50292)) (q (w 0x113435687090026 0x1b4407586d70dfa 0x99a01dc0410756 0x14f4194816d08ba) (w 0x16f433887dd0ff2 0xb841d5810f0e92 0x10438480250822 0x246c2a98238821f))) (q (q (w 0x4c087870f0d8a 0x1134356803b0e0a 0x3ac36b86fd0756 0x70201dc0410da2) (w 0xee01d80eb87ce 0xec3ce84890d59 0x1bf41f680410e1e 0x10436b83bf079a)) (q (w 0x21744ef40eb81d6 0x12c449e410f937a 0x9541bf81e708c2 0x1854411853d0846) (w 0x17dc3b185c50e62 0x3242d983c50c02 0xb841d584110186 0x1d1407580410e1e)))) (q (q (q (w 0x59c0c386e681d7 0x52616787150efe 0x22240b3c2011349 0x141c36285531382) (w 0xee020803b01d6 0x141c2ee816110e5 0x141c0b340418aa6 0x1b340ac88890aa6)) (q (w 0x3cc08d40eb8d8a 0xe040f5818e81e7 0x49c33f4159913e 0xc0ac800682c3) (w 0x56401b834282cf 0x59c1938331113e 0x18ac34b4159872e 0xc5c0a6801502b2))) (q (q (w 0x22a41d980ad1266 0x156c11983bf01fa 0x19fa0acc6950d0a 0x1a2c34a815902a6) (w 0x30c06480910d32 0xd2c1ad87c482b3 0xcac14e840d054e 0x1e0c0538127051a)) (q (w 0x6e434b867f02ea 0x3240ac81f3092e 0x104406182e10122 0x1a6414186850d42) (w 0x156c3458233077e 0x4c0fb88df0d26 0xbfa0acc3eb0076 0x264c46440ff81fe))))) (q (q (q (q (w 0x29c05181270ffa 0xeac128879d0d5a 0x1c1a0b3c4110076 0x541e0862b004e) (w 0x3f40838317029a 0x4c11986cd0756 0xb8432f80c90076 0x1ab2013c7050822)) (q (w 0x1b94384802702a6 0x4c0b386d70076 0x1bf438787050d3a 0x7f4021402782b2) (w 0xc6c269816d0fba 0x174c1ba8119113e 0x11dc20a86350c9a 0x125c21c8459086a))) (q (q (w 0x6a40f040439122 0x66433e81fd00c6 0x17442d1876311fe 0xca429e86770ce2) (w 0x1c1c0ba878308b6 0xec05083ab0086 0xb8432f80c9018a 0xf436b812b0822)) (q (w 0xbc3264043892e 0x125c01e8435082a 0x674412859a807b 0x10c01e870702ea) (w 0xb3c0838019002a 0x324119803b01fa 0x1b5c20882e10cbe 0x1a8c07f401582ce)))) (q (q (q (w 0x186c3f785d10556 0x29c47281270706 0x54356403d8822 0x1c243728091007a) (w 0xb8432f803b0192 0x9c0b384110dae 0x1bf4387869d0026 0x220200ac1590d9a)) (q (w 0x1f1c25d84bd06b2 0x107c1ac40278aa2 0x222447b80270106 0x9e45485510766) (w 0x1f3c20e84071025 0x154428389c1134a 0x9c34188f71112 0xfac00a8013077e))) (q (q (w 0x4a01ec69d004f 0x8044d940438952 0x223c25d86c50106 0x154c444878f1026) (w 0x9c00a8013059e 0x163c1b781a481ff 0x1b1428383bf1026 0x1a92083c8890aa6)) (q (w 0x1c8c3d587110386 0x11d40ba819b0b36 0x97416d81468233 0x4662be8118828f) (w 0x15a41968045033d 0x84433e81470232 0xe7c24e84d503fa 0x15340ba84310402)))))) (q (q (q (q (q (w 0xeac02082f10e0e 0x1b1437287090a6a 0x1f3c25e81df0aa6 0x29c3628107054e) (w 0x1ab4093803b0146 0x1c1402186d701fe 0x9c36680150026 0xfd42a6403d807a)) (q (w 0x2704268840703da 0x12f448988c7092e 0x154c28388050f9e 0xbb2020c6c5077e) (w 0x9d411380e71032 0x10401e40438d8a 0x4e00a8013004e 0x4bc00980270df9))) (q (q (w 0xec0e689b48027 0x25ec2e540158d42 0x10441d582f900a6 0x229445f402785c2) (w 0xa5201ec2e1095e 0x16a407485cb0a02 0x4a4104840d05f6 0x7244e340418b16)) (q (w 0x1161d4812d00ca 0x9c0fe80410cf2 0x11e422c803d124a 0x65405083bf079a) (w 0x104434a89b501fa 0x1a640fd868305c2 0x1c0c31c821f0026 0x1a1c05583830ad2)))) (q (q (q (w 0x1a2406180910192 0x4c4a6868b0076 0x5634980150ab6 0x4c06180c9016d) (w 0x1a1c01d80a5136a 0xcb432140538822 0x14c3ff8688816f 0xec4da80930d42)) (q (w 0x1a4c00a80130872 0x5e4009824f07ca 0x15418540158026 0x234432b80510642) (w 0x406480c280a3 0x11e401686370e1e 0x9437281950e0e 0x1e3405580a50e12))) (q (q (w 0x5401d869d0026 0x223c10081d4805b 0x1b143f182070f1e 0xb942a640538aa6) (w 0x14c2a984bd05e2 0x104022867c80a7 0xefc382802703fa 0x2ac05286c50dca)) (q (w 0x14c38782e1079a 0x1c2405486ad043e 0x1a74009878d0142 0x11ea013c0150076) (w 0xf449280270872 0x18e4029870f0822 0x56c38185690706 0x6541d5802d08b2))))) (q (q (q (q (w 0x29438480250dca 0x4c3c6821f0156 0xec34e80a90d5a 0x5436886fd002a) (w 0x1ab40298012804b 0x9e00a803b0152 0x1a7405080c50301 0x241436b402d8dfa)) (q (w 0xf4c30681010b8a 0x9c3878411005a 0x1ab437e80130756 0xec368869d0152) (w 0x1a72012c025002a 0x5400981950ea6 0x6540754027804a 0xb60098025002a))) (q (q (w 0x6c201ec0150d39 0xb1c3e789b902fe 0xc540e940418802 0x1cc406483c1053a) (w 0x184c3fe88c90ec6 0x28c47281270c2a 0xb840a486ad014e 0xf403380410dae)) (q (w 0x1c14016870f0822 0x2841d5802700a2 0x4c36286e50076 0xf9c01280150dfa) (w 0xf5a009c0150d3a 0x1b2200ac9b90376 0x9609e8141110a 0x10d42ad84970195)))) (q (q (q (w 0xb603d811e804f 0xc2a01dc1ed037d 0xc8c1ac800b001e 0x5140cc403d864a) (w 0x1cb42df871e8083 0x11620882e1120a 0x1a2c2b18585015d 0x14e06486c080a3)) (q (w 0x1560a081a70d7d 0x23a2049c4170a8d 0x2be47a8385083e 0x32e16f81ff05fd) (w 0x18aa074c211037d 0x108a075c14d008e 0xc0207fc427084a 0x5c2080c2b9040a))) (q (q (w 0x31c4bb410784ea 0xe5c1cf80068233 0x14604880508283 0x5440db82a9046d) (w 0x272c09b887f0b2e 0x1f8435b82570192 0x24610f85c50af2 0x1bd209bc2030ad9)) (q (w 0xfac362414591b6 0x2944bc41478d06 0x42603781088293 0x1434287801508d9) (w 0x15642a384b509d2 0x33c06a85ec802b 0x54639389ae81ab 0x54e30d86150af2)))))))) (q (q (q (q (q (q (q (w 0x5662bb847f0479 0x1e2c393883512d9 0x5e6094866e82cf 0x20b20a8c78b02a1) (w 0xb54088418182ea 0x494180410b8216 0x128409c4111857a 0x61e20888968273)) (q (w 0xcca0c7c7bd0221 0xe7c14c419b909a 0x67e24c88dc833b 0x6c0bb403d807a) (w 0x6a617088fe834b 0xee14b81cf0075 0x263a0d6c127127d 0x10d446a41b7866a))) (q (q (w 0x7061dd87c08373 0x89c1248265013d 0x215c0fc8270813f 0x21d400741c38316) (w 0x10d423881c9870e 0x98c12441cd8776 0x3a0e7c227052e 0x114c228836b005e)) (q (w 0x21c3898241005f 0xee41da84eb086a 0x11ba043c3bb0136 0x26404381cf039a) (w 0x7242374087886a 0x21c279851108e2 0xba04cc435044e 0x27c04a87130486)))) (q (q (q (w 0xa6c288829f0132 0x10d404384f30542 0x23540df402f844e 0xbc00684350316) (w 0x6fc121899a810f 0x89c04a81c304da 0x10d4043802f001a 0x11440ed824c810f)) (q (w 0x3640e1409982c6 0xbc0438099037e 0xbe1138435001a 0xc32043c435036d) (w 0x11b409e818d079e 0x266017843508de 0x113c26488450dcd 0xbc21a80870616))) (q (q (w 0xbe21a83cf0132 0x114426488450d89 0x10d404c802f0276 0x1a3c0098690805f) (w 0x2044054847e810f 0x1c3440886ac8133 0x1be204dc6f10da2 0x44204fc6f10026)) (q (w 0xd7c34641118416 0xc0417d851b03c6 0x35209dc6e90dba 0xb0404c40d581ae) (w 0x43e096810e8133 0x63a09bc1b5026d 0x4dc44c413d857a 0x4ee36d813a826f))))) (q (q (q (q (w 0x24340a8848d122d 0x62e15b87270626 0xf041e286db0349 0x63e18e819e831b) (w 0x24e2ac850d0125 0x24ca0cfc7a110f1 0x6320d2c6a1122a 0x106400a418d8baa)) (q (w 0x6d627d8518802b 0x87c49d814f0fdd 0x6c3208383056e 0x32406387630782) (w 0x109c3b288c90c2a 0xc8422940c78756 0x107409580f2836f 0x11bc255853881e7))) (q (q (w 0x17142e881968387 0x7261d58454832f 0x29e053835d02ed 0x1c32025c04b0e19) (w 0x12d445b417787d6 0xcb40648850839b 0x155425a819a839f 0x143420e854a8337)) (q (w 0x756113826c83a7 0x81415d84911161 0x7741b9848483b7 0x1c8c417825683bb) (w 0x85c07441df8e4a 0x19dc2e881a881d3 0x49c15e86168353 0x6a60d4883c83c3)))) (q (q (q (w 0x226a0f2c6230891 0x4ec21541e78812 0x210a0f5c127057a 0x65c3eb41ed87fa) (w 0xc444341978af2 0x1f9c15f82af03d2 0x24bc46480a50156 0x7243fe84f9030e)) (q (w 0x18f20f4c3ab0822 0x4641ea41f186c6 0xdc01a826e83e7 0x7060e0800e806b) (w 0x1a8427c87d3128d 0x7e639c868e83ef 0xccc25583eb03ed 0x9fc15b8435034e))) (q (q (w 0xf7434841f7805e 0xfac02581f703f7 0x54e0a9842683ef 0xbc0fb87ff004d) (w 0xf9437f402786ae 0x7fe00986f683ef 0x1d12101c7571065 0xaec2d64027804e)) (q (w 0x82646781ac840f 0xd5a106c3e50671 0xbbc0cd4211929a 0xf74043804a8437) (w 0xd5c27a827d07c2 0x13d413e81fa843b 0x86c10641fb86ae 0xc4099421b86ae)))))) (q (q (q (q (q (w 0x104415188b507a6 0x1814338821b02d6 0x13840a880a50156 0x52c15b873d0756) (w 0x9c22c86850d2a 0x844422827f041a 0x8741ab84f504fa 0x1044348402783f6)) (q (w 0x12c27c820d035a 0x2722018c0270ab6 0xc4113817110b6 0xd5c13b83dd07d6) (w 0x17b405f86a88267 0x314050809506ca 0x5840c386a8812b 0x1394153866d058a))) (q (q (w 0x61e11382330492 0x7e40c380db0129 0xfac02580310266 0x83413b83dd07c2) (w 0xc6013855b06ae 0xbd41e289cf07a5 0x1e5c34840958756 0x4cc20880948267)) (q (w 0x198433387230526 0x13e415b81f90a32 0x156c10683dd0096 0xf84018827f004e) (w 0x9e013855502d6 0x1692018c21f094d 0x26e409c409586b6 0x107c17480211266)))) (q (q (q (w 0x15444d819b083a 0x1562aa83eb08b2 0x19840b687310385 0x4e627c886d0f72) (w 0x1a3a0b6c3eb0e75 0xfa4348418787d6 0x19c417180908387 0x1a2c48484e70b96)) (q (w 0x13e415b83ab043e 0x80c3eb409185c2 0x13e4048843d0876 0x10d409c4091856e) (w 0x540b580910d2a 0xfa434c8005056e 0x87c0a3819508b2 0x5b401381f504fe))) (q (q (w 0x1bda002c3390386 0x7dc009808707d2 0x160b683bf000a 0x1d8c06189650e5d) (w 0x20f40198671056e 0x5aa00ac3ab0d16 0x3f400a805580aa 0x21c34f8691004e)) (q (w 0x140b683bf07d6 0xaf401980548123 0x1a4434f80910cfe 0x9c00283eb010e) (w 0x161ee816d077e 0x21b202ac1ff0dd9 0x24615b81970cd6 0x540b585550399))))) (q (q (q (q (w 0x19e41d483e10d1e 0x1d1401381270252 0x79c0b540c3828e 0x1d143458015018e) (w 0x1fdc01040c7804e 0xe3c2aa84b50336 0xaf4418872902d6 0x1a643a28147018e)) (q (w 0x4544414139804e 0x30c09c873c822b 0x6a409686788187 0x226c089819a8273) (w 0xd5433f41138e8a 0x4e617084f90272 0x1a42089c11302d6 0x44c3a240c38186))) (q (q (w 0x44e00280270d0a 0xf840b6c0150d1d 0x1d1417084f906aa 0xea433c4197804e) (w 0x78434c80c70252 0x133c1c784d103fa 0x5ac24684b50aaa 0x1d1434880c3032e)) (q (w 0x1a3c0608114818f 0xec0f0867f018e 0x13bc268838f03fa 0x226c0cd84cf050e) (w 0x155446d81a7096a 0x1234089819702d6 0x51c3a284390186 0x1a44002802704a2)))) (q (q (q (w 0x7b401e89328187 0x12dc34280c10272 0x13e41aa867f058a 0x10d40d3816b05c2) (w 0x12e40a38005004e 0xd540b6874511c2 0x13e401382e10e8a 0x9fc21a81a702d6)) (q (w 0x69c0b582e10122 0x1a440618695086a 0xfac00280270d0a 0x21a002c04b07ba) (w 0xf8400283eb07ba 0x1e4178811c800b 0x20c1628108804f 0x9e05a80ef004e))) (q (q (w 0x9fa01ec2310381 0x107c01640878502 0x3060da813a8123 0x138205cc0b904fd) (w 0x207c13f40c3856e 0x426115827e818f 0x1f52089c8cd07b1 0xe4c394411589f6)) (q (w 0x155447a411d891e 0x4ee17781d28273 0x5b6300866b1005 0x40e0b685910205) (w 0x9fa0cbc2cb04fd 0x91c13f415782ae 0x69e125827e8337 0x9fa0d4c71304fd))))))) (q (q (q (q (q (q (w 0x9dc13f41b58492 0x2f605e827e8383 0x9fa0e1c24d04fd 0x2fc13f41cd8e6a) (w 0x2d605a827e817f 0x9fa059c0b304fd 0x9d413f415d82ba 0x79e113827e83c3)) (q (w 0x9fa0afc15f04fd 0x59413f416382c6 0x7b6119828882cb 0x9fa0fac80b04fd) (w 0x5c413f41f79036 0x7e6162827e82e3 0x9fa0fdc80f04fd 0x206413f41ff8952))) (q (q (w 0x8363e7827e8407 0x9fa108c86b04fd 0xc2413f421b90ca 0x8863e6827e843b) (w 0x9fa111c8e304fd 0x1f6c13f42278bc2 0x8ae35a827e8453 0x9fa118c95504fd)) (q (w 0x263413f40e781ce 0x4fe09f827e846b 0x9fa11cc9c904fd 0x26ec13f40838106) (w 0x3b6076827e8477 0x9fa021c04304fd 0x8cc085423d879e 0x26e119809a8217)))) (q (q (q (w 0x9fa119c8d504fd 0x75413f402f805e 0x41e083827e83ab 0x9fa0dcc1b904fd) (w 0xe940474027804e 0x1bc400286ee847f 0x6de21a81b68483 0x6a2103c2ad040d)) (q (w 0x13740d641a983c2 0x12e009804a8487 0x198a122c1750bdd 0x23a0c5c2b70316) (w 0x132424541dd83ba 0x58c22b424783a6 0x107c44542498936 0x9361df873c8497))) (q (q (w 0x12a127c1630385 0xadc0604015802a 0x20240e140c186f2 0x1d8c393818c8387) (w 0x5420c6c04b0756 0xadc4868663088e 0x8ec00b41518e4e 0xb6098802c8477)) (q (w 0x5a0d9c1b3002d 0x4240d3415f82be 0x35c11841098166 0x8ac46980828463) (w 0x3441d142518592 0x97627681b484ab 0x8420d7c1af002d 0x142108c0d703c2))))) (q (q (q (q (w 0x7c04240198032 0x80c308808300da 0x9a411c80d903f6 0x79c0e0821d018e) (w 0x19e40b0869d05de 0x48c093812903fe 0x7042ab4051828e 0x7fc02886930d3a)) (q (w 0x5860b0869280a3 0x41a0fdc3ab1001 0x78449b425f8172 0x97c35581250cf6) (w 0x4961f3812301a6 0x15437b81fb02ed 0xf343ac40558dda 0x49405080bd00aa))) (q (q (w 0x144380825f0d56 0x1ab2028c0d307ce 0x41c09380b907d6 0x1a4a028c0d300a2) (w 0x5a40fb40558252 0x884037804d10de 0x26f405f823903f2 0x31c0b8826d0436)) (q (w 0x48c0f381470d3a 0x14402a867901fa 0x7c0428268809b 0x69c03689bd03f2) (w 0x8e43088203036a 0x36407e81e7028e 0x15433c804d01b6 0x276200fc0510246)))) (q (q (q (w 0x58200fc01f00a2 0x14400f869d109e 0x704028869c803f 0x2d4086401f803e) (w 0x15433c404d81de 0x15617a804a80a3 0x91a036c47d04b1 0x5ec0e740858a1a)) (q (w 0x360068026817b 0x12a013c83f0eed 0x84c00b410d83d2 0x58610a8016824b) (w 0x5a0abc157002d 0x86400b416984f6 0x5ee107801682ef 0x5a030c061002d))) (q (q (w 0x19c00b406580ca 0x16e02d801680cf 0x5a0aec15d002d 0x4400b41a784f2) (w 0x5fe0bf80168023 0x5a0c1c183002d 0x17c00b41898312 0x6160c2801680bf)) (q (w 0x5a043c087002d 0x6c400b41ab8356 0x6460ca8190802f 0x1eb20cac19503d9) (w 0xfac373406580ca 0x5415e80328363 0x94186846c8067 0x962f58311096a)))))) (q (q (q (q (q (w 0x6140d8c1b10c21 0x7a60bb823e839f 0x7b60b0817b037d 0x1e8c2bc8669135d) (w 0x62423941f78c02 0x64c0d74189866a 0x5fc0df41938366 0x19643d0822d04de)) (q (w 0x5860b081b283f7 0x1d843af822f039d 0x3c403e81b08407 0x1f608d811f01de) (w 0x1bf2078c15f0451 0x53c4b7420f87d6 0x6aa109c2050d46 0x62210ac2690076))) (q (q (w 0x60c06f4189896a 0x2c00781b081bf 0x2cc0b84007800e 0x3740ea400b819e) (w 0x3b2007c011030a 0x74c00340b382ae 0x1ee03d8006819f 0x2ce1f880b30105)) (q (w 0x9bc0b980b1039d 0x69c17780d301ca 0x1a058c12b00ce 0x24609880f30122) (w 0x58206ec2d903a5 0x13bc0e140ed82ae 0x55e22b84510626 0x5ce3b187271005)))) (q (q (q (w 0x23a0e1c20f0d25 0x1be096806f024a 0x5e0bd8183002d 0x23bc0df803d0049) (w 0x57c0c781b701be 0x62429a84350372 0xf62048650804b 0x1d5444e81ed0375)) (q (w 0x24c25a84190ca2 0x65c12740938ab2 0x24ec0f8890c81bf 0x35e06b81a8824b) (w 0x7c2036c36300d9 0x5cc331851b0036 0x1b74036401b8e4e 0xadc393890d0cc6))) (q (q (w 0x23c02b81b080db 0xe94074807701de 0x47c087811b00ea 0x4b4069809105ae) (w 0x1d6069809080af 0x232014c40f0051 0x1de096891100f6 0xe74003407b82ee)) (q (w 0x23e1ef869c811b 0x19f2048c7970d39 0x1ee448892300f6 0x26f40df822d04d5) (w 0x51c0df410f828e 0x60e0a381d082f7 0x8320c4c14703f1 0x51c45b418f828e))))) (q (q (q (q (w 0x6a60a3822a832f 0x20a0dbc1471379 0x51c0104083828e 0xee0a3803a8043) (w 0xfa0cfc147033d 0x51c074403f828e 0x6e60a3825081d3 0x842057c147015d)) (q (w 0x51c03e41bb828e 0x2ce0a380b280fb 0x8520dfc14703d9 0x51c0fd41cf828e) (w 0x960a3802483a3 0x15a049c1470125 0x87c04d4057828e 0x5440c587048137))) (q (q (w 0x23e1ee808e828f 0x74e1d481770da9 0x1f20d1c1a30e1d 0xf8c04f407d8046) (w 0x756047869d0e1a 0xc411b80c90031 0x19dc00a8579008a 0x75415b883d1196)) (q (w 0x1c3c208821f05c2 0x30a00ac08f0df2 0x15415b81a3139e 0x23c37c87390096) (w 0x5600a870f0d3a 0x5ec326807303d1 0x46c03c80f501ee 0x184098802d023e)))) (q (q (q (w 0x69c0b081d08033 0x90c1ec402d81a6 0x52c0364031824e 0x54c30a81e3040a) (w 0xadc21387ef0ed2 0x13f41aa40458096 0x1862d2868d029e 0x25aa036c3e30d39)) (q (w 0x4dc333835d0526 0xc0421582db0182 0xadc2e586151252 0x1ce207840b0096) (w 0x1c9c33181510249 0x1e606180ab056e 0x1e430a8073084d 0x1b5c10f87090dca))) (q (q (w 0x1be403686f10096 0x8400c4073811e 0x18c0e9806f019a 0x60418d40198752) (w 0x1c0c06285e307aa 0x640ca8053126e 0x543728409081e 0x4ac06180a10756)) (q (w 0x19f434e809f0136 0x18142de80730252 0x1b4378804b00f2 0x23c37c86d7043e) (w 0x1ec20e801880a7 0x1c6406280e5032a 0x18c03c860500a6 0x4ac03981290cfa))))))))) (q (q (q (q (q (q (q (w 0x12c061809b0142 0x87c03686f1013e 0x1be400a869d0dae 0x50c0164019811e) (w 0x6400a80a902b2 0x1b4378804b056e 0x1a74033808f0df2 0xb405886ac805b)) (q (w 0xb600c80150d3a 0x59c0c684df00f1 0x15c33e81790b96 0x1a74204840b081e) (w 0xb404c86ad056e 0x1be403686f10096 0x6400a82ef011e 0xd0c302835080a7))) (q (q (w 0x85c0858369028e 0x18c03a807700e2 0x14c02281290cfa 0x34c09580f31122) (w 0x5400c869d05de 0x30c05083ab013e 0x12c01680990d5a 0x23c37c806d0de2)) (q (w 0x3640d84015812e 0x6610180db0406 0xb61e980b707a1 0x1b8410980490081) (w 0x16f42ce857f02f2 0x1e41c180010b96 0xeac10f815b02ea 0x605580a5056e)))) (q (q (q (w 0xd0a020c3e50029 0x17c0038337063e 0x640a081390006 0x5a4002813b05de) (w 0x6620581148007 0x1434b82450d41 0xc4c4b54045802a 0x14433380650526)) (q (w 0x154086886d0652 0xadc34c868b0386 0x23c099873d0096 0x14e00a804987ca) (w 0x1941ae80510855 0x243202ac31302fa 0x7dc3348135038e 0xe2202bc2b70f46))) (q (q (w 0x10ac091805102ee 0x1541ae833b067a 0x15c4b581050626 0xe0c14e85950bb6) (w 0x294055871102b6 0x30c3028615043e 0x1d140b4818b0d12 0x14c35088db07ca)) (q (w 0x1cf41d5804b0d16 0x1434b808f0266 0x14e00a86950d32 0x181405280ab0059) (w 0x114208818b0186 0x1a5400286970756 0x1cf402586a100a6 0x11600a808f0266))))) (q (q (q (q (w 0x67c00382170339 0x65c09d84090976 0x5e433c802d0752 0x29405580010d12) (w 0x30c2e586050aaa 0x1040e1818b008a 0xeac345869500a6 0xadc34c80050d2e)) (q (w 0x4cc39e804b002a 0x1243504001811e 0x256c07f402d802a 0xd3c4b540418be6) (w 0x1160258315091e 0xc19681f30d11 0x2ac38880410292 0x54406186050c2a))) (q (q (w 0x1a5c34c83ab0d16 0x12c0168555000a 0x1cf400a8001008a 0xf940e1808f0266) (w 0x5240204003802a 0x181430a802b0e22 0x52c1d5804502a2 0xc34c81c508ea)) (q (w 0x4cc39e804b056e 0x1434b8001011e 0x63a2868b002a 0x600083eb0029) (w 0xe47784c10495 0x261a00ac3a10119 0xae12d825702de 0xd2016c1df0f75)))) (q (q (q (w 0x440d581af0076 0x193201ac001030a 0x47c08d807f01f2 0x11600081548083) (w 0x1260d8805b0325 0xbec2e484df0ee9 0x14e09382bd06aa 0x3ea019c0330095)) (q (w 0x104090819b01f2 0x840df8039027e 0x6cc0d7820101a2 0x19c179804901da) (w 0x40af8109004a 0xcc387869d008a 0x24412686f10dae 0x8cc27780de804b))) (q (q (w 0x8f403e40418002 0x4010812b1116 0x1854102801a80ab 0xaf409388c50ed2) (w 0x1cbc05383c080af 0x19a40f5405b8756 0x18043d185d100bf 0xaf400c842b00b6)) (q (w 0x6a02dc1270096 0x186c30a85d10202 0xaf402b840f00b6 0x75a00dc04b024e) (w 0x4a407783d901c6 0x7bc011867d022e 0xc74269816501d2 0x804448849905e6)))))) (q (q (q (q (q (w 0x12f402a8409083a 0x1040418021037a 0x6c35680b90256 0x1bc41d587090872) (w 0x1a2c0128001049a 0x1b5c019870f0d3a 0x96048824d0de2 0x106000812d0371)) (q (w 0xfac35080330d11 0x21c1ee88db0266 0x9202ac001004a 0x2bc067405787d6) (w 0x443a82330042 0x1c06e82fe80b7 0x174425d81fd00a2 0x18043fb84d90082))) (q (q (w 0xbcc0ab833f0682 0x20c0b1849b0492 0x16c27485490312 0x6c350867f0aaa) (w 0x1a641ee81330066 0x10e402a80570d12 0x9439e84210d16 0x12c099401b8002)) (q (w 0x13c02c81b0804b 0x14600081b4809f 0x79a02ac0010399 0x40b140578002) (w 0x16e00081f480b3 0x5c2032c001018d 0x4141406f8002 0x1d6000818880e7)))) (q (q (q (w 0x7fa03bc0010691 0x40c740798002 0x9e000802680f7 0x87203ec0010435) (w 0x4110407f8002 0x23600082228107 0x2b204bc0010351 0x432040998002)) (q (w 0x27e00080e68137 0x8e2052c0010469 0x402140a78002 0xbe000802e8087) (w 0x2d2054c001020d 0x411340ab8002 0x2be00081e0815b 0x2e2058c0010381))) (q (q (w 0x400640b58002 0x2de00080be801b 0x57a043c001010d 0x412e40b98002) (w 0x306000815c817f 0x7a026c0010099 0x40dd401f8002 0x4600080108187)) (q (w 0x422063c0010461 0x411d40c98002 0x37600080f0819f 0x2a059c0010165) (w 0x4076400b8002 0x3e000800e81bf 0x1cfa000c00101ad 0x6e00d87430036))))) (q (q (q (q (w 0x2b205bc0b70361 0x2e4126868f006a 0x6c00880dd019e 0x1ec0bf81ce815b) (w 0x15c12686f301af 0x6c06780110172 0x15c06b870c81c7 0x6c06780110172)) (q (w 0x35e071802507ba 0x2e404f80c90361 0x1a74064c01b0022 0x3e1ee801b001e) (w 0x2e434e80350191 0x5aa071c01b019e 0x32405388db1002 0x4cc1d580e3006a))) (q (q (w 0x33c05c80ad001e 0x6c00880dd0142 0xf74378400f81ae 0x1640874011849a) (w 0x354063807b00b6 0x6c1e6809f015e 0x1ab201ac70d0d3a 0x1bc16c80b50f7e)) (q (w 0x27c057864f0002 0x1a7400d8035003e 0x5600a808880f7 0x82c17e81730b95) (w 0xec0ec80150cfa 0xdc356805b057a 0x2d402c809d0072 0xfc05281b10142)))) (q (q (q (w 0x400580430186 0x15c04f80af0c9e 0x4400d801f001e 0x1a7401a807b0e1e) (w 0xb64000869c8017 0x61ee801b0016 0x6dc0c880830011 0x9340a2400980fa)) (q (w 0x142005c01b0162 0x1ba008c0a1054e 0x934032826d0012 0x2c4007802f00ae) (w 0x409940098036 0x72400887d48003 0x13e400d80570822 0x2004356400f8096))) (q (q (w 0x1bc008c0a1016a 0x27c1d5804b0c9e 0x1c3a00ac01b015e 0x1a7400a802f80f2) (w 0x56000801b0e7a 0x104404682090d4d 0x36c06c86ed0362 0x243c3855f018a)) (q (w 0x93439c800b09ea 0x2c4000801f00ae 0x70a004c01b002a 0x7c27a855f001e) (w 0x2400d80150162 0x236c0b540018002 0x400a801b0162 0xb0c03581028003))))))) (q (q (q (q (q (q (w 0x2e05580b68013 0x142007c3dd0121 0xb64153807f0016 0x15c27c87e70faa) (w 0x3e00781328017 0x1a3a00ac0010e09 0x19fa00dc3eb0066 0xd5c00f800b07d6)) (q (w 0x2e20884f9035a 0x4436b80d30151 0x1bc434e83ab0066 0x460ea824d001e) (w 0x940c3401f87c2 0x1cc0054033879a 0x4400f80330036 0x2e09781c3001e))) (q (q (w 0xbea007c0870089 0x122008c2ad05b6 0x39401180cd0182 0x3c05a812b04aa) (w 0x64a00dc69d00ce 0x3c06880230182 0x185402f401f8d3a 0x5cc3d185d1081e)) (q (w 0x284013816d0eca 0xaf409380190756 0x103c19580308047 0x22bc004814e804f) (w 0x2615e82250146 0x53c26f87270859 0xf54016815b0c0a 0x46400480bb0ad2)))) (q (q (q (w 0x1a408e85a50bce 0xaf409380190756 0x7c49b4009804e 0x8c004867d0262) (w 0x1a2c37e801b0d5a 0x1c2422c801503aa 0x1a74033800f0dae 0xf9c048806d0de2)) (q (w 0xe4416640098d3a 0xd740f24015881e 0x6e24787290a36 0x2434e800b005d) (w 0x18540e583428013 0x224408984270652 0x209c09382bd0812 0x60c01086ad0f96))) (q (q (w 0x19c00b80df0166 0xf34012869d001e 0x12d4048806d0482 0x2c38780090e0e) (w 0x240498706801f 0x2c00786fd0e1e 0x236c005816b0013 0x14a004c009010e)) (q (w 0x3e00482df02de 0x146427d80290d19 0x1c9c3b3848f0562 0x82c2e585cf027a) (w 0x49c0ed82bd0222 0x13c02040178012 0x32c004401f8752 0x8e07080be8043))))) (q (q (q (q (w 0x18b2012c00b0e1d 0xcbc34686a50e3a 0x1cf402583b1002a 0x3aa00ac00b0012) (w 0x191c00a8119062e 0x8400882070b52 0x12c094817903b6 0x10200ac73d0012)) (q (w 0x262014c0630752 0x1c842dc872f12e2 0x17242e587250ec6 0x10c40ba80bd002a) (w 0x5639e80090756 0xb602a83710099 0x47c445808108dd 0x186c02e809a805f))) (q (q (w 0xeac21382911192 0x1a018c73d0012 0x53c4138003012a 0x68408c400785b2) (w 0x1d8c2cf802b0e5e 0x17342d2895b0e4a 0xbfc1c985c90b96 0x102c20780071072)) (q (w 0x5438384b50062 0x19f4105812903b6 0x1c1438480fd0052 0x2434e804b0dca) (w 0x182015c0010e7a 0x76c00780270036 0x49c02582bd0032 0x1baa00cc0090e7a)))) (q (q (q (w 0x6e00083a903ba 0x7f4074803d0ed1 0x1c1c25a801b8036 0x19f403181310032) (w 0x49c15e800f002e 0x1b94384802b0d5a 0x1a7402580130e0a 0x1bf404880010e7a)) (q (w 0x153a013c0250dae 0x662011c02f0046 0x94c2d1814d008e 0x109c464861b0232) (w 0x16a400180230812 0x8400882a705b2 0x1b94384817911fe 0x82c09580b5096a))) (q (q (w 0xa433e812903b6 0x24382804b0756 0x95a001c0010e7a 0x256c43b8119000e) (w 0x110c18b840b081e 0x1c743b3896b084e 0x173c39287630e4e 0x76c00185c90b96)) (q (w 0x1c24014867d0252 0x1c1c25a804b0dca 0x2439e870508ea 0x4c400d40038002) (w 0x3c00b867d00c6 0xc3568127057a 0x9c23a8707096a 0x1c1437287090d3a)))))) (q (q (q (w 0x1bf4048804b0026 0x1cf400480250dae 0x22c03a40038002 0x7c0968071005a) (w 0xc03c869c800f 0x5ac001c01d004a 0x434a400f8016 0x151404281a48003)) (q (w 0x65c00384d9001a 0xea404b812d003e 0x6433f80150cf2 0x23c09981c30d32) (w 0x1554345800108ea 0x2c001800f07d6 0xfac00286970012 0xfac03b86890006))) (w 0x4bc001800f0aaa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1188,Z2370,Z3715⟩,⟨(R Z349 u69 69),Z1435,(R u37 (R u21 Z2719 21) 37),(R Z3920 u12 12)⟩,⟨(R Z694 u46 46),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z3118 57),Z4140⟩,⟨Z968,(R u37 Z1971 37),Z3399,Z968⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),Z2435,Z3776⟩,⟨Z459,(R u85 Z1490 85),(R u120 Z2795 120),(R Z3939 u12 12)⟩,⟨(R u79 Z776 79),(R u100 Z1754 100),Z3193,(R u79 Z776 79)⟩,⟨(R Z1015 u28 28),(R u100 Z2050 100),Z3512,(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),Z1325,Z2548,Z3821⟩,⟨Z504,Z1519,Z2849,Z4008⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1859 100) 108),Z3241,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3577,(R u21 Z1077 21)⟩⟩,⟨⟨Z184,Z1369,Z2613,Z3873⟩,⟨(R u108 Z601 108),(R u32 Z1560 32),(R u57 Z2926 57),Z4088⟩,⟨Z925,(R u37 Z1909 37),(R Z3313 u96 96),Z925⟩,⟨(R u21 Z1130 21),(R u108 (R u100 Z2263 100) 108),Z3649,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1196 32),Z2382,Z3721⟩,⟨Z402,(R Z1442 u96 96),(R u101 (R u85 Z2745 85) 101),(R Z3924 u12 12)⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R u121 Z3137 121),(R Z4156 u60 60)⟩,⟨Z972,(R u101 Z1997 101),Z3443,Z972⟩⟩,⟨⟨Z88,(R u121 Z1268 121),(R (R Z2460 u44 44) u64 64),Z3783⟩,⟨Z478,(R u32 Z1501 32),Z2804,Z3951⟩,⟨(R u32 Z797 32),Z1765,Z3204,(R u32 Z797 32)⟩,⟨Z1036,(R u120 (R u100 Z2056 100) 120),Z3521,Z1036⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1337 u122 122),(R Z2562 u58 58),Z3830⟩,⟨Z532,Z1536,(R u120 Z2887 120),Z4016⟩,⟨Z897,(R u37 Z1879 37),(R Z3259 u123 123),Z897⟩,⟨(R u21 Z1085 21),(R (R Z2142 u46 46) u58 58),Z3614,(R u21 Z1085 21)⟩⟩,⟨⟨Z258,(R Z1389 u123 123),(R Z2619 u59 59),Z3878⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1595 79),(R u121 Z2939 121),Z4100⟩,⟨Z932,(R u101 Z1936 101),Z3321,Z932⟩,⟨(R u21 Z1144 21),(R u108 Z2268 108),Z3666,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1218 120),Z2388,Z3756⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),Z2771,(R Z3930 u12 12)⟩,⟨Z723,(R u101 (R u65 Z1704 65) 101),(R u121 Z3150 121),Z723⟩,⟨Z985,Z2020,Z3458,Z985⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),(R u57 Z2490 57),Z3789⟩,⟨Z486,Z1510,(R Z2829 u56 56),Z3984⟩,⟨(R u79 Z808 79),(R u100 Z1797 100),(R Z3209 u122 122),(R u79 Z808 79)⟩,⟨(R Z1040 u116 116),(R u57 Z2076 57),Z3564,(R Z1040 u116 116)⟩⟩,⟨⟨Z175,Z1341,(R (R Z2589 u116 116) u122 122),Z3840⟩,⟨(R u79 Z543 79),Z1546,(R u120 (R Z2907 u116 116) 120),(R Z4047 u60 60)⟩,⟨Z903,(R u101 Z1894 101),Z3291,Z903⟩,⟨(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3619,(R u85 Z1106 85)⟩⟩,⟨⟨Z288,(R Z1393 u123 123),(R (R Z2644 u116 116) u123 123),Z3882⟩,⟨(R u79 Z647 79),(R u79 Z1599 79),(R u121 Z2944 121),(R Z4121 u60 60)⟩,⟨Z943,(R u101 Z1940 101),Z3328,Z943⟩,⟨(R u85 Z1159 85),(R u37 Z2296 37),Z3690,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R u79 Z2418 79),Z3763⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),(R u120 Z2791 120),(R Z3934 u12 12)⟩,⟨(R u79 Z772 79),(R Z1734 u36 36),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u79 Z772 79)⟩,⟨(R Z1010 u28 28),(R u100 Z2044 100),Z3505,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1311 u28 28) u58 58),Z2541,Z3800⟩,⟨Z497,(R u32 Z1514 32),(R u120 Z2839 120),Z3998⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u100 Z1846 100) 108),(R (R Z3233 u59 59) u64 64),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),Z3570,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1365 u28 28) u59 59),Z2594,Z3866⟩,⟨(R u79 Z550 79),Z1553,(R u120 (R Z2911 u116 116) 120),Z4064⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u120 Z3298 120),Z921⟩,⟨(R u85 Z1110 85),(R u108 Z2201 108),Z3639,(R u85 Z1110 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1428,(R (R (R Z2672 u36 36) u56 56) u60 60),(R Z3895 u12 12)⟩,⟨(R u79 Z660 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z3106 57),(R Z4130 u60 60)⟩,⟨Z954,(R u37 Z1960 37),Z3339,Z954⟩,⟨(R u85 Z1170 85),(R u101 Z2320 101),Z3708,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1190 32),Z2371,Z3716⟩,⟨Z378,Z1436,(R u37 (R u21 Z2720 21) 37),(R Z3921 u12 12)⟩,⟨(R Z697 u46 46),(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z4143⟩,⟨Z969,(R u101 Z1985 101),Z3410,Z969⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3778⟩,⟨Z466,(R u85 Z1493 85),Z2796,Z3942⟩,⟨Z777,Z1755,Z3198,Z777⟩,⟨Z1017,(R u120 Z2051 120),Z3515,Z1017⟩⟩,⟨⟨Z139,Z1328,Z2553,Z3823⟩,⟨Z507,Z1520,Z2850,(R Z4011 u60 60)⟩,⟨Z883,(R (R u100 Z1867 100) u116 116),Z3246,Z883⟩,⟨(R u21 Z1078 21),(R (R Z2139 u44 44) u46 46),Z3578,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z185 100),Z1372,(R Z2615 u59 59),Z3874⟩,⟨(R u108 Z607 108),(R u32 Z1562 32),(R u57 Z2927 57),Z4090⟩,⟨Z927,(R u37 Z1911 37),Z3317,Z927⟩,⟨(R u21 Z1131 21),(R u108 (R u100 Z2264 100) 108),Z3651,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1199 32),Z2383,Z3722⟩,⟨Z403,(R Z1446 u96 96),(R u101 (R u85 Z2746 85) 101),(R Z3926 u12 12)⟩,⟨Z719,(R u101 (R u65 Z1692 65) 101),(R u121 Z3138 121),(R Z4157 u60 60)⟩,⟨Z980,(R u101 Z1998 101),Z3445,Z980⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1271 121),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3784⟩,⟨Z479,(R u32 Z1503 32),Z2806,Z3952⟩,⟨(R u79 Z804 79),Z1782,(R Z3205 u122 122),(R u79 Z804 79)⟩,⟨(R Z1037 u116 116),(R u57 Z2067 57),Z3524,(R Z1037 u116 116)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z1338 u122 122),(R Z2563 u58 58),Z3833⟩,⟨(R (R Z533 u12 12) u15 15),Z1543,(R u120 Z2900 120),Z4017⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R Z3260 u123 123),Z898⟩,⟨(R u21 Z1086 21),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3615,(R u21 Z1086 21)⟩⟩,⟨⟨Z261,(R Z1390 u123 123),Z2639,Z3879⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1596 79),(R u121 Z2940 121),Z4102⟩,⟨Z934,(R u101 Z1937 101),Z3322,Z934⟩,⟨(R u85 Z1156 85),(R u108 (R u100 Z2269 100) 108),Z3668,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,Z2394,Z3758⟩,⟨Z429,(R u21 Z1467 21),(R Z2776 u56 56),(R Z3931 u12 12)⟩,⟨(R u79 Z760 79),Z1712,Z3158,(R u79 Z760 79)⟩,⟨Z988,Z2026,Z3491,Z988⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2511,Z3791⟩,⟨Z488,(R u32 Z1511 32),(R Z2830 u56 56),Z3986⟩,⟨Z814,(R u100 Z1799 100),(R Z3210 u122 122),Z814⟩,⟨(R Z1041 u116 116),(R u57 Z2083 57),Z3566,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z176 100),Z1358,(R (R Z2591 u116 116) u122 122),Z3841⟩,⟨(R u79 Z544 79),(R Z1547 u96 96),(R u120 (R Z2908 u116 116) 120),Z4049⟩,⟨Z904,(R u101 Z1895 101),(R u120 Z3292 120),Z904⟩,⟨(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3620,(R u85 Z1107 85)⟩⟩,⟨⟨Z289,Z1422,(R (R Z2645 u116 116) u123 123),Z3883⟩,⟨(R u79 Z648 79),(R Z1601 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4122⟩,⟨Z944,(R u101 Z1941 101),Z3331,Z944⟩,⟨(R u85 Z1166 85),(R Z2299 u46 46),Z3691,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1229 u96 96),Z2420,Z3764⟩,⟨(R u65 Z447 65),(R u85 Z1482 85),(R u120 Z2792 120),(R Z3935 u12 12)⟩,⟨(R u79 Z773 79),(R Z1735 u36 36),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u79 Z773 79)⟩,⟨(R Z1011 u28 28),(R u120 Z2045 120),Z3508,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1312 u28 28) u58 58),Z2542,Z3810⟩,⟨Z499,(R u32 Z1515 32),(R u120 Z2840 120),Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u100 Z1849 100) 108),(R (R Z3234 u59 59) u64 64),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1064 85),(R u121 Z2109 121),Z3572,(R u85 Z1064 85)⟩⟩,⟨⟨Z181,(R (R Z1366 u28 28) u59 59),Z2600,Z3868⟩,⟨(R u79 Z555 79),(R u32 Z1554 32),(R u57 Z2923 57),Z4082⟩,⟨Z922,Z1905,(R u120 Z3301 120),Z922⟩,⟨(R u85 Z1111 85),(R Z2222 u123 123),Z3641,(R u85 Z1111 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1429,(R (R (R Z2673 u36 36) u56 56) u60 60),Z3909⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u57 Z3111 57),Z4136⟩,⟨Z956,(R u37 Z1961 37),Z3341,Z956⟩,⟨(R u85 Z1171 85),Z2359,Z3710,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1193 32),Z2375,Z3718⟩,⟨Z400,Z1440,(R u101 (R u85 Z2736 85) 101),(R Z3922 u12 12)⟩,⟨Z700,(R u37 (R u1 Z1672 1) 37),Z3129,(R Z4145 u60 60)⟩,⟨Z970,(R u101 Z1987 101),Z3412,Z970⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),(R (R Z2457 u44 44) u46 46),Z3780⟩,⟨Z469,Z1496,Z2797,Z3948⟩,⟨(R u32 Z791 32),Z1758,Z3199,(R u32 Z791 32)⟩,⟨Z1018,(R u120 Z2053 120),Z3517,Z1018⟩⟩,⟨⟨Z147,Z1331,Z2557,Z3824⟩,⟨Z512,Z1532,Z2851,(R Z4012 u60 60)⟩,⟨Z894,(R u37 Z1873 37),Z3257,Z894⟩,⟨(R u21 Z1080 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3579,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1375,(R Z2616 u59 59),Z3875⟩,⟨Z612,(R u79 Z1591 79),(R u57 Z2928 57),(R Z4097 u60 60)⟩,⟨Z929,(R u37 Z1915 37),Z3318,Z929⟩,⟨(R u21 Z1133 21),(R u108 (R u100 Z2266 100) 108),Z3661,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2385,Z3724⟩,⟨Z404,(R u21 Z1449 21),Z2753,(R Z3927 u12 12)⟩,⟨Z720,(R u101 (R u65 Z1698 65) 101),(R u121 Z3143 121),(R Z4165 u60 60)⟩,⟨Z982,(R u101 Z2000 101),Z3446,Z982⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2485,Z3786⟩,⟨(R Z480 u12 12),(R u32 Z1504 32),Z2823,(R Z3958 u60 60)⟩,⟨(R u79 Z805 79),Z1785,(R Z3206 u122 122),(R u79 Z805 79)⟩,⟨(R Z1038 u116 116),(R u57 Z2070 57),Z3525,(R Z1038 u116 116)⟩⟩,⟨⟨Z173,(R Z1339 u122 122),(R Z2565 u58 58),Z3835⟩,⟨(R u79 Z539 79),Z1544,(R u120 Z2905 120),(R Z4031 u60 60)⟩,⟨Z899,(R u101 Z1889 101),(R Z3262 u123 123),Z899⟩,⟨(R u85 Z1103 85),Z2170,Z3616,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,(R Z1391 u123 123),(R (R Z2641 u116 116) u123 123),Z3880⟩,⟨(R (R Z644 u5 5) u15 15),Z1597,(R u121 Z2941 121),Z4115⟩,⟨Z936,(R u101 Z1938 101),Z3325,Z936⟩,⟨(R u85 Z1157 85),(R u108 Z2272 108),Z3670,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1221 120),Z2399,Z3759⟩,⟨(R u65 Z434 65),Z1470,(R Z2777 u56 56),(R Z3932 u12 12)⟩,⟨(R u79 Z766 79),Z1729,(R (R (R Z3179 u46 46) u58 58) u64 64),(R u79 Z766 79)⟩,⟨Z989,(R (R Z2034 u36 36) u56 56),Z3495,Z989⟩⟩,⟨⟨(R u65 Z116 65),Z1294,(R u121 Z2516 121),Z3793⟩,⟨Z491,(R u32 Z1512 32),(R u120 Z2837 120),Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),Z3211,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1052 21),(R u121 Z2100 121),Z3568,(R u21 Z1052 21)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1363 u28 28) u59 59),(R Z2592 u122 122),Z3854⟩,⟨Z546,(R Z1548 u96 96),(R u120 Z2909 120),Z4052⟩,⟨Z906,(R u101 Z1896 101),(R u120 Z3295 120),Z906⟩,⟨(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3632,(R u85 Z1108 85)⟩⟩,⟨⟨Z293,Z1423,Z2651,Z3885⟩,⟨(R u79 Z656 79),(R u32 Z1609 32),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4123⟩,⟨Z945,Z1958,Z3333,Z945⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3696,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,(R u79 Z2424 79),Z3773⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),(R u120 Z2793 120),(R (R Z3937 u12 12) u60 60)⟩,⟨(R u79 Z774 79),(R u100 Z1750 100),Z3187,(R u79 Z774 79)⟩,⟨(R Z1013 u28 28),(R u120 Z2047 120),Z3509,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1313 u58 58),Z2545,Z3816⟩,⟨Z501,(R u32 Z1516 32),(R u120 Z2841 120),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R u100 Z1853 100) 108),(R (R Z3236 u59 59) u64 64),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1066 85),Z2112,Z3574,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1367 u59 59),Z2604,Z3870⟩,⟨Z558,(R u32 Z1557 32),(R u57 Z2924 57),Z4084⟩,⟨Z923,(R u37 Z1906 37),(R u120 Z3304 120),Z923⟩,⟨(R u85 Z1112 85),(R u108 (R u100 Z2257 100) 108),Z3642,(R u85 Z1112 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1430,(R u37 (R u21 Z2710 21) 37),(R Z3915 u60 60)⟩,⟨Z671,(R (R u32 Z1630 32) u64 64),(R u57 Z3112 57),(R Z4138 u60 60)⟩,⟨Z959,(R u37 Z1969 37),Z3351,Z959⟩,⟨Z1182,Z2362,Z3712,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1194,Z2377,Z3719⟩,⟨Z401,(R Z1441 u96 96),(R u101 (R u85 Z2742 85) 101),(R Z3923 u12 12)⟩,⟨Z706,(R u37 (R u1 Z1677 1) 37),(R u121 Z3132 121),(R Z4151 u60 60)⟩,⟨Z971,(R u101 Z1996 101),Z3424,Z971⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3782⟩,⟨Z477,Z1500,Z2799,Z3950⟩,⟨(R u32 Z793 32),Z1763,Z3200,(R u32 Z793 32)⟩,⟨Z1020,(R u120 (R u100 Z2054 100) 120),Z3519,Z1020⟩⟩,⟨⟨Z153,(R Z1336 u122 122),Z2560,Z3825⟩,⟨Z528,Z1533,Z2858,Z4014⟩,⟨Z896,(R u37 Z1875 37),(R Z3258 u123 123),Z896⟩,⟨(R u21 Z1083 21),(R (R Z2141 u44 44) u58 58),Z3591,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1384,(R Z2618 u59 59),Z3876⟩,⟨(R (R Z639 u5 5) u15 15),Z1592,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4098 u60 60)⟩,⟨Z930,(R u101 Z1933 101),Z3319,Z930⟩,⟨(R u21 Z1142 21),(R u108 (R u100 Z2267 100) 108),Z3665,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1215 120),Z2387,Z3735⟩,⟨Z405,(R u21 Z1456 21),Z2770,(R Z3929 u12 12)⟩,⟨Z721,(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),(R Z4166 u60 60)⟩,⟨Z983,Z2011,Z3454,Z983⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2488,Z3787⟩,⟨(R Z481 u12 12),Z1507,Z2824,Z3959⟩,⟨(R u79 Z807 79),(R Z1788 u36 36),(R Z3207 u122 122),(R u79 Z807 79)⟩,⟨(R Z1039 u116 116),(R u57 Z2074 57),Z3563,(R Z1039 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1340 u122 122),(R (R Z2588 u116 116) u122 122),Z3837⟩,⟨Z541,Z1545,(R u120 (R Z2906 u116 116) 120),Z4034⟩,⟨Z901,(R u101 Z1890 101),(R Z3263 u123 123),Z901⟩,⟨(R u85 Z1104 85),Z2188,Z3618,(R u85 Z1104 85)⟩⟩,⟨⟨Z287,(R Z1392 u123 123),(R (R Z2642 u116 116) u123 123),Z3881⟩,⟨(R u79 Z645 79),(R u79 Z1598 79),(R u121 Z2943 121),Z4117⟩,⟨Z941,(R u101 Z1939 101),Z3327,Z941⟩,⟨(R u85 Z1158 85),Z2276,Z3689,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1224 120),Z2411,Z3762⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),(R u120 Z2790 120),(R Z3933 u12 12)⟩,⟨(R u79 Z771 79),Z1732,(R (R Z3180 u58 58) u64 64),(R u79 Z771 79)⟩,⟨Z990,(R u120 (R u100 Z2043 100) 120),Z3500,Z990⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1310 u28 28) u58 58),Z2537,Z3794⟩,⟨Z496,(R u32 Z1513 32),(R u120 Z2838 120),Z3996⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R (R Z3232 u59 59) u64 64),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3569,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,(R (R Z1364 u28 28) u59 59),(R (R Z2593 u116 116) u122 122),Z3861⟩,⟨Z548,(R Z1550 u96 96),(R u120 (R Z2910 u116 116) 120),(R Z4062 u60 60)⟩,⟨Z920,(R u101 Z1898 101),Z3296,Z920⟩,⟨(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3635,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1424,(R (R (R Z2668 u36 36) u56 56) u60 60),Z3886⟩,⟨(R u79 Z657 79),(R u32 (R Z1627 u28 28) 32),Z3105,Z4124⟩,⟨Z946,(R u37 Z1959 37),Z3337,Z946⟩,⟨(R u85 Z1168 85),(R u101 Z2307 101),Z3707,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1239 57),(R u79 Z2428 79),Z3775⟩,⟨Z455,(R u85 Z1488 85),(R u120 Z2794 120),(R Z3938 u12 12)⟩,⟨(R u79 Z775 79),(R u100 Z1751 100),Z3192,(R u79 Z775 79)⟩,⟨(R Z1014 u28 28),(R u120 (R u100 Z2049 100) 120),Z3510,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1314 u28 28) u58 58),Z2547,Z3817⟩,⟨Z502,Z1518,(R u120 Z2842 120),Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1855 100) 108),(R Z3237 u59 59),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,Z3575,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1368,Z2610,Z3871⟩,⟨(R u108 Z595 108),(R u32 Z1558 32),(R u57 Z2925 57),Z4086⟩,⟨Z924,(R u37 Z1908 37),(R u120 Z3307 120),Z924⟩,⟨Z1129,(R u108 (R u100 Z2258 100) 108),Z3644,Z1129⟩⟩,⟨⟨(R u79 Z344 79),Z1434,(R u37 (R u21 Z2716 21) 37),(R Z3918 u12 12)⟩,⟨Z683,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z3117 57),Z4139⟩,⟨Z967,(R u37 Z1970 37),Z3352,Z967⟩,⟨(R u32 Z1187 32),Z2365,Z3713,(R u32 Z1187 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
