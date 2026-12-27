import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s2716604 : Store4 := (node (node (node (node (node (lf 57349) (lf 11658900736126696767532) (lf 53332690051105) (lf 3211559)) (node (lf 1812127763) (lf 14027382981) (lf 68726792429645) (lf 3285391)) (node (lf 1315106069726666756) (lf 132506252353743) (lf 679987) (lf 136354475212896)) (node (lf 62126769446957) (lf 6241869907) (lf 69827243532351) (lf 62126769446957))) (node (node (lf 4630814725) (lf 8523341883) (lf 6913040483) (lf 3244349)) (node (lf 5704687637) (lf 1794253) (lf 1135039063399170220) (lf 136349106503696)) (node (lf 1368229) (lf 5839151123) (lf 16712114405) (lf 139654889193596)) (node (lf 1466419) (lf 68725987057749) (lf 141304359002353) (lf 1466419))) (node (node (lf 9597689991) (lf 35738154827808) (lf 1099008066820260004) (lf 3195211)) (node (lf 117657878806662) (lf 15906611405) (lf 140203907735727) (lf 125356405981236)) (node (lf 7315267629) (lf 9003002018649834406084) (lf 1153058410315284696) (lf 7315267629)) (node (lf 12685058197) (lf 1135030266232520916) (lf 141303419248833) (lf 12685058197))) (node (node (lf 1216014783430647814) (lf 56630687948871) (lf 1108016365720846502) (lf 3211615)) (node (lf 999903581619568790) (lf 16040845519) (lf 508966138500743216) (lf 125358553464916)) (node (lf 3154436111) (lf 9076770979996205891734) (lf 68727664902236) (lf 3154436111)) (node (lf 8254890043) (lf 140202833862875) (lf 3326217) (lf 8254890043)))) (node (node (node (lf 1106053) (lf 139101174472885) (lf 53332622934048) (lf 3326247)) (node (lf 12013707411) (lf 14027366537) (lf 13429788191944442740780) (lf 3219847)) (node (lf 15369281669) (lf 14027432081) (lf 2007267) (lf 131956697071716)) (node (lf 11216124826914795126800) (lf 4501428942933745877018) (lf 69827176415294) (lf 11216124826914795126800))) (node (node (lf 11074183301) (lf 140200686117051) (lf 1876069) (lf 3277119)) (node (lf 117110136283269) (lf 5436448837) (lf 62129856897103) (lf 1736788)) (node (lf 1351817) (lf 14295916691) (lf 16980549845) (lf 1351817)) (node (lf 483379) (lf 12839492374438441861204) (lf 141304358969569) (lf 483379))) (node (node (lf 11208417415) (lf 55531042086981) (lf 1892455) (lf 3342667)) (node (lf 1476558856) (lf 6375989319) (lf 131407143362735) (lf 139650057355316)) (node (lf 12685025453) (lf 9003002017000365523092) (lf 8389615675) (lf 12685025453)) (node (lf 4228177943) (lf 1826911) (lf 9482761497348356702400) (lf 4228177943))) (node (node (lf 26940249612301) (lf 1468220762757849094) (lf 9076870067985174806694) (lf 3318163)) (node (lf 6509830161) (lf 62128917192783) (lf 132507057660081) (lf 138552693194836)) (node (lf 4058562945784431820814) (lf 14564384981) (lf 139105067180221) (lf 4058562945784431820814)) (node (lf 12819341499) (lf 15101321431) (lf 3277077) (lf 12819341499)))) (node (node (node (lf 1089541) (lf 1135012671898730676) (lf 141302345474209) (lf 3260715)) (node (lf 12013756563) (lf 118760544960648) (lf 139104396091597) (lf 98965710602256)) (node (lf 3154436103) (lf 15101206673) (lf 2023635) (lf 131956831289446)) (node (lf 132503030849681) (lf 16846151899) (lf 141304358887647) (lf 132503030849681))) (node (node (lf 2617319431) (lf 17114325179) (lf 59930430971973) (lf 3178821)) (node (lf 5838659603) (lf 7315497029) (lf 69826438291535) (lf 1884262)) (node (lf 483375) (lf 981902380739747986) (lf 16443416757) (lf 483375)) (node (lf 102266662445202) (lf 123709890978005) (lf 141304358772929) (lf 102266662445202))) (node (node (lf 1140924423) (lf 14295867589) (lf 56631493189671) (lf 3227987)) (node (lf 155035032051730) (lf 7449731087) (lf 1144045712428351662) (lf 125357211287616)) (node (lf 15906349229) (lf 52232641372183) (lf 17114833147) (lf 15906349229)) (node (lf 4161060886) (lf 69825498701911) (lf 3227907) (lf 4161060886))) (node (node (lf 2951623176328392572936) (lf 13893165191) (lf 66528037642341) (lf 3342691)) (node (lf 12953329809) (lf 53331750395921) (lf 9445818464107209818288) (lf 126458199326806)) (node (lf 16040452263) (lf 16711885015) (lf 9445872513900345131228) (lf 16040452263)) (node (lf 35738222026805) (lf 140202699612375) (lf 3326235) (lf 35738222026805)))) (node (node (node (lf 1409392645) (lf 69823350956091) (lf 9445746397716005126304) (lf 3211569)) (node (lf 5704425491) (lf 745549) (lf 139104127590573) (lf 123154966773776)) (node (lf 15503581351) (lf 5839167571) (lf 1859763) (lf 138554572243056)) (node (lf 12953460881) (lf 53332555817045) (lf 9445881521099197104318) (lf 12953460881))) (node (node (lf 2617434119) (lf 35738289143856) (lf 486445941139456036) (lf 3227975)) (node (lf 5838659603) (lf 14832771277) (lf 140203907735783) (lf 2080894)) (node (lf 1532079) (lf 50583239802900) (lf 17114783975) (lf 1532079)) (node (lf 32988906012708) (lf 139103322218709) (lf 141304224686305) (lf 32988906012708))) (node (node (lf 1122439) (lf 15369543813) (lf 468430992672604198) (lf 3178845)) (node (lf 14698373275) (lf 16040730831) (lf 62129722499121) (lf 138551351017536)) (node (lf 4228259887) (lf 51682885550102) (lf 17114816699) (lf 4228259887)) (node (lf 16644571316) (lf 12913153249393756520526) (lf 3326211) (lf 16644571316))) (node (node (lf 114910844690577) (lf 127008023109831) (lf 62129722662989) (lf 3309933)) (node (lf 55528894341157) (lf 12396716465226540220432) (lf 1007699) (lf 139652339056726)) (node (lf 1450033) (lf 16711950553) (lf 9335178535360133824700) (lf 1450033)) (node (lf 68723839311925) (lf 14967038159) (lf 3227941) (lf 68723839311925))))) (node (node (node (node (lf 155653) (lf 11658900734477227950124) (lf 53332689952801) (lf 3227943)) (node (lf 3025491222364862709779) (lf 14564253893) (lf 68726792429613) (lf 3342703)) (node (lf 11611185285) (lf 132505178595473) (lf 67076786634802) (lf 138553498501216)) (node (lf 62126769446929) (lf 8255152219) (lf 69826438225983) (lf 62126769446929))) (node (node (lf 10000343173) (lf 8523341871) (lf 194620404039779) (lf 3277117)) (node (lf 46732801122309) (lf 1794255) (lf 1135037413527748780) (lf 138548129792016)) (node (lf 1450151) (lf 12470404365078758055954) (lf 16712114389) (lf 1450151)) (node (lf 434227) (lf 68725987057741) (lf 141304359002337) (lf 434227))) (node (node (lf 10134560903) (lf 12953575613) (lf 1062975421309026468) (lf 3244363)) (node (lf 2214780949) (lf 5436465223) (lf 132507191861423) (lf 126455917625396)) (node (lf 4094009381) (lf 8117540287063797563540) (lf 2056315) (lf 4094009381)) (node (lf 12148056213) (lf 1135030266232520908) (lf 9482770506747171700928) (lf 12148056213))) (node (node (lf 9731956871) (lf 47834057990151) (lf 1071983720075411622) (lf 3244383)) (node (lf 999903581619536014) (lf 16040714383) (lf 141303419363565) (lf 126458065109076)) (node (lf 7449468967) (lf 9076798002144061472918) (lf 68727664902204) (lf 7449468967)) (node (lf 4228341787) (lf 15101321435) (lf 3260685) (lf 4228341787)))) (node (node (node (lf 1204357) (lf 139101174472877) (lf 53332622835744) (lf 3162411)) (node (lf 14161191059) (lf 118761216065732) (lf 139104396091621) (lf 3309947)) (node (lf 125906229502117) (lf 132506252353741) (lf 2007251) (lf 136354743648356)) (node (lf 11879702673) (lf 14967087323) (lf 69826371108926) (lf 11879702673))) (node (node (lf 13221666949) (lf 12953575599) (lf 59930162520133) (lf 3309887)) (node (lf 98966046916740) (lf 6241787981) (lf 62129856897071) (lf 1753174)) (node (lf 1450121) (lf 14698602707) (lf 16980549813) (lf 1450121)) (node (lf 417811) (lf 12839492374438441861196) (lf 141304358969537) (lf 417811))) (node (node (lf 13355901063) (lf 55531042021381) (lf 61029942616135) (lf 3293521)) (node (lf 2147663880) (lf 7449731143) (lf 1144046262788341966) (lf 116561118134336)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 8523833435) (lf 15906250925)) (node (lf 4161159206) (lf 53332690034775) (lf 3162371) (lf 4161159206))) (node (node (lf 26940249612297) (lf 1468229558850871302) (lf 62129454243941) (lf 3342687)) (node (lf 6510092321) (lf 53331750412305) (lf 1153054011731837136) (lf 139652204838996)) (node (lf 11879702695) (lf 136903762043093) (lf 141304224653501) (lf 11879702695)) (node (lf 12819325107) (lf 140202833862863) (lf 3162395) (lf 12819325107)))) (node (node (node (lf 1409359877) (lf 1135012671898681516) (lf 9445746397716005191888) (lf 3309867)) (node (lf 14161240211) (lf 118761216065672) (lf 139104396091565) (lf 105562780467216)) (node (lf 6912598055) (lf 16174948497) (lf 2056419) (lf 138553901154406)) (node (lf 16174686381) (lf 14698569883) (lf 9445881521099734106334) (lf 16174686381))) (node (node (lf 4764803079) (lf 17114325167) (lf 57731139018789) (lf 3227973)) (node (lf 188423) (lf 7315628109) (lf 69826438291503) (lf 1966192)) (node (lf 163831125229612) (lf 1744981) (lf 17114800375) (lf 163831125229612)) (node (lf 1482805) (lf 139103322218715) (lf 141304224751857) (lf 1482805))) (node (node (lf 1140924421) (lf 15369609413) (lf 61029808136231) (lf 3277139)) (node (lf 155037179535378) (lf 4058707078566841466894) (lf 1974385) (lf 126456722931776)) (node (lf 8707709976289488437388) (lf 51682885648454) (lf 16980599003) (lf 8707709976289488437388)) (node (lf 1581237) (lf 69825498701903) (lf 3252619) (lf 1581237))) (node (node (lf 2951695233922430500872) (lf 15503909063) (lf 1621357445551800420) (lf 3211625)) (node (lf 15100813457) (lf 62127843418129) (lf 1153054011731607728) (lf 131955757547606)) (node (lf 16040583343) (lf 15101272277) (lf 9445872513900345131196) (lf 16040583343)) (node (lf 68723839311931) (lf 14967070935) (lf 3293473) (lf 68723839311931)))) (node (node (node (lf 2483134469) (lf 4362592303) (lf 9445746397715736690848) (lf 3260721)) (node (lf 46732801122323) (lf 745551) (lf 139104127393965) (lf 125353990062096)) (node (lf 15503515783) (lf 6107603027) (lf 1728691) (lf 139654083887216)) (node (lf 16174817457) (lf 68725987057755) (lf 9445881518900173848766) (lf 16174817457))) (node (node (lf 4764917767) (lf 35738289143840) (lf 468429893160960036) (lf 3293511)) (node (lf 5838659591) (lf 15906513101) (lf 132507192058063) (lf 105565196386356)) (node (lf 12483674284) (lf 46734747664404) (lf 17114783959) (lf 12483674284)) (node (lf 32988906012692) (lf 139103322218701) (lf 141304224686273) (lf 32988906012692))) (node (node (lf 1122437) (lf 125908377182341) (lf 495453140528185382) (lf 3277149)) (node (lf 10805797015) (lf 14966972615) (lf 508967238281003088) (lf 139650862661696)) (node (lf 3288719375) (lf 9076798002144061571270) (lf 16846119099) (lf 3288719375)) (node (lf 1531963) (lf 12913288357932669026382) (lf 3350935) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 127007486173319) (lf 62129722662957) (lf 3342701)) (node (lf 55528357404677) (lf 15101206735) (lf 1007667) (lf 125359358771296)) (node (lf 35737416622097) (lf 1117015867454570708) (lf 9445872510601273245884) (lf 35737416622097)) (node (lf 68723839311917) (lf 17114587351) (lf 3309861) (lf 68723839311917))))) (node (node (node (node (lf 155655) (lf 139101174472891) (lf 53332555735073) (lf 3260711)) (node (lf 10134659219) (lf 13356277897) (lf 13429734148748914294828) (lf 3252619)) (node (lf 15369347237) (lf 15101206733) (lf 2023669) (lf 139653010145376)) (node (lf 11215908654132681342992) (lf 6376087635) (lf 69827176546398) (lf 11215908654132681342992))) (node (node (lf 11074084997) (lf 11732696719620923932718) (lf 15504023779) (lf 3309885)) (node (lf 10182981059645083369476) (lf 14631420108) (lf 1957999) (lf 1474612)) (node (lf 1368201) (lf 14430150867) (lf 16712114357) (lf 1368201)) (node (lf 3959857203) (lf 68725718556749) (lf 141304359002305) (lf 3959857203))) (node (node (lf 11208302727) (lf 9445602264933595480224) (lf 1099004218327990436) (lf 3260747)) (node (lf 2214764553) (lf 6376005711) (lf 140203773452495) (lf 131953475846196)) (node (lf 7315234853) (lf 9003002018649834406036) (lf 8523849851) (lf 7315234853)) (node (lf 9002857884217955877012) (lf 1135028616763703500) (lf 9482770506746634698944) (lf 9002857884217955877012))) (node (node (lf 11745239183) (lf 56630687883271) (lf 1108012517094375590) (lf 3277151)) (node (lf 1318945) (lf 8781650092566125265038) (lf 141303419363537) (lf 131955623329876)) (node (lf 4228243471) (lf 9076798001593970114710) (lf 68727664771132) (lf 4228243471)) (node (lf 8254906427) (lf 123710025162959) (lf 3293453) (lf 8254906427)))) (node (node (node (lf 1204359) (lf 139100905971885) (lf 53332488618016) (lf 3195179)) (node (lf 10403111059) (lf 972891882010476680) (lf 132507057823949) (lf 3342715)) (node (lf 125906229436549) (lf 132505178579089) (lf 2056439) (lf 138553766936676)) (node (lf 16174686383) (lf 16846135515) (lf 141304358985967) (lf 16174686383))) (node (node (lf 1006706695) (lf 140200686117039) (lf 59930162520101) (lf 3326271)) (node (lf 1237015) (lf 7315529805) (lf 69826572574799) (lf 1835104)) (node (lf 96768164659336) (lf 14430134419) (lf 16443547861) (lf 96768164659336)) (node (lf 12148170899) (lf 12839492372788973043788) (lf 141304358904033) (lf 12148170899))) (node (node (lf 13356032135) (lf 1459212463857246212) (lf 57731273252903) (lf 3342673)) (node (lf 2147647496) (lf 7449862223) (lf 1080995317645164718) (lf 117660629778496)) (node (lf 12684992677) (lf 1761367) (lf 8523833403) (lf 12684992677)) (node (lf 4161159190) (lf 69825498701915) (lf 3187075) (lf 4161159190))) (node (node (lf 44533509398537) (lf 14430101703) (lf 66527500755045) (lf 3195235)) (node (lf 53330676293649) (lf 62127843434513) (lf 1153054011731837104) (lf 123159664394326)) (node (lf 12819243183) (lf 15101272279) (lf 141304224522429) (lf 12819243183)) (node (lf 12550824091) (lf 15101321423) (lf 3244315) (lf 12550824091)))) (node (node (node (lf 2483101701) (lf 1564735) (lf 8302034753247350751392) (lf 3326251)) (node (lf 1220629) (lf 118761216049288) (lf 132507057627309) (lf 116557896908816)) (node (lf 6912532487) (lf 8855446076609906966672) (lf 2056403) (lf 139653412798566)) (node (lf 132504104607917) (lf 9224371956933029675162) (lf 9445881521099734106302) (lf 132504104607917))) (node (node (lf 1543626759) (lf 1581121) (lf 59930162274341) (lf 3293509)) (node (lf 5838659591) (lf 3984911095072614285324) (lf 13503521126143398363182) (lf 2031736)) (node (lf 1433773) (lf 51132995510293) (lf 16712130791) (lf 1433773)) (node (lf 29140480991253) (lf 139103053766869) (lf 141304224751841) (lf 29140480991253))) (node (node (lf 1188959098322862084) (lf 15369674949) (lf 495453140528414790) (lf 3293523)) (node (lf 155037179789339) (lf 14027448519) (lf 62129856946257) (lf 131954281152576)) (node (lf 1433647) (lf 51682885648406) (lf 16980598971) (lf 1433647)) (node (lf 2039989) (lf 69825364451415) (lf 3260675) (lf 2039989))) (node (node (lf 114908697059469) (lf 14430036103) (lf 1941613) (lf 3228009)) (node (lf 15101075617) (lf 62128917192721) (lf 1153054011597390000) (lf 136353804124246)) (node (lf 16040452239) (lf 136904298930389) (lf 9445872513900345000124) (lf 16040452239)) (node (lf 68723570860085) (lf 17114587355) (lf 3326241) (lf 68723570860085)))) (node (node (node (lf 2483200005) (lf 8523358271) (lf 9445746396616225063072) (lf 3309873)) (node (lf 3556941829) (lf 181425459019852) (lf 1135039063399366860) (lf 126453501706256)) (node (lf 127005338427527) (lf 5704933395) (lf 9224480056518695862450) (lf 138555109113976)) (node (lf 16174686353) (lf 68725718605909) (lf 9408965512754617893054) (lf 16174686353))) (node (node (lf 4765048839) (lf 292768064666468384) (lf 486445941139210276) (lf 3342663)) (node (lf 14429642899) (lf 14832738501) (lf 132507192058031) (lf 116560312827956)) (node (lf 3288703013) (lf 50583239688212) (lf 16577781975) (lf 3288703013)) (node (lf 29140413874196) (lf 139103053717709) (lf 141304224555201) (lf 29140413874196))) (node (node (lf 1187977) (lf 1026937276964839556) (lf 131407143297191) (lf 3293533)) (node (lf 12819112087) (lf 16040714439) (lf 508967238281003056) (lf 117661971955796)) (node (lf 7449485359) (lf 8191327264458147414166) (lf 2072701) (lf 7449485359)) (node (lf 4228358203) (lf 12913288357382577635406) (lf 3178761) (lf 4228358203))) (node (node (lf 3422724115) (lf 127008023044231) (lf 68727060930637) (lf 3211631)) (node (lf 55528894275589) (lf 16174948559) (lf 811091) (lf 126458870415456)) (node (lf 62126769446959) (lf 1794139) (lf 2089087) (lf 62126769446959)) (node (lf 68723570810925) (lf 17114587343) (lf 3326245) (lf 68723570810925))))) (node (node (node (node (lf 141838207991812) (lf 139100906021045) (lf 53332622934096) (lf 3309863)) (node (lf 10403094675) (lf 14027382921) (lf 13429788193594314162220) (lf 3187075)) (node (lf 15369412773) (lf 16174948557) (lf 2056437) (lf 126459138850916)) (node (lf 11216124835161333678124) (lf 8255168603) (lf 69827176546366) (lf 11216124835161333678124))) (node (node (lf 13221568645) (lf 12953575611) (lf 15436906723) (lf 3211583)) (node (lf 117110136283283) (lf 1679437) (lf 69826572574823) (lf 1572928)) (node (lf 11879620745) (lf 14698586323) (lf 16980549861) (lf 11879620745)) (node (lf 3557187603) (lf 12839366271999406669900) (lf 141304358969585) (lf 3557187603))) (node (node (lf 13355786375) (lf 1613893) (lf 1099008066820014244) (lf 3293515)) (node (lf 2147663892) (lf 7449747535) (lf 140203773452463) (lf 138550545711156)) (node (lf 7315365933) (lf 9002984002601856041108) (lf 8389615707) (lf 7315365933)) (node (lf 4228276263) (lf 1135030266232471756) (lf 9482770504547611443392) (lf 4228276263))) (node (node (lf 13892722831) (lf 1468229559387799623) (lf 1108016365720617126) (lf 3293535)) (node (lf 4362346513) (lf 1712209) (lf 141303419347153) (lf 136353669906516)) (node (lf 7449600047) (lf 123709622509781) (lf 68726725247036) (lf 7449600047)) (node (lf 4501284810151336230938) (lf 140202833862871) (lf 3326223) (lf 4501284810151336230938)))) (node (node (node (lf 9798992004) (lf 864795044787683500) (lf 123710025212065) (lf 3244331)) (node (lf 12013723795) (lf 114362498449544) (lf 132507057823917) (lf 1179664)) (node (lf 1368103) (lf 16175079633) (lf 2023651) (lf 139653278580836)) (node (lf 132504104607919) (lf 14832853147) (lf 141304358953199) (lf 132504104607919))) (node (node (lf 1543577607) (lf 17114341567) (lf 55531981545509) (lf 3350935)) (node (lf 188435) (lf 6241755205) (lf 69826572574767) (lf 1867876)) (node (lf 483373) (lf 14698569875) (lf 16443547829) (lf 483373)) (node (lf 12550824083) (lf 12839492374438441812044) (lf 141304358904001) (lf 12550824083))) (node (node (lf 1122313) (lf 1459221259950268420) (lf 61029808365607) (lf 3162451)) (node (lf 1269787) (lf 6375989263) (lf 1144046262788145326) (lf 123158187999296)) (node (lf 15906218149) (lf 52232641470535) (lf 13946306041455445753914) (lf 15906218149)) (node (lf 3355754518) (lf 53332690001999) (lf 3195139) (lf 3355754518))) (node (node (lf 44533509529617) (lf 15503843527) (lf 66528037642343) (lf 3228003)) (node (lf 1297089473536073744) (lf 62128917192781) (lf 1085498367919390896) (lf 125358687682646)) (node (lf 16040468655) (lf 136904298930391) (lf 139104127525053) (lf 16040468655)) (node (lf 1548349) (lf 17114603743) (lf 3293467) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 4362592315) (lf 9445746397716005191840) (lf 3178801)) (node (lf 3556941843) (lf 647245) (lf 139104127590605) (lf 117657408552976)) (node (lf 1324114368627269638) (lf 1728595) (lf 1859795) (lf 136355548954736)) (node (lf 132503030833297) (lf 1810525) (lf 9445881521099733975230) (lf 132503030833297))) (node (node (lf 2617368583) (lf 35738356260897) (lf 486445941139456068) (lf 3342661)) (node (lf 712727) (lf 14027432133) (lf 13503584177088541343790) (lf 2064508)) (node (lf 1532077) (lf 50583239802948) (lf 16712130775) (lf 1532077)) (node (lf 33538661720085) (lf 123709890928845) (lf 141304224751809) (lf 33538661720085))) (node (node (lf 9731907719) (lf 14295801989) (lf 495453140528414758) (lf 3342675)) (node (lf 14698111123) (lf 14966989007) (lf 62129856946225) (lf 136352327729216)) (node (lf 3288719399) (lf 47834259308566) (lf 17114816731) (lf 3288719399)) (node (lf 2040001) (lf 69825364418639) (lf 3293443) (lf 2040001))) (node (node (lf 114909770817677) (lf 15503777927) (lf 68727060930661) (lf 3342697)) (node (lf 1351717) (lf 12396644407632502292496) (lf 1007715) (lf 138552827412566)) (node (lf 8781505959783715618958) (lf 16711885013) (lf 9445872513899808129212) (lf 8781505959783715618958)) (node (lf 35738221977645) (lf 140202699579599) (lf 3178789) (lf 35738221977645)))) (node (node (node (lf 4630683653) (lf 69823350956079) (lf 1859683) (lf 3178813)) (node (lf 5704425477) (lf 1695949) (lf 1080994217999302828) (lf 131951059927056)) (node (lf 126455515504774) (lf 6107619411) (lf 16980582645) (lf 139654620758136)) (node (lf 132504104607889) (lf 53332555767885) (lf 141304359002361) (lf 132504104607889))) (node (node (lf 2582715319200744800263) (lf 35738289045536) (lf 1099008066820260036) (lf 3162443)) (node (lf 14429642887) (lf 15906480325) (lf 140203907735759) (lf 123157382692916)) (node (lf 4094042157) (lf 121510330671253) (lf 2039929) (lf 4094042157)) (node (lf 32988905898004) (lf 1008927827197329612) (lf 141303956250849) (lf 32988905898004))) (node (node (lf 1207006484530044932) (lf 1630279) (lf 1108016365720846534) (lf 3342685)) (node (lf 999887088542466190) (lf 13893165199) (lf 508967238012370992) (lf 123159530176596)) (node (lf 4228243495) (lf 9076798002144061571222) (lf 68726792364093) (lf 4228243495)) (node (lf 4094124083) (lf 123710025195735) (lf 3227913) (lf 4094124083))) (node (node (lf 5570207763) (lf 1035945575865442438) (lf 68727060930605) (lf 3244399)) (node (lf 1315079681447600132) (lf 14027448465) (lf 811059) (lf 131956428636256)) (node (lf 35737416605713) (lf 6376104027) (lf 69827243663423) (lf 35737416605713)) (node (lf 11658630518499585720364) (lf 1843297) (lf 3162407) (lf 11658630518499585720364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c8e13083cf06a5 0xd52392c5450b11 0x13e419b47278632 0x8b409d47298ac2) (w 0x13e42c442298452 0x15ec2838576845b 0x15ee05081ba8aef 0xfdc1ad472b8346)) (q (w 0x13fc0e7472d8a76 0x284063472f88b2 0x110c28484468e63 0x111e2fb81008887) (w 0x1cce00385cb0b9a 0x161a39ac0b7018d 0x14542c94737894e 0x13ec0e647398a22))) (q (q (w 0x1cf61f182a48e77 0x14041aa473f87da 0xd2c28583428e83 0x15c428a83448687) (w 0x68c0e6434b8a52 0x1d162a885708e87 0xc6419c47478a52 0x1d2e29d835e8e93)) (q (w 0xd761ae851106c5 0xd1a3a6c3e504da 0x18123a7c0a904ae 0x167c3a246058d02) (w 0x8ac09d47458a3e 0x108422a4227844e 0x1b5c1bb86ca8457 0x15442d285748ea3)))) (q (q (q (w 0x16ac2cf86d88ea7 0x1c842db86da8eab 0x13040bb47558eaa 0x1d6634486408eaf) (w 0xd4a3adc5510ae9 0x147c2a0475d8632 0x1d8629185408ebf 0x137a3b1c59f0a81)) (q (w 0x169436b476588de 0x1d563aa871d0e3e 0xd823b3c27308c9 0x15142c2476984e6) (w 0x1db627c85848ed7 0xcea3b7c2510681 0x15142c347718632 0x1dd62a885728ee7))) (q (q (w 0x14ec1fd827506c5 0x1dde13a835c86c7 0x15143bcc21d0b11 0x1df623686fa8ef7) (w 0x72a3bfc1a30379 0xd0a0b0c16502c2 0x14dc37c478184a2 0x14a437347838a66)) (q (w 0x14a435e47858a3e 0x19a432347878a56 0x1e26099829d0c26 0x3a3c5c4c10275) (w 0x176c30a478d84ea 0x129c2c546158266 0xa4415b82928f1f 0x1e4e13a83608f23))))) (q (q (q (q (w 0xe523cac54b0b11 0xeec20947978aa6 0x1e6e280833a8f33 0x1342309c6130265) (w 0xafc275479d85ba 0xe2c15e82a48f3f 0x1e8620d841d05b6 0x13d23d1c4a50b15)) (q (w 0x141c2cb47a58326 0x1ea611683548f4f 0x6ea3d5c4770acd 0xe3428e47ad8346) (w 0xb9c0278294871b 0x1ec62a285648f5f 0x1ec23d9c21d0395 0x95422247b583f2))) (q (q (w 0x156e2ad851c8f6f 0x1ee614e87590cf9 0x13ec3bc47bb896a 0x1efe2a885928f7b) (w 0x183c3e0c6850ba1 0x53c25047c3800e 0x4ea3e2c43f088a 0x190a3e3c207041a)) (q (w 0x1f0614e80070f82 0x190a3e4c1a30371 0xf441a947cb8d0a 0x1f3e24b843e8f9b) (w 0x14723e8c21d047d 0x72a3e9c1af0aaa 0x68c0e547d589fe 0x17662ed85d88faf)))) (q (q (q (w 0x176e19b84fd086d 0x1f5a3ecc5450ac1 0x13f419d47db843a 0x1f7e07584088fbb) (w 0x15923f0c1d70d99 0x7e40dd47e383f2 0x1f9e05087e58346 0x13b416a84950549)) (q (w 0x52c27547e989e6 0xdac2a047eb89e6 0x3ac11d47ed8a46 0xddc2a047ef83f2) (w 0x8ea3f9c5230fe3 0x43c0e847f583f2 0x1fe61e483588fef 0x1fee27587eb0945))) (q (q (w 0xd623fec5590275 0x20061e887ff816e 0x102a401c47f0ac5 0xb9c206480585ea) (w 0x202613986aa900f 0x17462e985d1000d 0xd5a2e9c521087d 0x203618c880b816e)) (q (w 0x1582407c0ad018d 0x25419e48118562 0x205608c813a9027 0x158240bc0a10efd) (w 0x1f0c099481988ee 0x206e27d81ba8f87 0x1f8e3f181f90142 0x1582307c60f0265)))))) (q (q (q (q (q (w 0x10da40ec33909f2 0x190c14e481f89ee 0xcdc27c85648c87 0x208e05081bc9043) (w 0x6c2412c0a10d49 0x126422040918122 0x20a607586a6904f 0x1a415c4fb0b11)) (q (w 0x202a2e5c5cd0b96 0x2843a445cd84be 0xf443ae482d8742 0x20be2a288188ebb) (w 0x1472418c3f50b39 0x1f8c3f04833865e 0x25406347e18742 0x20de2a88594906b))) (q (q (w 0xd5a41cc21503a1 0x68c0e7483b8632 0x20fe1da82a4907b 0x14040e74841877a) (w 0x96c222484386ae 0x211e05b8842908b 0x211a424c09d0199 0x2136087884b84be)) (q (w 0x213e0dd84fb0ac9 0x20222f5c6870bd5 0xd7a404c10f1096 0x7f42b1484b864a) (w 0x1d64330485188fe 0xf761ee8759853a 0x4de10881370425 0x1052108c1f90ac5)))) (q (q (q (w 0xaec276421387d2 0x13f422a485389e6 0x19403d485586ae 0x2166253858490af) (w 0x216e29a842508c9 0x217619583df06b5 0x115a42fc3ef0b2d 0xf1420948618842)) (q (w 0x219616e84ce90c7 0x1152433c4fd08b1 0xc1420e486989ee 0x106a436c3bb10d7) (w 0x11dc2b1486f87d2 0x5de032817690e3 0x21ce087825f08c9 0x212a433c86706ad))) (q (q (w 0x122c2b9484b86ce 0x21de023846490eb 0x13ca43cc53908c9 0x1764003487b861e) (w 0x21f61f3835c8bb3 0x1ea43fc53d08c9 0xc3c27a488180c6 0x221613b82929107)) (q (w 0x13723a5c3e70e95 0x1ff42ca4887894e 0x222e18782929113 0x10fa446c3b90689) (w 0x4ea447c48d04a6 0x117a102c20b040a 0x13043fe4891884a 0x18ca449c59b0b2e))))) (q (q (q (q (w 0x1f2e127829d0f96 0x1ff409d82310b2d 0x1664286859a912b 0x166e1b6874c8b33) (w 0x2423a6c5370fd9 0x2fc1b1409183da 0xd8e29687b683db 0x21123dbc527104d)) (q (w 0x175c00347ed8a5a 0x173e2e780068baf 0x4ca003c5d5000d 0x183409945d58c16) (w 0x4ce30881328c17 0xa72306c63f0539 0x191414e46118c82 0x1906323829c8c7f))) (q (q (w 0xc8a14ec6490539 0x194419146458caa 0x192632983228c8f 0xc8a328c6570645) (w 0x19bc21143238c9e 0x194e33884228c9f 0x153a211c66d0845 0x1a2c2a746558d1a)) (q (w 0x17fe34385fe8a9f 0x18322eac6870ba9 0x1a1c191460d8d0e 0x173e34485ce8647) (w 0x1842305c6890c15 0x1a2421146118d12 0x177e34285de8847 0x180a2fcc6850bf1)))) (q (q (q (w 0x1a1431946038d0a 0x18e634286388c67 0x191a32bc6850ce9 0x1a1432746478d0a) (w 0x178e34085e28c9f 0x1a30dc6810c35 0x1a0409940078d02 0x18fe340863e8267)) (q (w 0x17ba2f2c6690bc9 0x19a42f945ef8cd2 0x18d633486348be7 0x192a31dc6690c75) (w 0x19a432e464b8cd2 0x199e33486668cbb 0x19022ebc6690bad 0x19a432246418cd2))) (q (q (w 0x18b6317862c8c8b 0x17f22f3c62f0bcd 0x18bc2f845fd8c5e 0x182631786088be3) (w 0x17d22f0c62f0bc1 0x95c00745f58c5e 0xd141a183290c5f 0x1ada334c5290772)) (q (w 0x95414a466d83f2 0xfac152466f861e 0x5442ba467187c2 0x1454340c49f0ceb) (w 0x14a41a28343057e 0x13b21a5c3b90696 0x60c11f46858972 0x1c3c238871a8d0f))))))) (q (q (q (q (q (q (w 0x1c3423887188d13 0x11b423887108d17 0x209e0fc86a48d1b 0x104a340c6810ae1) (w 0x12942c348458602 0x150e289854308d2 0x158244bc6310499 0x1f0244cc43909ee)) (q (w 0x127a44dc31d0636 0x1e6c0dd414f829e 0x22762a88596893f 0x1e5244fc0af0ba1) (w 0xbbc14e4795879a 0x20406948a185d2 0x228e2a585848103 0x11e426d48a59142))) (q (q (w 0x228e1e688a2914f 0x1222454c1a90f85 0xcf2244c6410cf2 0x6ac0e648ab8562) (w 0xcda457c0af115b 0xf3420448b18732 0x14ec44e48b38732 0x22de28081cc916b)) (q (w 0x188a45cc5550ae9 0x80e10186238266 0x16941fd822f1169 0x1e00385e89177) (w 0x15d22f4c3690689 0x9b439648bd8582 0x23061de876e917f 0xfe4461c3f30549)))) (q (q (q (w 0x10842538454918b 0x232627d81ca918f 0x136a02bc0571101 0xbbc206488188ea) (w 0x227e059889e9197 0x136a466c2730d61 0x2fc3bb48cf894e 0x234623b84368eef)) (q (w 0x7fa469c3a10819 0xe8444c48d58c3e 0x4cc314489988ee 0x235e0ee8629844a) (w 0x140a3c9c0bf0f25 0x15242b248d98352 0x237629d859c91b7 0x161a3a7c5310e9d))) (q (q (w 0x1dd246fc15902ba 0x232446f48e18b4a 0xd6a464c15902ae 0x121a471c53d04e6) (w 0x176431b44878282 0xd7a472c01f049a 0x1efa473c32506d2 0x5c43e348e98b42)) (q (w 0x5640ab81d091d7 0x23be09f856691db 0x1582478c1f311b5 0x207e24082a9103e) (w 0x1b6a003c0070149 0xec22c40a587f6 0x5740ab886091e7 0x23de210843891eb))))) (q (q (q (q (w 0xce419e82491135 0xb24166845491f3 0x23ce01c88f291f7 0x1c82243c2ad090d) (w 0x9cc43f48fd87f6 0x23fe25c84f290ff 0x10f2480c421086d 0xeb2481c2af0566)) (q (w 0x18fc2e8865b0132 0xc942f449058c86 0x16842d286d48bd3 0x1b6c2dd871a920f) (w 0x16bc3904907920e 0x241e48387190db2 0x12e4484c27308bd 0x243621088f29217))) (q (q (w 0xf4c20582c70b09 0x244610c823a921f 0x23ba489c42d0a05 0x12e42e448ef8282) (w 0x1da248ac5970b3a 0x3a48bc32506d2 0xf241ae49198152 0xf4c2c4491b84be)) (q (w 0x247e2a68586923b 0x24861a382bd0785 0x1dd2491c4bf0f7d 0x2496295820d0926) (w 0x249e29585a10eb5 0x24a615482ad0e51 0x13d2495c6830969 0x7ec3e1492d88ea)))) (q (q (q (w 0x24c625c8460925f 0x8fa488c1f31221 0x145c22f4933843e 0x24d613984b906ca) (w 0xcda49bc5130b39 0x1ef40e649398636 0x16bc11488928f7b 0x63c11488889277)) (q (w 0x1662444c5af032a 0x3c4122493d845e 0xc94471493f833e 0x12942c248e386d2) (w 0x250e13982929283 0x15ca4a2c2a30785 0xb1420449478aaa 0x1efc0b988949293))) (q (q (w 0x119a492c925116a 0x124c2b9494b897a 0x224a4a6c13b0f8e 0xf34320494f8466) (w 0xf34321495187a6 0xc6c458495387a6 0xc941b583449163 0x255e2d3874c92ab)) (q (w 0x10324acc3a10811 0x63c09d495b85e2 0x145c2324195832a 0x11dc2ed495d86ca) (w 0x9b415245db8742 0x2586192874e92bf 0x9024b1c5470ac1 0xfe41ad496583f6)))))) (q (q (q (q (q (w 0x974148496784da 0x29c48c49698f22 0x1ef610e87bc9233 0x25ae14987910629) (w 0x9e14980270515 0xd1a4b6c25d0515 0x7bc2b3496f814e 0x25ce0b984cc92e3)) (q (w 0x3a45ac8b50f7e 0x12fc3fd4975865a 0x12441de874692ef 0x1304119859492f3) (w 0x14cc2d3854092f7 0x25fe16c84ce92fb 0x23d610d88f5047d 0x26060c9818d0275))) (q (q (w 0x102a4c1c0f70259 0x18d433c48fb91f6 0x7c4c2c485049e 0x1ca24c3c339028e) (w 0x15924c4c4810492 0x2524206498b8a8e 0x86c08981ca9293 0x263e08a81ce931b)) (q (w 0x184c30785d7113e 0x115408a82689323 0xb1c16184549327 0x5fc12048fb91f6) (w 0x265623a856682ff 0x242a4cbc3f106b5 0x27c19e490b8a76 0x202423049998496)))) (q (q (q (w 0x266e299880988be 0xf061e382a10781 0xf1e1f682fb0835 0xd1a4cec2db04fd) (w 0x16e42b8499f8a46 0x268e1dc83429343 0x22224d2c48b0ae1 0x21da444c5390972)) (q (w 0x123427a4045808a 0x1eae0fc87aa90ef 0x13824d3c5a5106d 0xb9c14749a985ea) (w 0x172c318824e9357 0x26be2128440935b 0x20222e9c4250ba5 0x16124d8c535084a))) (q (q (w 0x9cc14549b3895a 0xc941a049b586e2 0x26e6403828e936f 0x26ee1b982550681) (w 0x26f6210846b0871 0x23be0fd88ef0481 0x73445781131151 0xc3c20d48a983a2)) (q (w 0xe1419c49bf86da 0xac1a249c186fe 0x271629189c38682 0x1a1a4e3c0eb018d) (w 0x68c28149c9843a 0x273626085989397 0x273e187836d0825 0x117a4e8c3110829))))) (q (q (q (q (w 0x14e426289d384de 0x14e425c859293ab 0x27660f088d893af 0x16624edc53d1211) (w 0xd1a4eec4bf07d6 0x14f41b049df84aa 0x1da629e876893c3 0x278e25f83fd0b31)) (q (w 0x12444b6c02712d9 0x2796441830f06da 0x149c2a8820b0ae5 0x17e408049e78932) (w 0x27ae212836293d3 0x22324f6c2550885 0x15444bd488d8a52 0xd7c16d836093df))) (q (q (w 0x14dc1b5835e93e3 0x1d8e299876293e7 0x8ea4fac5350a81 0xaf41a349f7843a) (w 0x24841a249f9868a 0x27ee13987909243 0xd7a4fec0f30835 0xdac025c35b0096)) (q (w 0x15024ffc537064a 0x280629b836f0b7e 0xd82501c48b0881 0xfb42094a058092) (w 0x164c4b98596940f 0x732504c53312e7 0xf443bd4a0b816e 0x277e29689de941b)))) (q (q (q (w 0xda4460c5291181 0x3a44024a0f864a 0x28461fc8776900b 0x21e24d2c5271349) (w 0x21e613b84250236 0x284e1f4836d0eed 0x13d250ac4a70ee5 0x9541a14a178336)) (q (w 0x251e24589469433 0x111250dc32913bd 0xf7c3cb4a1d884a 0x21d629388748f2f) (w 0x166250fc21d0471 0x15c2510c2d705b2 0xadc15d83410a2a 0x9cc2334a238a52))) (q (q (w 0x7ec4014a258a7a 0x289e10e81cc9007 0x28ae05b8a298346 0x6e24fec3ef13f9) (w 0xf242c54a2d83f2 0x1f8a517c21d06b6 0xbf42794a318742 0x13d416c84ec9467)) (q (w 0x27be2d089ee946b 0x1032492c5a11249 0xa2a3d7c0cd0f5e 0x9b417e8a3784aa) (w 0x28ee13782929473 0xd7a4dbc255136d 0xd7a51ec32b07e6 0x145c21f4a3f8656)))))))) (q (q (q (q (q (q (q (w 0x290e18782949483 0x154424585a10ae1 0x14a41a04a458a4e 0x168c3a34a478772) (w 0xf2420a4a498772 0xfae1f589229497 0xa2c01382bf04b9 0xa7c18089769247)) (q (w 0x1d040e749778b5a 0xd7c13e8974949b 0x9fa4bac53d06ba 0xa2c14a82dd008e) (w 0x294629c845e949f 0x119a48bc53d122d 0x1e22529c4b90a72 0x1d8252ac2210446))) (q (q (w 0x28c2ec476186ea 0xe844104a578136 0xecc195879694b3 0xbec18282a48f2f) (w 0x2dc3a081cc94b7 0x5440f4813a8e83 0x26da52ec5750ae2 0xcac4cb49b78a5a)) (q (w 0x7f42b249978a76 0x1dbe1db876e94bf 0x19524f4c9e90c1d 0x5142b34a61870e) (w 0x5d417184cc94c7 0x7f453181b882eb 0x73c01e835694c7 0xb0c1354a658176)))) (q (q (q (w 0x8741e887a894cf 0x25861b489608f53 0xd52534c6390cfd 0xda44ef476d8eda) (w 0x145c1b14a6b864a 0x12e429c883694db 0x11d40f7857894df 0x10342708241072e)) (q (w 0x29c60c182f501da 0x1922484c4251211 0xf442c24a738c7e 0x14e42cb4a758a8a) (w 0x252e08c894a94ef 0x29e629682550691 0x1192519c4bf1465 0xa5253dc11b04ee))) (q (q (w 0x12e44cd4a7d8576 0x2a061bc854094ff 0x2282541c39f1195 0x1072542c0550bc2) (w 0xaac1d642d785ae 0x1f7e1e887de950f 0x2a2618783730839 0x243c16184f90f99)) (q (w 0x124418584f49517 0x121e26c8486951b 0x27ca26cc52312a9 0x16944f34955864a) (w 0x27ce2d08a6e93cf 0x19ba4dbc369136d 0x11b4486466f86e6 0x202629a8808921b))))) (q (q (q (q (w 0x27ea4ddc52d1375 0xae451149fb86e2 0x251e29389469447 0x19a251cc3691471) (w 0x11ac463466986e6 0x24d629d8934918f 0x262247bc46d11ed 0x14ec45a4989874a)) (q (w 0x234623888d0916b 0x25322a1c50d0a85 0xa7c4a2494d8a56 0x25960c08964928b) (w 0x279248ac5391229 0x143c23349e58b72 0xaac40f446388c6 0x207e1d2892888cf))) (q (q (w 0x3a492c53b1249 0xe7c14e492980b2 0x3f40de4a6f8732 0x2a462d187be951f) (w 0x65e249819709e9 0x19e2549c0b70e4d 0x2c41ab464b8c96 0xc3c20c4a958642)) (q (w 0x7740ef81ca952f 0x5643ea84569533 0x2dc06447d582ba 0x15442d28a769537) (w 0x124c106857694ef 0xc3c1b98412841b 0x2a7e0588354953b 0x2a86308866107b5)))) (q (q (q (w 0x24641a482830689 0xa741ce83369547 0x73a552c5d9135a 0xcda553c0b90356) (w 0x24ba554c3a51022 0xce419b8565003e 0x163c2c6851c925f 0xb5e16b84168b1f)) (q (w 0x2aae1c08385080d 0x2ab60ab816309bd 0x217a4d9c4f91365 0xe143244aaf845e) (w 0x2ac60fd85648c93 0xd72559c0e702fd 0x25d255ac043008e 0x2e00583e9017a))) (q (q (w 0x25d629e827310b9 0x2ade2a583d50b09 0x9aa55cc73b0b0d 0xf5c3c44abb8c7a) (w 0x12642b84abd87aa 0x145c1a44abf8d02 0xaac20443498a12 0x16cc3af4ac18816)) (q (w 0x95c148475f8a6e 0x175c30381169587 0x2b1e31f865a958b 0x2b2637789eb0de1) (w 0x2b2e02a85cb0bb9 0x162a566c5d70bf5 0xc1c2754acf87ae 0x88c3eb4ad18922)))))) (q (q (q (q (q (w 0x122c27a4ad38226 0x2843544ad5861e 0x118a56cc1bb15af 0x19641d34adb902a) (w 0x743994add8c1a 0x91256fc1b90376 0x1f5a0a5c1510296 0x29543c4877302c6)) (q (w 0x7f40fa83a5073a 0x161416284da95c3 0x4e41074ae3895a 0x57425a4ae5826a) (w 0xd0c011828c82bb 0x68c5054ae784ae 0x2ba612f84629417 0x2bae321863904d5))) (q (q (w 0x322576c163022d 0x11fc3c44aef8142 0x26ae12f89aa88ff 0x2932578c0e90819) (w 0x176455d4af3816e 0x1184426845e9577 0x2bd61908502909b 0x269a57bc64f0a05)) (q (w 0x21c00749a78a72 0x2dc3de402b8056 0x20ac0e54af987a2 0x22de45b880a95f7) (w 0xc944e14afd816e 0xcda57fc3b90a52 0x3ac1204b01872e 0x2c1600e80fe9607)))) (q (q (q (w 0x2c1e0a181470871 0x219e13280bb10cd 0x183a584c0eb047d 0x1582585c0ff0bf2) (w 0x2812586c547073a 0x18543414a05809a 0x2c461b9888a961f 0x158a589c4ab0f11)) (q (w 0x87450a4b158a8a 0x2c6605b8354962f 0x2c6e23d84790f11 0x264258ec2151415) (w 0x2c8604e8b1f812e 0x1f02591c5d90ca1 0x6940dc4b25812e 0x2ca61ce8938964f))) (q (q (w 0x17a2595c3d70539 0x86448f45e98a52 0x84e1b68212965b 0x2cbe2a3837f0ac1) (w 0x1024205839b1141 0x2c405a85d89663 0x15240fa85629667 0x2cde09f8788966b)) (q (w 0x102a59cc54510b1 0x91c3b84b3b9142 0xcc0188842967b 0xc4420c4843816e) (w 0x20c0f180d4967f 0x2d06305860083c7 0x11f42b082ab09b5 0x2d065a081169687))))) (q (q (q (q (w 0x86610f82190c25 0x20ea5a2c8690e6d 0xc645544b47921a 0x1cde2a687369693) (w 0x256a5a5c3cb0f11 0x454433495b8746 0xb3416284de90cf 0x2d3e2d1889c969b)) (q (w 0x2ccc2ec826506ad 0x93c1bf893896a3 0x140a5a9c637053a 0xb2c3b543838706) (w 0x2d5e1eb835316ab 0xeaa5a3c265168d 0x9fa5acc63f0cb6 0xa3c03d82df00c6))) (q (q (w 0xa3c187837a80c7 0xa6c135437b8522 0x2ccc31e865f0756 0xdec02780c9016a) (w 0xd4a1d5c34d04be 0xe744c54a6794ce 0x2d6e24185629317 0x1a9a5aec21b1151)) (q (w 0x2ccc53742098412 0xce420083cf018e 0x189c1124b5f8632 0x22bc0d581e296c3) (w 0x210c14e85f10bb2 0x2a6c4e082af0496 0x202c16483390676 0x78e05b87270632)))) (q (q (q (w 0x158a53bc22f14ed 0x11442814b638a92 0x2d9e10e858696cb 0x26b25b4c2af1359) (w 0x5c3e54b6b802e 0x2db61ab80c90592 0x10045b7c0170199 0xc6419d833916be)) (q (w 0x1c9c4e08b6c96bf 0xc6419c833b055e 0x7425b8c0b716db 0x2dd655c8b7388a6) (w 0x2aec33083db043a 0x2aa25bbc2c90b9e 0x188c1004b7989f6 0x2dee075840c8c47))) (q (q (w 0x118a5adc1fb16b5 0x7cc5b147a38f46 0x2df6257858a96c7 0x2dfe25c842514a1) (w 0x2e061d2839d0c85 0x2c9a5c1c48b0885 0x114c26d4b2783ea 0xce45b4833a970b)) (q (w 0x2e1e27d856096d3 0x224c3df81e90f15 0x2e0c21f814d0a1e 0x154443a848b0a4e) (w 0x1e2e2a982a4829b 0x224e2dc85bb0d9d 0x1b3a5c4c5bd0e09 0x1b6a5c5c5a50b46))))))) (q (q (q (q (q (q (w 0x2caa5c4cb8b1712 0x10944984b2b87aa 0x144c21f49318a72 0x14e42638a909717) (w 0x22b605c88ac971b 0x1b0a5c7c425087d 0x29de35d86c914ee 0x23620e3c1c70a05)) (q (w 0xb2455048d98a92 0x2e4e10d86129723 0xa9246ac5d511a9 0x68c5324b9585f6) (w 0x1ab25ccca57172f 0x123c1144b9b81ea 0x2e7e0e98824973b 0x2e86082848f0881))) (q (q (w 0x110a5cfcb9f0e91 0x7125d1c105091e 0x110c28c847512e2 0x25c619b8247088a) (w 0x27325cfcb9f0d4d 0x2e963e389cd8466 0x2e625d3c2330275 0x2ec4764b998632)) (q (w 0x86c456823f0ba2 0x23c447786129753 0x8dc39d4ba99752 0xd5a39dcb490ace) (w 0x2ccc06585d90066 0x2eae18c80eb0132 0xc6419b82b10e75 0x2eb627d81b88e77)))) (q (q (q (w 0x2dec5d582a90539 0x1d2418c8337003e 0x2e7c5bdc3cf0796 0x24bc5ae8aba9757) (w 0xd5c55888f11086 0x22a455d492f8632 0x32c11b81d1007a 0x2d7430748a9925e)) (q (w 0x114430a8652925f 0x2a9c281821b0856 0x2ea203ec07d115a 0xf6c39d86630cce) (w 0xa6414b801f016e 0x202a215c319066e 0x1cee18c86638592 0x2dc1ab807d1151))) (q (q (w 0xe1c597898b1562 0x7c5d5873b1542 0x23c43a48319066e 0x2eac5cf842b173e) (w 0x4f411c407d8e92 0x184a215c1b915be 0x1ada39dc1f103ee 0x28435f407d80fa)) (q (w 0x2acc17b84e08e93 0x24bc583847b0302 0x193428185d10352 0xc645a88421168e) (w 0x20e442f42f7816e 0x1ac455d8539007a 0x2c1c559868e8c9b 0x6a41bd892f00ba))))) (q (q (q (q (w 0xbdc28185d10d66 0x168c3268421168e 0xb2455083870d5a 0x154440580b704be) (w 0x1f429f834d0666 0x91c19c80991332 0x2dec18c83370492 0x1a3a124c6b9173e)) (q (w 0x143c54842f781ce 0x41c26d8445094a 0xac435686af0d66 0x14ac1e48aa10552) (w 0x1f418c8337048e 0x22a65a8864c86f7 0x2dc18c880b16a6 0x154414c86ad0b46))) (q (q (w 0x16840a686ae925f 0x1f41e4892f06f6 0xce404c801f16f6 0xc645cf8337048e) (w 0xc6412486b90cc6 0x536210843a80fb 0xce2124c0a10d81 0x1f618c807d104a)) (q (w 0x24121bdc4a50b31 0x2dc04f80cb1086 0xe7c20083a106fe 0x249a482c07d079e) (w 0x2d7a493c5a1174a 0x198c5504905920a 0xe941bf83190cc7 0x78c5b6492f80fa)))) (q (q (q (w 0x24be49786b69563 0xcec04f80991151 0x2d641ed82af0cd6 0x203405b85a30592) (w 0x1f41bf83190d5a 0x241449785510aba 0x22a60f9823a80fb 0x241629781071439)) (q (w 0x24be05b88251561 0x2dc2028c0510195 0x1f435c41e383c6 0x13d40b787c680fb) (w 0x12441838ad10ae6 0xff41524ab18a56 0x13c25a3c3f515a3 0x81c3e389810982))) (q (q (w 0x15c42b982b9040f 0x15ce29585510922 0x16842b98b47124d 0x2d660108b6896a7) (w 0x2d760fb80f90371 0x1cca03ec07d1525 0x8fa399c02103ee 0x45a5afc21b02fa)) (q (w 0x2a9c4568b7182be 0x24bc0e986a696f7 0x181c31d826a973f 0xf45d4c117174b) (w 0x2ae40e8845302c6 0x8741eb831906ae 0x58c5d44bab80fa 0x162c57d82cb08a6)))))) (q (q (q (q (q (w 0xc641a9803b043a 0x176203ec07d0e4e 0x2eaa5d7c099013e 0x12bc2c34bab816e) (w 0x2e7c5d5807c9763 0x2eae0a281b880fb 0x2ece2c3815d0471 0x2ed62e085b90db1)) (q (w 0x29725dbc4af09b9 0x50c080494b9296 0x1f5c576858a9773 0x2196432846095db) (w 0x1eda3adc59f0eb5 0x12f42304105820a 0x2eee1f682a48f6f 0x130e0c684c309e1))) (q (q (w 0x1c9a5dec7c70ade 0x16e44d24bbf87a2 0x21a625388689783 0x8f25e1c21d07b5) (w 0x237c5db423d8306 0x2f1e01e8aba978b 0x115a5e4c0b7177d 0x11fa255c4ab0226)) (q (w 0x58c2c3447f88fa 0x138416384dc9797 0x14cc2d48540979b 0x22525e8c379179f) (w 0xc045de494f929e 0x12341298442977b 0x4ec40a87b697a7 0xecc1dd82a48f6f)))) (q (q (q (w 0x6d60da843a97ab 0x9fa21dc17d176d 0x2ede148829505aa 0x11125ebc4a508c5) (w 0x2f1a5ecc5050a1e 0xd5c39381cf0592 0x43c0e74bdb8632 0x2f7e256878897bb)) (q (w 0x235a5f0c0210675 0x282c0e788d782be 0x299e533840697c7 0x13d25f2c30b0839) (w 0x248c4414be7860e 0x19b6336872a9247 0x1f0613282610f81 0x2f5a5f4c1150f85))) (q (q (w 0x2f845b44bd784be 0x3b43434b69837a 0x2f861cf87ca8d0f 0x2da419d83390006) (w 0x3542f585f697d7 0x7dc0f881010732 0xce400180b90106 0x68c5b481bb037a)) (q (w 0x45f040d58632 0x162c2298aec8bd7 0x208a3aec7db0eba 0x1cce05081bb0e66) (w 0x2b3a4d4c1831351 0x85c5c94acf895a 0x131c119883695db 0x144c5014b938a72))))) (q (q (q (q (w 0x1dd25e0c5271782 0xc2c1524be18932 0x127c5ac81be97db 0x2d660c18240893f) (w 0x7745f7c1430c45 0x2fce10e878e97e3 0x2872031c05d00c5 0x9725fac0f7048e)) (q (w 0x4a40958a03151a 0xc3c44580270516 0x2fe61bc89f497ef 0x8a25fdc0e50e69) (w 0x2ff62cb89e793ce 0x15442ca82e11139 0x1e2e3c5868097ff 0x8cc3e38be11129))) (q (q (w 0x12ec2314be1913a 0x300e0eb86a69803 0x301612c810d0889 0xce45338a570c79) (w 0x28d4152463d8632 0x10fc2a9819504a6 0x280e2938a02946b 0x21d44a385131469)) (q (w 0x269a51ac48b0a4e 0x11c437d49a7898e 0x131c2304a578dfe 0x9640848a1c94cf) (w 0x2196432846484b3 0x269a603cc030d69 0x8a6102820b0452 0x269e3b88b6f1359)))) (q (q (q (w 0x2dbe40b8bb90e55 0x1f43bf84330ee1 0x24be0e9892e9773 0x302654983d10d59) (w 0x1c26384846f0e0d 0x302e27684bd0409 0x1dfa0cac9470329 0x30024a3c77117ea)) (q (w 0xf245494bf584de 0x20545334c0193ae 0x1f3a533c5390276 0x124427a47cf84a6) (w 0x303e18c8336981b 0x4ea608c1a117b5 0x64442b4c138926 0x215e25d89d28323))) (q (q (w 0x2e9a4e9c10f17ad 0x133441b4ba78462 0x20de17d8a06899b 0x2f7a503c5d70e75) (w 0x17ac19d4bd7895e 0x1cd22f5cbeb0672 0x21b439f4bdf81d6 0xf1e1e38bd5082e)) (q (w 0x1a025f5c3f50549 0x2ffc2664c158576 0x7a60f4820e899b 0x1cea60acc150ae1) (w 0x12a45894c1782fa 0x24c1c983309627 0xcc61b689748127 0x2bfa1c9c53d1211))))))))) (q (q (q (q (q (q (q (q (w 0x14844fa490986ce 0xfae2d183ea92eb 0x2a32557c5b1155d 0x14845404a8d8b72) (w 0x2bfe2978c049503 0x249256ac5b915a9 0x11bc443492587f6 0x257629e895c910f)) (q (w 0x2a8a2b9c5a10ae5 0x2b544f24aa38a62 0x1f5608987d493cb 0x2ef2002c00516f5) (w 0x16e45fb4ad58b72 0x2a9644d8aa496f7 0x2fe25b5c03316d5 0x29725dec51f0b6a))) (q (q (w 0x2e7a44ec89d171a 0x147c5e84b8d97be 0x2536118894c97ef 0x104a602c5510466) (w 0x1ab260cc3e30766 0x2f4435c4c1b971a 0x304a5e8cc1b0a3e 0x15562ba85770aaa)) (q (w 0x16d41bc8bfb078d 0x2dc5df8a2b0d7e 0x2efe0ea8bd1173e 0xe5c1238b8b0af1) (w 0x2f460a384dc9717 0x12d25dfcbbf0d69 0x25344f94a6994d2 0x25362d085511726)))) (q (q (q (w 0x166245ec8bd0ee9 0x13b41df816d0716 0x13044d2848b1562 0x16842a888750f8e) (w 0x202c5e381d082db 0x22b418c809f016e 0x13b64128bbe8983 0x1d8a558c5b313e9)) (q (w 0x75427647638a3e 0x2e2c19c44ed8d6a 0x206a5c5c3190ee2 0x16142c580a1046e) (w 0x1f3416182cb0816 0x2baa40dc31907a2 0xec31e839f0732 0x1f3440d831906aa))) (q (q (w 0x162a01dc31907a2 0xf443e68afb13a6 0x149c58085788c7b 0x2842f54b018916) (w 0x112c55b858509f6 0xc641e887cd1036 0xc3c103444b80fa 0x15442d0816d10ea)) (q (w 0x87431e416d8916 0x17ae1eb84c0840f 0x18f654980b716da 0x1fa64c087e914cd) (w 0x275c1188a5107ea 0x15442d089f30972 0x124c342481b8d72 0x27bc11889810276))))) (q (q (q (q (w 0x143c35c85a113e6 0x11b438a46859036 0x11b4361481b8e1e 0x11b435846c18d82) (w 0x1df63be86fc9727 0x1abc2768b9300f9 0x2ccc59546858d0a 0x92c1d5883b06a6)) (q (w 0x1dc419c8247055e 0x14fc18c83330142 0x2cae10386be8757 0x8743a085eb03c5) (w 0x11245cf8685177f 0x11b401d86fc978f 0x1a1403e8bc70d82 0x1bea01dc4ed173e))) (q (q (w 0x1b0401d87070896 0x2e7c342807d178e 0x11b41d5403b89da 0x2f1c36086850aba) (w 0xec1ff84ed00fa 0x2a5c1e4882a8757 0x1ccc24f80e5046e 0xe5c05a80b1134e)) (q (w 0x1dc419c8b6d055e 0x1b0418c83ab0492 0x2e7c342807d178e 0xee01d85b909da) (w 0x9040bc880709e9 0x2c40f7849e8493 0x2845b68b8b016a 0x122c29384290632)))) (q (q (q (w 0x10aa01dc6a50076 0x2c610e81a3172e 0xd4c1cb825f1295 0xec29583190672) (w 0x275c1e4853913e6 0xd4e35c85510b42 0x32c1e788431575 0x3ac54980b71016)) (q (w 0xeae18c8099013e 0xd4c2248b9f0e0a 0xd4c4a6803a86a7 0x10ae1cb8b5286a7) (w 0xeac154846d1359 0x202c065840d0066 0x1f404c80eb016e 0xc6419c8337003e))) (q (q (w 0x206c3be842b0897 0x13b45cf807d06a6 0x17ac54943538076 0x11245df442b843a) (w 0x1aba2f5cb9f06a6 0x1134358468588da 0xf4410e8afb0f9a 0xc641a985eb0efa)) (q (w 0xd4e2768b9f00fa 0x2c043e389ef0d71 0x144c5c182470a1e 0xec18c81071406) (w 0x4ea1a9cc0906a6 0x17ae29587c71172 0x4e425e85cd15b5 0xce41cb820d0bd6)))))) (q (q (q (q (q (w 0xd4c2dc803b0632 0x275c2b986708b9b 0x15ce2dc86b90aa2 0x15cc224842b173d) (w 0x15ce01d83530b9a 0x15cc2e6c6850d61 0xa922b9c4ed00fa 0xeec289887515aa)) (q (w 0x41c5e08a030766 0xec1a985b90ae6 0xd4e23886ae8077 0x1a3438445738d66) (w 0x144c28485748d0b 0x1f401d85728d1b 0x2e5c06a470989da 0x1b0a06ac3191772))) (q (q (w 0x1bfa399c6c508de 0x1dfa403c6fd08de 0x149c4a348b981ee 0x252e35289478e12) (w 0x4be09781f115bd 0xa641cc824f1271 0x272c097894d8caa 0x2e5c5cc86370ca6)) (q (w 0x26c05182070346 0x1c2421483190aba 0x81e4a58449173e 0x3c0d788330549) (w 0x9643e789d510f2 0x1b242a8853914ce 0x2e7c29383191656 0x20ce3848425020a)))) (q (q (q (w 0x81e41982070d59 0x111432a841f1395 0x91c4d680f70532 0x1cec19b80b10372) (w 0xc64391898d14de 0x175c21481a3025e 0x2c606a809b0146 0x253410e83d10eb9)) (q (w 0x180405886531396 0x2e6409785cf0c6e 0x10a406a809b0146 0x201c18c81a3172e) (w 0x1f42ae82070e66 0x149c01d84ed173e 0x20944a3409b8e12 0x4e41f788948163))) (q (q (w 0x1b242d1853914ce 0x41405881e30856 0x26c3848449084a 0x18d4576409b973e) (w 0x7dc15788ad049e 0x1eb419c8b690042 0x68c5cb87710efe 0x26c39980a10632)) (q (w 0x1c24214803b00fa 0x241204dc4ed173e 0x2c6384809b167a 0x78c22483ab0d59) (w 0x2d4453740d5973e 0x1c8c2258099013e 0x4be18c86ff0e22 0x4bc23783ab0df9))))) (q (q (q (q (w 0x2e7c0f180d500fa 0x1ae206ac03b09da 0x8742b585690c9a 0xb240d084c1038a) (w 0x2dc04f880b17b6 0x112418c8a930132 0x41c29384250882 0x1c2404d8095173e)) (q (w 0x1aca04dc0d50162 0x11bc358403b8076 0x26c03e803b0163 0x16d43b0403b89da) (w 0x105c511873e8137 0x3561dc80e5083a 0x4be1e483d114ed 0x13ca09cc2290ea5))) (q (q (w 0xa41a141a1897a 0x1d1a103c25b0fda 0x96e29485510cea 0x102a1d5c18f0489) (w 0x1684382442b9516 0x305c11f44c18b72 0xdcc1e345698476 0x51409e84e0878f)) (q (w 0x19361de82a48c6b 0x1ae204dc5350135 0x19561cb86ad0fbe 0x1aa233ac1090fd9) (w 0x14544d047098772 0x2272391c4911182 0x154429c85a307de 0x1f7e0d281ba8ebb)))) (q (q (q (w 0x2ae42528ae915f9 0x1fde05b87f7016e 0x1fda403c3110529 0x225635d8833843a) (w 0x2b1244ec53f03b1 0x7745a049478642 0x1eb40af88430286 0x1dfc50581cf1536)) (q (w 0xf1a4a5c0b70346 0x274c3b643c78b7a 0x4bc4a6c801149a 0x31c07283c70d7e) (w 0x1af411a80b70892 0xca4055412f8076 0xdcc1dc89bb0686 0x4bc44e49a784aa))) (q (q (w 0x2ffa097c4491296 0xed41de82a5045e 0x1b242d285390272 0x252c35e8787025e) (w 0x4be224803b113a 0x1ef61888a4b0f79 0x26e36b809b0d95 0x227605b89c70d59)) (q (w 0x29341aa8223128d 0x9024a3c0b70e82 0x26b60fb81bf027a 0x105414a82510e7d) (w 0x1b9c35083730622 0xec44e8bbd0e12 0x394064804f025e 0x1a8605b80c701ce))))))) (q (q (q (q (q (q (w 0x1cfe1e880b71299 0x1d4436789f50eaa 0x157435086d70136 0x26e01d812f0f0a) (w 0x26c350c1d70d69 0x14d43f8409b825e 0x1d460fb87ac825f 0x73c3aac03d06b1)) (q (w 0x167c09747f18176 0xd2e1b9834a825f 0xd2c44ec3731431 0xec354434b8772) (w 0x272e18b8354929b 0x225405b8a290d4d 0x105c1b986a8912b 0xf2435685bd0e12))) (q (q (w 0x32c400835901ca 0xec5628031007a 0x88c0d180b7039e 0x1c2604b809d1416) (w 0x274e04d88950892 0x2dc5268755128d 0xf1e07a83c68eab 0x1afa4a3c03b0d7a)) (q (w 0x22544e989470e7e 0x251e1dc875c912b 0x1ae435685a30695 0x274e4218ac48697) (w 0x26c44a80950695 0xa921a5c03b0d52 0x275c1f5849107c2 0x1ab42a885391492)))) (q (q (q (w 0x22541a584c10d72 0x274a1a5c03b0d52 0xfae06581cf0436 0x2dc0d184c19416) (w 0x27be44a86b893a7 0x4e4353882913a5 0x14a404b809d0892 0xff458e859c93a7)) (q (w 0xed41de82a5098a 0x274e29c855113a6 0x2f7250cc8431595 0x274c4f74a238346) (w 0xb9204dc34b0136 0x19e033826f05fe 0x76204dc09b1299 0x1e1c44a86c90272))) (q (q (w 0x1a42172c09b0076 0x29dc10a868700ce 0xa9426283fd0b3a 0x1b1417283b5077a) (w 0x1afc29c85510892 0x1e1c44a86c9128e 0x19e04d803b0d7a 0x29741fa83fd0c99)) (q (w 0x16844f989d712f6 0x1af403385390aa2 0x2254364803b0f0e 0x4bc36440678136) (w 0x26c35e878700ce 0xd52033c03b112a 0xb961ea812f863e 0xa921a5c321153d))))) (q (q (q (q (w 0x24aa15bc2b705b2 0x149c4d743bd8c2a 0x95452089de898b 0xd02326c5290916) (w 0x1a1e29483b5064e 0x11d447b81b7018d 0x7bc43a88e10d5e 0x13c4c146918aa2)) (q (w 0x14a434880cb0372 0x2dc0cd81cf021e 0x1943ab46918346 0x3a4122868f040a) (w 0x73c087869101ca 0x2dc11781a30336 0x36410740658d62 0xed41ca825b0aea))) (q (q (w 0x278c2cb82a50a22 0x15444bc8b470a52 0x52417e84f084b7 0xa9424984bf0eea) (w 0x297411883b50276 0x1945a389cd04b6 0x25e42a881b30a52 0x275c4bc8b4680cb)) (q (w 0x2732032c0650aa2 0x8bc4f1820517d6 0x52442087528293 0x8bc4f189790a52) (w 0x8c628988748293 0x1d1c34082bf0685 0x20d2278c5510a52 0x2a24446869181ca)))) (q (q (q (w 0x155235ec3b906e6 0x180c33f4555840a 0x47413d84688cff 0x1a44278411d8992) (w 0x1a0405b837310da 0x9ee29485510772 0x2bf442a821506f5 0xbec209437b816e)) (q (w 0x214055446986e6 0xdcc18284128993 0x83610685ea89e3 0xdee05b87f906f5) (w 0x249a2f5c2210c25 0x278c15283b507ea 0x9aa348c979180a 0x114c0b182cb14d2))) (q (q (w 0x162c41581cb0f9a 0x1ea410e80bb045a 0x14e435846bf87a2 0x82610486a48d8b) (w 0x1db208ec11d0549 0x2bb23a9c4a7016e 0x1d5e120823b0302 0x8aa1d6cac70759)) (q (w 0x12d2115c4a904c2 0x13e4116858502ce 0x1dd61e886b8896b 0x285a3d4c5bb0291) (w 0x19436d47cd8b76 0x134c1e8855d120e 0xe5c0f7824880cb 0x154452285a110ea)))))) (q (q (q (q (q (w 0x169449e42498916 0x21d617f8a3a8ff3 0x524505821504b5 0x15f42ae89070d66) (w 0xc7c58c41498366 0x2b0417483ad04b7 0xec2ae840b0812 0x12943fc81d8912b)) (q (w 0x10341d682b309b6 0x238629f803b0aba 0x32c04e80971431 0x238417a80b7018e) (w 0x22541e483cf0796 0x2e1217ac1490366 0x16943a386b108ea 0x136c15983ac8e8f))) (q (q (w 0x1b4c2298261112b 0x157420383970e8e 0x7743d648e18076 0x1f04316809d044a) (w 0xba417788a115d6 0xd641aa831f11c2 0x19c2be87f10696 0x73c0af81490366)) (q (w 0x18b650581a3016e 0x1ec3a382ff1081 0x5d41bd819900ba 0x16943fc86b10d1e) (w 0x25c2ec407b89a6 0x1ec3534175813a 0x73c31683c90806 0xbd407280e9016e)))) (q (q (q (w 0x6cc0d180670292 0xbd60e986a480f7 0x66434742ff8d4e 0x1a9c11785a5048a) (w 0x66607280e90412 0x2a1a03dc07b05fd 0x102c2048355063e 0x21541a78b648413)) (q (w 0x153c5658a71096e 0x196410483cf0796 0x173c2e585d70cfa 0x86c10b8843158a) (w 0x32c0e7809d012e 0x157405b89c71416 0x15442be85290076 0x1ec075807b0346))) (q (q (w 0x4c1a580068413 0x1a944208b5286f7 0x85435985a113c6 0x210c0098007115e) (w 0x82405b89c70196 0x167225bc03b00f6 0x153e25284530d8a 0x153c54288950819)) (q (w 0x2a9c4578357042a 0x12dc53880070642 0xdec1e483cf0796 0x271c06588430026) (w 0x14a401d855d016e 0x3ac104807b0aa2 0x2744a5407b80f6 0xf416584531576))))) (q (q (q (q (w 0x8243b686b88413 0x82605b83590696 0x114c25a867f022d 0xd5435c876d0596) (w 0xdee05b8359007a 0x2ea225bc63b0c0d 0xdec35c89b310b2 0xd540af803d09f2)) (q (w 0x1ec3a08a4d06b2 0x1ee03d8775016e 0x1a1bdc255051d 0xd6400980330642) (w 0x153e06580c706aa 0x1aca316c10713d5 0x1ec3d486c58162 0x824526474780ce))) (q (q (w 0x129455b4209816e 0x2b0417383ad09e6 0xf44215840b0812 0x15740cd85bb0d72) (w 0xf44104442b8076 0x10ac38d87330eeb 0x1d1c033807b08de 0x252c38487148857)) (q (w 0x19c3a3842b0d86 0x1940a482088857 0x1aec369846f0daa 0x19603d80670856) (w 0x11bc22486bf1035 0x19412486ae8293 0x10fa104c07b08da 0x195412a80950692)))) (q (q (q (w 0xffc29480b7138e 0x1ec03281490916 0x25c1f542098412 0x68c4a58743013a) (w 0x1aca124c6c3016e 0x19c124846f0412 0x1a42032c07b00ca 0x9545c142098b42)) (q (w 0x74c3684249820e 0x1ec236824907d7 0x1ec12481488857 0x52603282090856) (w 0x202a124c1d30da5 0x1c1908005174a 0x153c0098843079e 0x153e05b80c70196))) (q (q (w 0x1940a481b30076 0x19560e986d48293 0x1952348c24908de 0x1a221f5c3eb08e2) (w 0xfac03d46558e7e 0x18b6316869087d7 0x524032807b07d6 0x1a14224854e87d7)) (q (w 0xc7c3048b3a8a9f 0xd5410d803d022e 0x2dc3a08a4d06b2 0x1ec01d854e8d13) (w 0x11341ac454f8366 0x1afe05b8691949a 0x2545f0856b0389 0xf444e3871b0ad7)))))))) (q (q (q (q (q (q (q (w 0x14a423786bf0792 0x146412a8bd90886 0x1ec0838363016e 0x271c2b587148d7f) (w 0x1c4434483c907a2 0x2f6428c80b70d7e 0x14a412a83630886 0x41c4f5854f020e)) (q (w 0x1940a483eb0a9e 0x1b4c23686d080cb 0x1ea43ba881a8293 0xfae03d86c10292) (w 0x153e3e683130d1d 0x1a4c0ce831300c5 0x122c07482550a9e 0x18e072834d07d6))) (q (q (w 0x194031842b0491 0x82439f86b880c7 0x192031c06300ce 0x1ea031c06301d6) (w 0x662104c0630d8a 0x1ec03386550366 0x666104806300ca 0x8240cc862d00cd)) (q (w 0x194075806300f6 0x8340c681a080c7 0x1b5423786d280cb 0x1b5423886d080f7) (w 0x27ac08380668333 0xf244e586bc8343 0x16e405b83b9153a 0xee429487228413)))) (q (q (q (w 0x11c145420d86e6 0xbcc26d4249852a 0x10ae03186ac87d7 0xdcc60c88370549) (w 0x224c1dc820d061e 0x71a106c42b00c6 0x1e2a0e3cab90b02 0x14a407a886d05ae)) (q (w 0x10ac2de83730772 0x9ec36742d7841a 0x13c43c5427b80c6 0x1b6c3a983c908d2) (w 0xee436a852904f6 0x71a13dc0630d9e 0x231c4308351069e 0x9ec5c484a70ea6))) (q (q (w 0xb5c36a86d10842 0x71e031820d0d0a 0x2bf2106c13d110d 0x9ee05b821d16ea) (w 0xb5e17e83070549 0x140a104c2090855 0xd2c0d58aa1070e 0x93431885cb0642)) (q (w 0x26f448082a70042 0x29242d184750d02 0x108403185290076 0x1ae411588670772) (w 0x154435c40638d66 0x824342842b00c6 0x18e0e3827b0d5e 0x26ea0d5c0951139))))) (q (q (q (q (w 0xd3e08381c794da 0x282c3d682370e69 0x269c08481c6870f 0x10ac0d983b90213) (w 0xd3e1a786ba8a9f 0x2bf442a858306b1 0x74c084456b816e 0x10ac1dc854f069e)) (q (w 0x6ac1c3410980c6 0x4a414a41ab8772 0x18c0d5842a869f 0x168c06a41ab8212) (w 0x25408387350d92 0xee41b9889d038e 0x18c0d5827b0856 0x35635880638212))) (q (q (w 0x144453d406780ce 0x53c0e241098a2e 0x4743e3414f8af2 0x1d7435c411d8cd2) (w 0x94408e814e8357 0x145428d8517064e 0x14a444689a30a22 0x6aa08ec3730772)) (q (w 0x394073868f0f7a 0x53e04a80b70e6a 0x1962dc830f00c9 0x154c23a81c10af1) (w 0x129417382b709b6 0x16414884630526 0x2a400782770236 0x74c08e86d5014e)))) (q (q (q (w 0x354294837300ca 0x196033842b0772 0x19a2033c1c30259 0x53c1b9888d0212) (w 0x354294806506e6 0x15ca032c42b0772 0x3540d080650412 0x6242ea861680cb)) (q (w 0x153411085888153 0xf9c1b6835a81ab 0x4761b78bce8213 0x53e192836706b5) (w 0x8420d0c50b06b5 0xec420a41ab88ea 0x44c43041c187c6 0x71e2d188b48387))) (q (q (w 0x284c60a8aff001d 0x26ec60a4209861e 0x9ee1d98553061e 0x15d455f8209041d) (w 0x36451f85050a1e 0xa843cb80db01ae 0xc3c20b80f50aa6 0x9ea104c3b30826)) (q (w 0xa863738785064e 0xa8401d82090de9 0x1a5a104c3b30826 0x1e0c36686f31392) (w 0xc3c60a8a810a6e 0xa862a983b30a3e 0x1b94375821d0479 0x144413d86cb0d2a)))))) (q (q (q (q (q (w 0xc3c5048c151502 0x7bc15084ed17f2 0xa8c104851f0aea 0x3d420980e50aa6) (w 0x8261d9841701e6 0x8f601d80650d51 0x3a13dcb590de5 0x28fc5ec810d821a)) (q (w 0xa86509835d0502 0xa84366827b0d2d 0x82411e830f182a 0x7bc20980f301ca) (w 0x36410780db01ae 0x15c40a8841701ea 0x3662a983b30aea 0x1b3434b830f04f5))) (q (q (w 0x15d40f780d90f2e 0x3d4104823d0aa6 0x104c20b80f301ca 0xd7c35540d98766) (w 0x1414285839501b6 0x154c104823d01b2 0x1b3206cc3b3082e 0x127a104c6cb00ca)) (q (w 0x15da107c501034e 0xd6a105c4930416 0x2ac446427b84da 0xa8619283671212) (w 0x9ee1f2836d04f5 0x2a421c3c027001d 0xf7c06c442b8a76 0x68628281a08927)))) (q (q (q (w 0x3a084c53b0211 0x12b42c5449f9426 0x4c06344ed87a6 0x99442340138196) (w 0x3ec21c454f822a 0x23bc478860e81f7 0x14ec1f38b4e8ae3 0x33401788f88ae7)) (q (w 0x171a316c999018e 0x15de2bb85790aa2 0xa722bcc5351121 0x5c44d46318736) (w 0x33419e8339005e 0xcc22c402f818e 0x116648680cb0062 0x1f0a32ac8ed047d))) (q (q (w 0x4c06581a90062 0x22bc32a81cd03a2 0x1a2603e86cc8cd3 0x1daa349c2ef114d) (w 0x6ac22146bd8792 0x6fc0dd80f709f6 0x19436f41ab83f2 0xfc415246bf8076)) (q (w 0x122c26246c187ee 0x1b0e1598adc898b 0x10aa384c75907b1 0x87455c442b87ce) (w 0xc7618e83388e23 0x612391c3b710d5 0x247a3a0c60b0c32 0xc408b47478442))))) (q (q (q (q (w 0x115e4c984568ea7 0x21ba3acc39b12c5 0xec420b475d81ea 0x60c07382408eeb) (w 0x197632e83a68f07 0x84a3c2c0a11295 0x27c2eb478b8622 0x5c426747978132)) (q (w 0x267a3d4c46508be 0x18e422b47bd86d6 0x1f0e298834088af 0x21440fe80f91759) (w 0x1fe61bb83408f9b 0x12a40dc3e50095 0x1fa4528483787be 0x12e428985570ab2))) (q (q (w 0x173a2acc5ad13ae 0x282c00347e9812e 0x9bc4b64847915a 0x219e1d0872090ab) (w 0xe52435c3a30819 0xc943de40d781ae 0x21b605e8a3c8f7b 0xd72437c0950efd)) (q (w 0x25ba446c2dd05c2 0xedc5f248918a62 0x51c0a08240912b 0xac615888e4913b) (w 0x28b2448c3291121 0x1440c448a78346 0x182c2eb8619016a 0x90411d81590c26)))) (q (q (q (w 0x23861ef8a3e916b 0xc0618085bf0825 0xa52472c5211439 0x29c1a248ed89ce) (w 0x1d7a480c5310652 0x16b447f490786e2 0xe8440f840c9213 0x125624a8be6921b)) (q (w 0x1ea414f82d910a9 0x21cc1ac485588be 0x106a439c0b715e6 0x183a493c88d01ba) (w 0x16d42a0445788ae 0xc361868c0c9257 0x2aa49ec0bd001d 0xe7c44d49478012))) (q (q (w 0x27d42848a7e92c7 0x9b4139897292df 0xf9c08e81a10a0e 0x260e29b836d0b52) (w 0x11ec443813d1379 0x88411188d4910f 0x267e1e887249327 0x21da4d1c4a50ed5)) (q (w 0x8140ca4877860e 0x944152418f831e 0xd7c1c8851c832b 0x2e3a044c0850112) (w 0xa241a14391891a 0xae41d88b948513 0x1cb639c872c891b 0x1cb239cc21d1325))))))) (q (q (q (q (q (q (w 0x33216ac2d905aa 0x6602980710032 0x14dc1b5832506b5 0x1cb62538b4480e3) (w 0x63a479c8f3131d 0x7c3e5418f8b76 0x14ec4f38bfe931f 0x9cc21287a89327)) (q (w 0x14ec5fe49a78a7a 0x263c19c49af8b4a 0x16944c9498f866e 0x272612c800e9327) (w 0x11524e5c0910a39 0xc5c27e835b04be 0x10940b88464939b 0x132c267853d04e6))) (q (q (w 0x132e18889fc82e3 0x23a20e3c3e7038d 0x133e25f83f70a76 0x1fe1c2807f14e5) (w 0x27da13ec27d13c1 0x9c41bd438581d6 0x2c1c585437b80b2 0x2554042800e91d3)) (q (w 0x2fc13e495593fe 0x274e1db82a484fb 0x225221ec1430879 0x344a348958b82) (w 0xd040158394928f 0x278628383948057 0xe144f1c13f047d 0x279e075821d0cd2)))) (q (q (q (w 0x19a24f7c55712e5 0x148c3fc4669827e 0x25e62d089788ff3 0x165c52e81730f7d) (w 0x255426c41738aa2 0x1efe192836b138a 0x168629485a102e5 0x23924e9c3b113a5)) (q (w 0x4940948465050a 0x1fa2142c535084a 0x543bf47e9813a 0x6f2424c849013a) (w 0xea2472c33b0a02 0xe321d4c3af0532 0xcbc2ad43af865e 0x11040a881c48ab7))) (q (q (w 0x3a0a8c52f0216 0xd1a086c10d0fda 0x2dc23f6c327128e 0x1ee2135c26b096e) (w 0x1ec42b18bb30566 0x15142b2837f0a8a 0x12de3b98725059a 0x744009803d108d)) (q (w 0x1ec605b8afd0e6a 0x2dc57e844d03a1 0x7345b881ce8f73 0x5744648b0e908f) (w 0x8e40a0856293e7 0x59c3b5423983f6 0x147c55849fd8e4a 0x18e224806293ff))))) (q (q (q (q (w 0x1f3a4b7c5a712dd 0xedc27847cf8a4e 0x1dbe1b9876e89e3 0x20da22fc53508bd) (w 0x3cc3c548378656 0x28261bb8a368f17 0x28d216ac3f705a9 0x16ec2aa43f78b76)) (q (w 0x9ae01e826a8aab 0x215232ac21b0ca9 0x11b422c48558a6a 0x21e643c89c888b3) (w 0x20ea50bc46f0e25 0xce415780c916d6 0x1f2a50cc7710632 0x286439380030592))) (q (q (w 0x2cf40d547cb9076 0x285c38c4a1d8142 0x54660881508e33 0x1e1250bc03b0d6d) (w 0x287403d4a358892 0x24bc50b807d146a 0x83c05a87ca943b 0x6ec3b882af0866)) (q (w 0x2843f1898b037e 0x1f450e819903f2 0x2baa05ac92f142e 0xabc1ce80c90066) (w 0x285c18c87710672 0x1c9c16486850892 0x83e03e80b71076 0x2cfc550857d0b85)))) (q (q (q (w 0xcdc1cb8a1d873a 0x174188828f048e 0xffc23889890d3e 0x287234fc3c90a7e) (w 0x91c19b8397074a 0x1a6c02e8311051e 0x32c07280e70d3e 0x27c04c8abb0066)) (q (w 0x97c1e482c9041e 0x112405b883b0e4e 0x1f41ff81990d0a 0x285c29f803b0632) (w 0x20cc1ed420f925e 0xe941ce863f0cca 0xb2418c83ff066e 0x1592147c83b0e4e))) (q (q (w 0x13ec0e880cb046e 0x2aec5ed803d0066 0x78c04f8099066a 0x112439382c9051e) (w 0x54425040339076 0x94c04a809f0132 0x41c48281e30882 0x109401986bb0a5e)) (q (w 0x83c05a8a170892 0x742019c03b125e 0x18fc01e86651786 0xb241d2839d154a) (w 0x25404f809912e2 0x1c9c41d84290632 0x1f2a0a8c1070a5e 0x1dc419c89c1055e)))))) (q (q (q (q (q (w 0xcc03d873302a2 0xc6403e83ff0e4e 0x10a405a892f142e 0x1c82019c0b7041e) (w 0xcdc5c086d91066 0x20ec12f826316fe 0x2ccc0e983190076 0x195c33b809f175e)) (q (w 0x112421484d308e6 0x2414123807d0066 0x1ee48282470ee2 0x1b2205ac3d70c21) (w 0xf5405a41518f0a 0x1b1c2a28a931692 0xf243ff40b58076 0x5445bf855904be))) (q (q (w 0x546019807b0892 0x1ec0a887850169 0xcc26984730ce6 0x1ee224807d0852) (w 0xffc2e08b9b0831 0xf544c78397016b 0xe420a8c3190792 0x20cc35341d384a6)) (q (w 0x2c344c38938841f 0xc6414c839d1316 0x13ec5328bae846f 0xe94554866b0672) (w 0x20ec1648aa107b6 0x1c8418c83ff1526 0x2eba131c0b70076 0x1b4c14e81e304ca)))) (q (q (q (w 0x8743dc863c851f 0x2de40e7433780fa 0x1f4369844d051e 0x2dc41d82c90632) (w 0x27c50c428f9526 0x11341328aa716ee 0x2dc41d8a9300fa 0x10a41ff86b104cb)) (q (w 0xa3a1c8c37d00f6 0xdf403d8391125e 0x98a1bec03b0d6e 0xcc26985ad046e) (w 0xa92131ca170852 0x21dc1be86b91466 0x15c2131c2630066 0x39c32b86551702))) (q (q (w 0x994164869d08e6 0x1f405b8a931016 0xffc14782370632 0x10a450b823700f6) (w 0x66c0ce803309a6 0x2aca0cec03304c6 0x268c43d426383f6 0xc3c2e0819b02a2)) (q (w 0x54419b828e82a3 0x134c214823700f6 0x2d5c2a28b490066 0x1ee0ce8319142e) (w 0x54603d85cd00f9 0x2c3411b84311271 0x1fea0cec07d073a 0x8543fb42378f3e))))) (q (q (q (q (w 0x1af435b414b8296 0x52c25182c1016a 0xc3c27a807b0076 0x21ec2528b9b02a2) (w 0xffc01985c10336 0x2d41078150816b 0x1ff40b58460816b 0x30040a5c5390a26)) (q (w 0x12e42d689090fd6 0x1ec019830f0e1e 0x275a03dc151016a 0x16b4484814b07de) (w 0x544019830f0972 0xffc3318a928297 0xcc269819d0632 0xec05a87211312))) (q (q (w 0x2d60a5807b80f6 0x1ec25c85ad0fd5 0xcc1878151016a 0x2c540a287c88067) (w 0xe9c3ec407b83fa 0x2d6306865908fe 0x1b820a5ca5b0eb9 0x2cc5d741518076)) (q (w 0x10e20b5c0cd0196 0x7740e6420f827a 0x10943b341df83be 0x11345ed42658a7a) (w 0xec03286e2851f 0xdf64e08708866f 0x1daa1c8c2c916a9 0x1ada163c2c7058a)))) (q (q (q (w 0x116a031c6a900c6 0x1dd21eac15f02ce 0x4d426843db87c6 0x1fec44182e10946) (w 0x27d45888a090256 0x148c3b7830f06ea 0x1d2a1f1c7610a22 0xaf44b6441981ba)) (q (w 0x16a426544618516 0xec44dd44a186f2 0x3a435144cb864e 0x1736229876c8ab3) (w 0x15ae05b856b07a2 0x9aa31ec1e514c1 0x2a9c456883b089a 0x165a05cc07d0172))) (q (q (w 0x23fa1fac55707ea 0x2124503444d8b5e 0x150c13782a48cab 0x10341cb85750aa6) (w 0x2a0c45085c70f0e 0x1a0c153815d09a6 0x45c30086090c22 0x2a64596891d021e)) (q (w 0xffc35b820303c2 0x7bc2be82350a7e 0x2cc32a813f0f2a 0x22bc3e888c913ce) (w 0x11240758385043a 0x11fc1d1856084df 0x7cc48e89f30f12 0x112413785450ee6)))))))))) (q (q (q (q (q (q (w 0x4fc10e87951192 0x1ac41c280eb0fa2 0xa74450886a84df 0xa9e59883cf0796) (w 0x2a722a1c3d113f9 0x183444b45c78b5a 0x184607588d28c1b 0x195623b87591141)) (q (w 0x2f3a32cc4950549 0x198e1f785a90f4e 0xb04521812b1105 0x148450042bd857a) (w 0x19963cb86128583 0xa2c09482bb0885 0x1712094c2530f22 0x265c15242bb8d82))) (q (q (w 0x19ce1d08c0e8cd7 0x2c32049c0931395 0x19de33d829d090a 0x172233dc89d1629) (w 0xab42b0469b8aa2 0x15a203c3a3080e 0x175202bc19f0626 0x7c127469d8436)) (q (w 0x15ac526469f9382 0xdb43ae456b8d22 0xa8e15189ee8d23 0x136c26f81410e81) (w 0x32403580c68d47 0xabe157881080d7 0xa9235dc0af1321 0x183235ec8371036)))) (q (q (q (w 0x12f40bb460d803e 0x6a411081e682ef 0x185431e44bd8a9a 0x1e620f2c1e50b02) (w 0x1940a8463d8b72 0x8b44d98a5482a3 0x1b1e4348858845b 0xa8a364c9c3001d)) (q (w 0x2e7427a46e187e2 0x67e0cf8313048a 0x1e844ce80471485 0x25343554245861e) (w 0x44c3ea81688e1f 0x1cce11181610966 0x5a23a0c849113d 0x12cc08987599192))) (q (q (w 0x1eb23b3c22302c2 0x274112877183ea 0x101c32087c10c56 0xd6427c831f04c2) (w 0x44c50583550696 0x9860d180b7039e 0x7340ef815f17dd 0x10d44c2431f839e)) (q (w 0x1dfc40e833d0042 0x73c0af8be8886b 0x1e02315c1a30e86 0x2f42cd4775876e) (w 0x9c6138828a8f03 0x2bd2316c9490c59 0x8c14a41a7834e 0x1e1e13980268f0b))))) (q (q (q (q (w 0xdb418785c10eb9 0x1e6641286a88ebb 0x1e7e35580330d51 0x1dd23d0c3df139d) (w 0x5140df477586e6 0x1e9e0fe8b15037f 0xab417c864b0909 0x12161d086a885f3)) (q (w 0x3a325c95f06c9 0x28437147b98046 0x1fae56083ac8f97 0x1bb219bc3370de1) (w 0x54437746bf8d7e 0x1ffe04e8b2482a3 0x1a922adc55b0549 0x7ec30a481183aa))) (q (q (w 0xdc413988549037 0x12ec13c8462904b 0xec41686b68977 0x215601d866c906f) (w 0x3a40fc81f0f11 0x4ba42cc0590016 0xfe4038412f8796 0xdac1a0407184f2)) (q (w 0x13021e5c523064a 0x25c0d180eb016e 0x271c22486a7013a 0x22a2260c6a7016e) (w 0x13044084869842e 0xadc149486b83ae 0x175a15bc29108c6 0x2d7457680bb003a)))) (q (q (q (w 0x73c55381b90376 0x2f5a05dc1a30fae 0x43c4ae446383ee 0x175e51487db015a) (w 0x2d6243bc0451109 0xdfc1d6488583f2 0x167c0b943ad8816 0x225e184829482e7)) (q (w 0x1e1a013ca5b004d 0xfcc2e2800f05ae 0xb5e1fd80bf017a 0x11613b80450521) (w 0x1260218049056d 0x1b3215bc54b0e11 0x17423c3c6cf06de 0xdc438748a9915e))) (q (q (w 0x2d043d948d386ee 0x1efc46088c491ff 0x1aac19280711082 0x204446981b30136) (w 0x2b45ee40718d52 0x68c13c888d10b6 0x26c40b888d31022 0x9e646989ff0ec6)) (q (w 0x43c5a0815510c9 0x7c405987d70892 0x8743a8857b0e62 0x1ae413c86cd01d6) (w 0x10944ba87630b6e 0x6cc04d81a30a6a 0x204405088d313fe 0xccc387415580e2)))))) (q (q (q (w 0x16c3c8427980e2 0xd6c05e800f118a 0x9cc28b836104fa 0x234c4ff8535104a) (w 0x9e40aa80710666 0x2ef435688d30ec6 0xb64335897e80e3 0xa1408c829309ca)) (q (w 0x9cc1c982650252 0xf041ca412992ea 0xa9412a832f0126 0x4a403885350f8a) (w 0x266c2c8858d13aa 0x25d42908879084a 0x174a049c8110366 0xa14049825314fa))) (q (q (w 0x5560eb85c48127 0x24e4ba80710126 0xa144ba88ed0ba5 0xa04272857884f3) (w 0x6be0d7855a84fb 0x9f443b800f0f6e 0x215c12c8ba104f2 0x10944ba809303a6)) (q (w 0x1aaa049c5350a42 0x25bc35c86ad0e7e 0x1aac414873484b3 0x966139825884f3) (w 0x119409284e50525 0x14d44fa825908be 0x4b3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,161635055099923),(3,3099287203109908037636),(5,1040455223477985427),(9,2147663877),(12,360305563516649477),(19,1013429777422925957),(21,41543324325933788479261859339272626310),(23,3394583758416938008596),(25,123703179010133),(29,16979255381),(34,9076838540038333038727),(36,8523377665533124206727),(37,9076798002144061571207),(40,17593662578695),(43,1085473623806976135),(49,558512881160347732),(50,139102516093015),(51,815248300718596232),(53,26939511439377),(56,16980582631),(61,69827377405997),(62,66527433515093),(63,28715161434176124608938005),(64,155037179535383),(68,4990076945549871644891738849583251),(72,12081062043),(73,1121523316178026712),(77,1139537711398051893),(82,1004420927289540672),(84,4132331908230449299472),(88,126451958292585),(90,21104030014089462360109902238228889646),(92,544983389372530707),(93,3726634151795065528358),(106,8523595835),(107,9224371956933029675155),(108,9445872500154973249752),(125,3984965149814423920645),(130,139103590695085),(132,1148541614467727558),(134,8449626716384896630918),(142,1148554810553540823),(148,1121523316177961175),(151,53332421566486),(153,220455974060076),(155,138551351550132),(156,9408979022453518598337),(164,8486529200182671515712),(165,9445746395516713492673),(166,468430992873914404),(167,9076811516241478590662),(168,1139536064412590180),(170,9482770506747238809824),(174,13503521126143398363185),(176,3355828239),(181,224855832395784),(182,9408979020804116873397),(184,9372026984762030350542),(185,77078356174465470442488028),(186,224853684822022),(187,72846303883324159557943441),(191,292766964148076561),(199,1139543212245393585),(200,8892267488468502978696),(202,119861063303365),(203,9445872508950126370961),(204,8855464081656862548032),(206,4612231015561058508885),(207,633902378027477207316400701585),(208,1103503968993730758),(211,549493036447866899),(213,8449491560009778503700),(215,74357940935334443680751763),(218,31435797993673398306627605),(223,490925348289355796),(224,8302021240249244057760),(225,495453140528439343),(227,77078356133924276428005582),(233,1099010815733571789),(239,4094124054),(241,5839167508),(242,4575346525265165926444),(244,864796144500637868),(246,140202229817479),(257,4575067281746565644332),(258,139101174472878),(259,8449626720235536687237),(260,9335016377178527531072),(261,9445872508950931841197),(262,38387859393796452441759781),(263,3984965149814423953453),(264,563017030878896181),(265,1013430876867526816),(268,1819524072808636460),(275,12953575596),(276,1148557008704118973),(277,4169432591651232735311),(278,38387564160312983222321196),(280,9445872508951536099516),(283,77380550699847784177729733),(284,563017027993190445),(286,16979533911),(290,5192893615155299848918823073276064),(292,118761216049287),(300,75264635367613155344384216),(301,6308978775),(304,311998672632244966467196944437),(305,68723839180817),(306,127008962699430),(309,459410047710519335),(311,572023679975432257),(312,972891882614456455),(316,117660629868564),(317,1108009217821393103),(324,8117540287063730061449),(327,2129868435642554380353053873291268),(334,224306412503116),(336,9335065929424987127954),(337,77380661402831324217852123),(339,15053106176229332672544),(343,68727664648261),(344,4021768548371941965830),(347,38387933104204405648506956),(349,636377351374767267243248681152),(350,9445818456959377670349),(352,1121528813736173783),(355,69827377635407),(362,9445881502405955821775),(363,5213203259742010359124328046919831),(370,69825095983126),(378,1581108),(379,9664208929),(380,33853944789822183766851600),(383,524340),(384,75264524615086170844102863),(390,9445872508949925068945),(398,50583239294995),(399,4575080794194580906006),(401,14351972260597132320786),(408,127008694296791),(411,1139537163924217958),(417,990910679573102740),(420,1022438075987951764),(421,6308945939),(423,118761216049317),(425,125352446664809),(430,999917878962077846),(433,125909249728676),(445,1031441426616541319),(446,29017724939481407440912404),(449,441403896880578610),(450,69825498456124),(451,972891882010067078),(454,74357940935342691024781490),(456,69827377619015),(457,130857387729111),(468,1567320846489067604),(469,77380144655278989490118816),(470,307038449625372706996845379616),(471,74357940935342691024519315),(478,33854018585804027250196524),(483,139103322153153),(485,1121517267924459716),(490,468430990793498671),(493,9445746396066469290144),(494,4649007398023202455628),(497,5192925808246298801471710668955846),(501,4169459615997977272337),(506,1153061708849963198),(507,1139543212245393596),(515,563017030140936269),(524,77077323008161510292185249),(529,216060880781411),(533,1148557009174143191),(538,309518863138878035657555804180),(541,4685981960860726730799),(542,3984965149812410785837),(545,129757741613220),(547,1747451633954234372),(549,4464548965584940474433),(550,9408924972109620846768),(555,2231322579063310909998977780138028),(556,4464575992131244785671),(559,1121527164602958022),(560,8412710711890688999622),(561,2576145827663652890331965334962229),(563,563007134804615245),(564,9445746397716005167311),(575,37783101318059662709833774),(578,116556621946973),(579,1639378441399312433),(580,37480722248671019093557292),(582,123709890928849),(585,9445872500154771898583),(586,1153054009516753069),(591,123709487726724),(592,140204444491921),(597,508963939410526255),(602,110621398472192531379150926),(603,38388006963242141405921340),(605,1085494518219399334),(606,69823015378970),(608,1040437073549123637),(609,9445818463005819134127),(610,1139543212379906212),(612,98966181159044),(613,125909182669013),(614,633902378470275652120437309614),(615,1148557009375387855),(620,1121517267924459668),(630,572019281593229374),(632,1153045214564884685),(673,572025878663061551),(679,6912925703),(682,9335151512112028197038),(684,1134986279256858657),(692,14905478154053499658272),(693,4685936918816468164630),(696,14610384306913283522592),(697,1148557008301646014),(699,5132063721736688662495436910100668),(701,46733271146546),(711,77682892848727232232439986),(716,1153061708313116862),(717,123709488226454),(720,77078356160951921304895701),(739,9408924968812025708757),(741,213856219611140),(742,38387195225429858958237718),(743,216055242866692),(744,218254266122244),(746,213858904293420),(747,69823657405496341939363893),(748,224851335888900),(749,37783101295547713162223684),(751,3252489),(752,3350793),(753,3285261),(754,3318029),(755,3350799),(756,1139531666433941652),(757,1819524072674279468),(759,3318043),(760,3350811),(761,3318049),(762,3350817),(764,3252517),(766,3350821),(767,3186983),(769,3252519),(770,3285287),(772,3350823),(773,216057927548972),(774,3320792278522472734741),(775,217707194990636),(776,563003285440168001),(777,222105241501740),(778,224854020571180),(781,3285297),(785,4575080794195117850668),(788,4648867771589467684908),(789,31131979916104222539661316),(790,3726679202636423757844),(791,117111210000518),(792,15053106167432971141196),(793,3252549),(794,508963937866588197),(796,3252551),(797,3318087),(798,76473450434700799750308045),(799,220458121805900),(800,222657145061452),(801,217709342736460),(802,14942268070955837972498),(803,14647120165776485146642),(804,14757823148216879308818),(805,74357129242571351646634134),(806,9335137994715808047252),(807,218259904036963),(808,15052948535398095282194),(809,224307217989731),(810,15053106176229601189969),(811,3252585),(812,9445818453110080012461),(814,14942295096402295554124),(817,9408961009154118058174),(818,3136207726600731664390),(819,3318111),(820,2398355986297531924502),(822,138544169885749),(823,1085493419378909320),(824,140202833862860),(825,563003285574426692),(826,125909249728645),(827,1010196855121254340687550840876),(829,4686035980413802225696),(831,3006759),(832,633901773896676373164203933900),(834,1080990369707925609),(835,1139531116745236676),(836,7896071221203576725568),(837,9298240002412830990441),(838,1153060608063275196),(840,1153045214095081665),(841,4169459613798752854093),(845,77682892880257378365997248),(846,1751935993403359276),(847,97926681165491703145660485),(848,1581176),(849,279807698175818434919547650064),(861,31131979902594524645613572),(862,74357239914028594649202823),(863,1139533865389334624),(864,140202699579596),(865,4021822604766240997454),(866,131956831363177),(867,4685981958661636603974),(868,73752592536779443454230662),(880,77380661402831324217827543),(900,3542202753600629358668),(903,16980295892),(904,69826370871318),(908,9298240003512342618217),(913,9445746394417000456352),(914,69827377741886),(915,51682885672982),(916,563009333223923780),(917,5704745013),(918,4685981958661636407358),(919,468430990793293846),(921,572014334193319983),(922,5838733332),(923,572019281995743291),(924,571991791386394668),(925,1819489987679658030),(926,123710025089228),(927,127002116628567),(928,218256615145495),(929,4161183766),(930,1148557009912430812),(931,8523726907),(932,1008905279020638229),(933,9408852906269715611798),(934,140754200223957),(935,972894631594729605),(937,1324114368627269641),(938,572013234078015492),(939,1819516376227217440),(940,4685968424769251753998),(941,9408979025203170083004),(942,132506252402881),(943,1139547611097399511),(944,1153058410315129045),(945,140204713124056),(946,4464621033075656753200),(947,69825900986415),(948,1040450275608510614),(949,69827377872990),(950,572017632124526614),(951,1099002018432434381),(952,68723436593172),(953,69827377872958),(954,123709353992340),(955,122060287959175),(956,69827176415297),(957,69827377741889),(958,8486529217774857560160),(959,3557064724),(960,123709488226451),(961,62126769537041),(962,972891881875873925),(963,9187455935386055524416),(964,3320765255823988736044),(965,123709823836305),(966,118210855846020),(967,572019281996005438),(969,1108004270019068039),(970,69825498669118),(971,222656809050118),(972,14228553749),(973,46733808001044),(974,1144045712428294318),(975,123709421158521),(976,9445818456959310586071),(977,8523287566048020906046),(978,1153054011597389997),(979,572025875709927444),(980,76775866424604137023455430),(981,4612194980716792520757),(982,4026966036),(983,7969876198701979140116),(984,47834393460768),(985,69823350849574),(986,572025878327337013),(988,81923415285894),(989,33854018585810625662386222),(990,1121514519011033236),(991,1121518367771648213),(992,31133160660864922755940356),(993,8117540287063797563573),(995,139100905971886),(996,4026966052),(997,1035944469373296661),(998,563012082606710829),(999,139103590695117),(1000,69823350833184),(1001,76473634987712128386293907),(1002,57181517258799),(1003,4161183782),(1004,69827377856604),(1005,69823350874150),(1006,54431530385428),(1007,32989308690452),(1008,75263528040477499320868917),(1009,563000536660975669),(1010,68723839246356),(1011,68725181521973),(1012,216057591799814),(1013,307038449662306733038871625760),(1014,73752555643291295095881863),(1015,563003284097843253),(1016,51682885386247),(1017,140754200477909),(1018,562985691710398496),(1019,127002116546622),(1020,1121517267790217412),(1021,77380550699847784177729740),(1022,140204578291884),(1023,3320765255823652986886),(1024,69825498636358),(1025,563017031214440493),(1026,62128917299217),(1027,1013428676568686728),(1028,136905171460322),(1029,5839142982),(1030,5839167558),(1031,10133700628),(1032,2039860),(1033,81919790981188),(1034,127006076666023),(1035,5704687652),(1036,563017031214735452),(1037,15089999637986056552494),(1038,563009333223923732),(1039,309512213788597724866498904108),(1040,563000536661000252),(1041,46732801359908),(1043,98964435640381),(1044,12885696545),(1045,69825297104947),(1046,563003285574426677),(1047,572025879736918108),(1048,9408965512754617868478),(1049,127002116546625),(1050,9999482902),(1051,53332153114677),(1052,12818104342),(1053,47834460635158),(1054,3557081110),(1055,1139532216055480524),(1056,139103053717710),(1057,5838544903),(1058,77380144799411771899838671),(1059,1324114368895565830),(1060,3557031941),(1061,9076811516241478590614),(1062,1108016365720846423),(1063,563000534983155732),(1064,563017031214342189),(1065,1153054011731583152),(1066,47834460594229),(1067,1108018014988288207),(1068,8523409190731656536196),(1070,9076811514592278274246),(1071,9445881521099733999806),(1072,495453140528439334),(1073,5192920848324896149784143857320140),(1075,9372080965826292457557),(1076,68723839295520),(1077,136904700600407),(1078,1108005919353659539),(1079,9999654948),(1080,563017031214735420),(1081,1108012517093523543),(1082,1040450275071107208),(1083,9076838540038333137031),(1085,1153054011731746992),(1086,9408852906269715513494),(1087,127008761372838),(1088,1067415241476603984),(1089,1153054011597529264),(1090,4612194960922965704721),(1091,4686017992406457950253),(1092,1148550411634352305),(1093,1085491219751551112),(1095,1099010815599329485),(1096,972894630655205523),(1097,1157564208629153856),(1098,72846082639509208333557920),(1099,972890232608399496),(1100,37783101295547713162223652),(1101,3136320334185749331972),(1102,59927746158624),(1103,26642407428),(1104,1837530776884428881),(1105,69826371133531),(1106,123315119582654135588864081),(1107,68723839246372),(1108,218257218912260),(1109,490942942623146004),(1110,5838979091),(1111,507923),(1112,53332421550148),(1113,572010485097603104),(1114,2271845296823081182909463617748996),(1115,47833453936662),(1116,11073396756),(1117,140204712845505),(1118,77380661434362020106969276),(1119,1148536666665402575),(1120,1139529467276443853),(1121,122609976590540),(1122,14967038156),(1123,572019281996062790),(1124,8523227183),(1125,508960090381459488),(1126,14430036070),(1127,4685981960860727042128),(1128,4612231016111485501508),(1130,2361457992901419450412),(1131,4648867771589668995111),(1132,68726054076475),(1133,68725651243067),(1134,9408965508355497582782),(1135,69827176046639),(1136,9076811514592278274198),(1137,127008492937429),(1138,382843355278901268),(1139,1108007568553975958),(1140,2109620692288642715478819879559172),(1141,1139542110049312935),(1143,563000535318634528),(1144,68725651284027),(1145,468430992672440327),(1146,3837386693622905561120),(1147,544994935452770340),(1148,30528771529027799841030148),(1149,3837386691975785865248),(1150,1135029716073300092),(1151,314467599985224728719839821830),(1152,990910679572979859),(1153,468429892825489444),(1155,139104932995287),(1157,1148550411634622679),(1158,563003285440143392),(1159,572024229395554336),(1160,572025876515348512),(1161,4501496501875354517541),(1162,5172638446277990141194655717916862),(1163,127008023158934),(1164,117110136283270),(1165,972895727079120967),(1166,572024229395554366),(1167,69826370846779),(1168,623995532539951399431013286036),(1169,5192893614550836907584111668412592),(1170,1148557009375387829),(1171,5192888661883874720889247201091775),(1172,9799016580),(1173,9335174032860554993880),(1174,1153054009718079597),(1176,1148550411634647206),(1177,571992890025566240),(1178,9408924972110560551062),(1179,9408947493957323702462),(1181,9408947495606255362220),(1182,118207634522244),(1183,9445818439365111021713),(1184,131400163344478),(1185,1040450275608494216),(1186,138553499295951),(1187,12080816263),(1189,56080931921940),(1191,9445881518900375175340),(1192,1824027674583752780),(1193,1783495277937418316),(1194,9187478466036428349572),(1195,1148554810352132309),(1196,563003286044188704),(1197,563003284902903825),(1198,8523395679381877997718),(1199,119861197504711),(1200,118211795656837),(1201,29319882602904070756810756),(1202,563012080190726176),(1203,1108004270019068111),(1204,8412688191692588777604),(1205,72543814291113554859917448),(1206,8412688191693260423366),(1207,1148554810352263384),(1209,633902378359595187678180262094),(1211,9408974517204422500559),(1212,1148557009375371469),(1213,9445881521099734130863),(1214,1148554810553671896),(1216,16174760113),(1217,1148554810285105367),(1218,33853944789819434383802372),(1220,68726255427661),(1221,68725584339004),(1222,56629211316271),(1223,30226540096645993136242764),(1224,31131979902594524645572612),(1225,9408979014206107541697),(1226,130300517253180),(1227,1148538315999994054),(1228,55531511914501),(1230,1035950524204638342),(1231,572025878663061566),(1232,76473782561672966145056988),(1234,9445872513900143747292),(1235,9372026980363983839438),(1236,4169450606599229415441),(1237,107761266991175),(1238,292763115857379348),(1239,77078356178959722744570049),(1242,1121523315238371524),(1243,125908847091925),(1244,7305793433489248059424),(1245,1031448024491663570),(1246,508966138433806372),(1247,9445818456959444770976),(1248,52232909922324),(1249,9003002018649834406021),(1250,9187469459386929922181),(1251,53330676203540),(1252,1099005318040535174),(1254,609133602681357481412095959123),(1255,9445818456959444811991),(1256,8302034753247350358161),(1257,123709890928846),(1258,140203236540623),(1260,53881573187643),(1261,130857387704535),(1262,9445881516150522241214),(1263,1031443076219551892),(1264,9039904516195934159002),(1265,292768064733552672),(1266,76473450434696951191093424),(1268,3689610048812018343940),(1269,127008962683044),(1270,129757741752484),(1272,9076770979996205965462),(1274,1153058410180960472),(1275,69823350931488),(1276,9002984002601856114836),(1277,1121523315238346888),(1280,1121530463808921815),(1281,1139543212245663908),(1282,9076770979996205637767),(1285,5838979125),(1286,572025878663061569),(1287,139102651064525),(1288,118761685901447),(1289,15101255815),(1290,572025879736934462),(1291,8322211925),(1293,1031443076219043987),(1295,69823350931504),(1296,1153061706366836926),(1297,11207614486),(1298,130857387614374),(1299,69823350849558),(1300,69823350874134),(1301,69824827367477),(1302,562985691106394148),(1303,609131789255712101702833127489),(1304,563003285440045109),(1305,1153061708514320560),(1308,1085493418707820751),(1310,1108005919353659542),(1311,9076798003793396162710),(1313,1085491219751534728),(1315,9335065929974743187652),(1319,8818579613909079687364),(1321,1148550411634393254),(1323,8855464099249048592480),(1324,563003285440069692),(1325,15101280465),(1327,563017029805056045),(1329,563000534513369133),(1330,47834259144711),(1333,125908511531156),(1335,1837521980522930254),(1336,626473226744648405331644784657),(1338,572025879535558743),(1340,1031445275242807444),(1344,1153058410315161825),(1345,508960089911697440),(1350,1139543211977056432),(1351,454892702778163205),(1353,6308946005),(1354,5839044627),(1356,4094124070),(1361,8117526774614909689990),(1363,5838782483),(1364,563017029335531597),(1365,53332421533776),(1366,508963937866604583),(1367,1148555360443572417),(1370,999917878961578119),(1371,69826371084375),(1372,69826370846742),(1374,38386900045993434027507756),(1377,972894630789054597),(1378,3763342978061292322820),(1380,7896165820435117408342),(1381,81073589989720068),(1382,161079661477892),(1383,572019280922140734),(1384,140202699604172),(1385,69825901010991),(1387,14227513365),(1388,116552259510322),(1390,3542193746401240399948),(1392,38388006877664403509452853),(1393,4686022496006420889679),(1394,105565801316527),(1395,8117540287063663362181),(1398,222105711403052),(1399,46732801130504),(1400,53332488618001),(1401,6308945958),(1403,14647264289761727758386),(1404,69825498636353),(1406,5839044670),(1407,125909249466501),(1409,53330676514864),(1410,1315079681447600149),(1411,468429893160902701),(1412,53330676531248),(1414,68726725238869),(1416,1085491219550224520),(1417,34156250045217882449068076),(1418,69827377856572),(1419,572025879736934465),(1421,34156176249234388490338350),(1422,12818505781),(1423,255033179472752825838554226692),(1424,31131979916107522685370389),(1425,27204004159657834113449988),(1427,68723436593188),(1428,68725584339012),(1431,68726725271643),(1434,68726724976693),(1435,27203708975711765798461486),(1436,572025879736934494),(1440,3763397025106856566790),(1441,4612235519711716900941),(1444,563017029469773901),(1445,240189082819664412155060797484),(1446,508963938873499696),(1453,563017030409134125),(1455,62126769430560),(1456,14462814842529937571886),(1457,68726725025851),(1459,69827176546369),(1463,1315106072478261252),(1465,499956188252192790),(1469,626471413245747492231958921414),(1470,572019281391763503),(1475,68726725247027),(1478,53332153114644),(1480,4649011904371877314631),(1481,126451958227045),(1483,47834259169287),(1485,12953329760),(1489,132506520682669),(1491,17114325164),(1493,490925348289396781),(1494,67623992074276),(1495,224855832305670),(1496,572024230469156911),(1498,1157557610485874752),(1499,8486475169086804394118),(1501,123710025187532),(1504,9335137994716412084388),(1506,4686022496006420889647),(1508,69825498636373),(1509,572024227046481959),(1510,508966138500735024),(1511,1148554810553540824),(1512,4169459613796068098093),(1513,132506520756388),(1514,139103322218702),(1516,135805055565988),(1519,53332152950804),(1521,311987186397950437611635310614),(1526,1085491219885859022),(1527,4575080794195117850661),(1528,4575080795294830805029),(1529,572019281996005441),(1530,132506654990502),(1531,140204713124065),(1537,2039872),(1539,983104),(1541,633901773564598946090261651632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c03b807501bd 0x25ac048808f026e 0x20542d5858f0526 0x164409081250246) (w 0x6cc22f84650f52 0x27d429a80711022 0x1ab203ac259065e 0x9cc03bc6ab10d6)) (q (w 0x1c412c849d00ea 0xa9429a81af0126 0x1bb442a86ce80eb 0x28c436e408f8dbe) (w 0x204435b84c10d9a 0x2712090c08f00e2 0x2042091c327071a 0x9cc4cb41378242))) (q (q (w 0x13944b64153826e 0x9cc09041af88be 0xa940a985c5035e 0x75c4fa809300e2) (w 0x1e407041219022 0x139422e8315025a 0x7ac1c580291012 0x1fe41a380910362)) (q (w 0x95c0918295064e 0x304007805b054a 0x1d44fa827304ee 0x48429a88110366) (w 0x494561800e80f3 0x48403c84650236 0x55203ac53500ea 0x27d403a885713aa)))) (q (q (q (w 0xd6a03ac0710a6a 0x75c152813707e6 0x142c22f896d05b2 0x14d404980750a46) (w 0x1bb440686de80f3 0x24e11a81368123 0x20b404981d70d95 0x9cc03886b70122)) (q (w 0x1b72049c81104be 0x24404980c18fc2 0x1e412f82730d6e 0x1c440880750a46) (w 0x1e606086ec80eb 0x24603886b71022 0x20440eb886b011d 0x14d44b340918122))) (q (q (w 0x9cc1ad88c30127 0x1d403b85170a6a 0x30603886b680eb 0x38643f812513f5) (w 0x4862848523026e 0x9441e582b91369 0x75c09080748247 0x27e404a82788243)) (q (w 0x48402d800f0652 0x38409b8251008a 0x11629a807503ae 0x1a5c37980eb1109) (w 0xc1c18484c10d9a 0x4dc1288045052a 0x75c03a881101c2 0x48c03b40458182))))) (q (q (q (q (w 0x16449e412180ea 0x2444fd876900b6 0x11403a85170242 0x24602e8896808b) (w 0x1ae44b787830dfd 0x1a6440881f91452 0x23c36782510122 0x2dc06080751022)) (q (w 0x3840eb80450dda 0xb5c1ad404580ea 0x145c03882730ed2 0x14240eb853513ea) (w 0x1b72022c077008a 0x198c35c40758e56 0x282c29a8215043a 0x7e403a80451022))) (q (q (w 0x1c435b88110d4e 0x1ae451586aa80eb 0x20440228523179e 0xa9203ac0750d4e) (w 0xcc409183250126 0x21644b44077808a 0xcc4013812900ee 0x75c03a8273008a)) (q (w 0xb2413581cc808b 0x68c224835706aa 0x1e203ac0b71022 0x1adc1b8837706f2) (w 0x1c64088071008a 0x1c405b8075039d 0x1b7a03ac8110346 0x1d4038831910d6)))) (q (q (q (w 0x116022837706f2 0x294a038c89f0e85 0x7e44fb4075821e 0x158a03cc0eb00ef) (w 0x217a047c1fd1756 0xde44be8507163a 0x16a429981d50d4a 0x142c20c85968123)) (q (w 0xf9c08e89bf0a0e 0x14cc1ff86cd0f0e 0x6ea049c1d70b52 0x1adc04981f90f32) (w 0x1d840d1809117ee 0x16a429981d50d4a 0x1b743f386cc8123 0x2440eb898310aa))) (q (q (w 0x14cc0ea86a50ec2 0xde43b186b70b52 0x85407387f48123 0x244250885f0d2a) (w 0x1d8c35b8bcf0a0e 0x1d840ea86a506f2 0x75c35385a90a66 0x10ac16a89268123)) (q (w 0x218a049c3e7038e 0x25cc2c9829f05b2 0x2c5c35840c18546 0x2ce436940e1808a) (w 0x1adc0eb804501c2 0x38604886b90792 0x38436a877b0e35 0x1adc1e4809103ae)))))) (q (q (q (q (q (w 0x13841558b1281c3 0x2fcc378411d89ba 0xf2436686f30df2 0x26ec46086808243) (w 0x28ac37541238772 0x48401d81230d96 0x1a9428685110a6e 0x75c1bc81d50a82)) (q (w 0x114070851f0b6a 0xfb426840e18122 0x2674588812b10f6 0xd142ba894715ca) (w 0x124412e41218772 0x1644d089a51486 0x91413f840f0012 0x14440908b7b05b6))) (q (q (w 0x1d7c2a0850d0a1e 0xde40ea80450a3e 0x5bc3ce40098b7e 0x94c15f823709ea) (w 0x164521888b0e7a 0xc3c1bc85bf008a 0x24407081d70012 0x220c15f873c8243)) (q (w 0x2674445828b0256 0x280418780450242 0x4861bc80e10b7e 0xb84445812b10f5) (w 0xde4090812385b6 0x220a090c0e10b7e 0x4960b781350946 0xc3c4b687fb0f3a)))) (q (q (q (w 0xafc1f48a4e8253 0x4a43ce816f1106 0x75c00481210a42 0xde402280910b7e) (w 0x290a09ac0e1061e 0xc3c27982370256 0x5bc09a89228257 0x484290812b09a2)) (q (w 0xde42df80450246 0x3840eb8009061e 0x49426841218122 0x1dbc02c866f0256) (w 0xf8c288899d05b6 0x48429187f30e9a 0x24402283790012 0x2607081d70b7e))) (q (q (w 0x1ae206cc5b501b1 0xaf420940e18122 0x1142df830f0252 0x2f41af412186f2) (w 0x14dc3874123865a 0x19b428f85b50a82 0x4964088c0306f2 0x1a940eb8a2b0d95)) (q (w 0x147c495412983aa 0x4d658b86e48257 0x75c3658a810242 0x4ac35b80450dc6) (w 0x16fc09a412186f2 0x14dc09586b70242 0x1b2c37181290dba 0x240488045024a))))) (q (q (q (q (w 0x246070837903ae 0x75435287b50d4d 0x4861cb81d701c2 0x49607289d105ed) (w 0x4944fb81d5104d 0x4840eb86a706f2 0xa92070c00901c2 0xee406c84f108d2)) (q (w 0x24407086b70b6a 0x2f4a004c3790012 0x2461838253069e 0xa8a06cc2170d39) (w 0xac1a240e18a76 0x4862a983b50a52 0xa8a092c9250d49 0x4a6022853307c2))) (q (q (w 0x235a09ac2150e85 0x10c44c7413794c6 0x54e18c8b490ac2 0x54c27d828f039d) (w 0x2e3405c883b003e 0x2e61d0807d0ce6 0x54e2838515068d 0x5be08981150cc9)) (q (w 0x10520d7c30f0d21 0x6c6265837314b6 0x2d0c1eb82230169 0x2adc3b587730e8e) (w 0x2f41ae41c78a8a 0x75633d8218839f 0x253a0f5c30b0c79 0x7e4427421987f6)))) (q (q (q (w 0x6b60d686a4846f 0x82a122c39b0811 0x4f45d6420b8b76 0x7dc44e82410422) (w 0x7160e286a48423 0x1a92055c1b30155 0x149435240a7814e 0x96629586a484a7)) (q (w 0x1a9212ec5310d49 0x41c35242778a5e 0x42e08586a4820f 0x1a920ecc1b303b1) (w 0x1d3c35242798f8e 0xa0647586a484fb 0x1a92142c9190d49 0x2a8c352428f92c2))) (q (q (w 0xa8e0d98ae4853f 0x1a9215ec1b30e91 0x6cc04d42bf95fe 0x5b60b686a48137) (w 0x13220f4c1b303d1 0x6cc15042d58366 0xb5e48086a48543 0x1a92184c7c30d49)) (q (w 0x434352430b9122 0xc560d987ec821b 0x1a920d9c1b3128d 0x1e6c547406780ce) (w 0x114371432f8496 0xb34384434f8dce 0xd762a285870e4a 0x1eca1b0c89f0191))))))) (q (q (q (q (q (q (w 0x2a0c4a843798226 0xe362bd873b17e6 0x2cbc0ee88df166d 0x1dcc58a8ae309ba) (w 0xf062a28b430ed6 0x14e42ce869b0b31 0xd3c01d86f087c3 0x168c1b68092869f)) (q (w 0x2435a40938ae6 0xfb61b6894287c7 0x26fc52d833101c1 0x277a070c3e70836) (w 0x11c142810d0a2e 0x436185828b052a 0x22fa207c1f31035 0xf0220cc32506d2))) (q (q (w 0x217452d442b88ee 0x2172218c36d15ce 0xaa22ec36d119a 0x141428683451426) (w 0xc941b683df08ba 0xd14042849e88bb 0x9ec1368ae70a0a 0xc941b6859b05f6)) (q (w 0x9b422e82a484db 0xa34021800e84db 0x245c1398431010a 0x1dd43b785050d62) (w 0xdb4136830504a2 0x1b1c35c426d864a 0x1c7459c871e85f7 0x10c434282fa8863)))) (q (q (q (w 0x1e1416a42fb8892 0x141418483e91096 0xc1412883250ede 0xa92182c77506da) (w 0xb5406d89c313c2 0xc941b6827b1096 0xac15240db860a 0x14344e182d50b36)) (q (w 0xc14192836d0a0a 0x10c655781d88057 0x160c31589cd0105 0x1dfc0ef814311ae) (w 0x68c3d6872f0e86 0x10c42e182350792 0xe5406786b50d0a 0x270c152830f0a0e))) (q (q (w 0x105c1508011138a 0x2b404282d5082a 0x53c42580db04be 0xc941b6802b04f6) (w 0xc141368449136e 0xa1450983c9012a 0xac51f40839426 0x2142cd82a507be)) (q (w 0xc141b6800d05ae 0xdb428286c8801b 0xae0068a13064a 0x1aca067ca130509) (w 0x141c187843105f6 0x36c4e289c3082a 0x97c06780ab0542 0x341f4802b029e))))) (q (q (q (q (w 0x26dc192836d0106 0x18bc1a1400d84da 0x341a285050d7a 0xae1b68305064a) (w 0xf7c51f808d0729 0x141c13d802b054a 0xc1400683450a0a 0xa92006c32506da)) (q (w 0x341db83b10f02 0xa3455a87b88057 0x95c24f4083867e 0xf940d08083068e) (w 0xdb41528a5b12be 0x341db83b1064a 0xeec4af400d8056 0x29d40e3402b8766))) (q (q (w 0x2360a0820e8107 0xe8419e82af0869 0x22ac21a40cf8a8a 0x1e7c35a40db903a) (w 0x18417880188283 0x147c3ad40198312 0x53e083844280c3 0x68614c89851619)) (q (w 0x1f5a06cc0d9088d 0x27a20b3c16302ce 0x298c2b3854908ee 0x25c15841c78aca) (w 0x208c21c877f029a 0x83e0d1842108da 0xf0a136c4fb0ac5 0x2bc4347427b8572)))) (q (q (q (w 0xb9c18783130d5a 0xa861cb82550516 0xf0c193886f13bd 0x9fc4f581d301ee) (w 0x14b41a68065128a 0x110a0e9c3ff0542 0xe5c3ec84751172 0x210435b8a6b012a)) (q (w 0x1a3a158c2551472 0x1ebc07280e9033e 0x7bc15886b90b5e 0x1adc0d5884f0d4e) (w 0x28e41cb82551082 0xa920cfca6b012a 0x28e412a8a0f0d0e 0x74c0cf86aa8357))) (q (q (w 0x37a0e9c6ad033f 0xb7427982b18822 0xa9409382db05be 0x9405582d5010e) (w 0x9542888bd913be 0x19bc1db84cb061e 0x109442b82a4804b 0x106c07280cc824f)) (q (w 0x254027830f0562 0x3c50d8087010a 0x49c13f82df133a 0x19bc26583b7004a) (w 0x19bc02d82a103a6 0x34356402583a6 0x960cf8025010b 0x110c273874d0d69)))))) (q (q (q (q (q (w 0x9540118029052a 0x255435a402394d6 0xf0a011ca6b0046 0x6ac011838b0122) (w 0x1ad2011c025001a 0x16cc2754025804a 0xb7400489450916 0x1145db827f050e)) (q (w 0x9541508023004a 0x223c33783c28047 0x277c326851700b2 0x14b401181b3062a) (w 0x81c055402384aa 0xd041a185170652 0x8e12a852d0046 0xa9400782fd06f5))) (q (q (w 0xbf413840258652 0xc2c0074029854a 0x922043c2550046 0x9f2014c029060e) (w 0x21a048c2bf0a2e 0x8c04882550052 0x53c27480668053 0x3c1248047009a)) (q (w 0xc9c4ef830b0122 0x11e12a80230052 0x10406680e501bd 0x11c148804f0086) (w 0xe3c1c589df012a 0xa400783270612 0x954011830b0122 0x19407486968047)))) (q (q (q (w 0xdcc35640298ab2 0x138c41840418046 0x6b428e404387ea 0x123c0858442808f) (w 0xe4422987ba809b 0xe6c57988010eda 0x267c3ec82230746 0x1aaa033c0b707a2)) (q (w 0x19a043c02306d2 0x104043847509a6 0x1db4229871280cf 0x2dc39f8af31002) (w 0x122c04383d100ce 0x17343aa40678082 0xf4405b8af31002 0x1dfc3558091813a))) (q (q (w 0x1040118369029e 0x954033844301ee 0x19e28789368083 0x37e07b88a7020d) (w 0x42e25f83fd00cd 0x42c12a8ba3174d 0x42c02182a48217 0x144c2878bd30886)) (q (w 0x10e12a8ba3174e 0x3dc0dc80df026d 0x1c4a06fc1070346 0x20f43a180df00c6) (w 0xe5c05b8107084a 0x41c3bf80950692 0x104199804301ee 0x10e043806504aa))))) (q (q (q (q (w 0x10e02180410d71 0x2d82012c3270049 0x264408a81f70fd2 0x29e41cb80df0e26) (w 0x57c0ee810f1262 0x274505883d0372 0x1943bf8095012e 0x68c02086b901ee)) (q (w 0x19d41b18107004a 0x2dc2968043111e 0x26542214025810e 0x15b426182788087) (w 0xddc01286b480c7 0x29c00740238046 0x432012ca6b051e 0x9541b984cb14b6))) (q (q (w 0x37e0ea823a810f 0x171a085c5ad13b9 0x96c3dd410d87de 0x4de1e68244824f) (w 0x13720b9c53302e5 0x7dc0c081b9028a 0x6ae0f887de833f 0x1f220d9c21f16f9)) (q (w 0x3dc47241d3827a 0x28421f8441048e 0x81e4f1823a83ab 0x44611181110fad) (w 0x9163eb80390e85 0x92619e82a9005d 0xcba12dc8130389 0x51c21e40a38146)))) (q (q (q (w 0x1c9c1e780b8828f 0x1c7a05cca17016e 0x124c0a540098012 0x220a5c5bd06da) (w 0x1be401d86eb00ca 0x52c38740098296 0x9145a0414b878e 0x9f61228ac484e3)) (q (w 0x154426682a30ae9 0x86629d821884ff 0xa1e1118bcb0fad 0x172a150c3a11039) (w 0x211a151c0af0166 0xa8c41e8aef0062 0xaa65b785f70bfe 0xac6111807b0bd5))) (q (q (w 0x1be216bc4850d6d 0x42216dc6eb0076 0x68c154410984e6 0x68c1bc838c85bb) (w 0x2b442ce42df81d6 0x237c49942fb9062 0x190414e80df081e 0x1514076895b026e)) (q (w 0x4de1e480d481bf 0x10638280410dbd 0xa9217ec46f00f9 0x2224429844d1442) (w 0x14e411785950aae 0x1d2182c5af0972 0x2bf40e8807584be 0x2dc4268067042a)))))))) (q (q (q (q (q (q (q (w 0x247a183c5390972 0x4844af41dd83ba 0x48613a8325141e 0x33405780b31595) (w 0xb341de4275818e 0x13ec4158b67062b 0xca61118bb0864f 0x233a15bc2ad056d)) (q (w 0x3ac356432f88fa 0xd062a888bc867f 0x96a155c2ab15b9 0xd16410834383de) (w 0xd0e1d0834314b1 0x4a21a4c51f0d6d 0xcdc1a741298b52 0x8ae235822a869f))) (q (q (w 0x1b8202bc0f100ad 0xdcc39143798a76 0x3861b680e086f7 0x5b20b9c51f02e5) (w 0x15444d7416d8046 0xe3600689e48717 0x70a1c7c0451229 0x22c04441c38966)) (q (w 0x22e0ce8a168113 0x18a0cec04507c1 0x108422c40638ade 0x20e03e8082872b) (w 0xece11f86690475 0xede1b68a5b0515 0xeee13b81070889 0xc9a054c8df0151)))) (q (q (q (w 0x7340e881a902c6 0x23d42e88570839b 0xb2c0934327872a 0x150c53a8801080e) (w 0x732093c54507a2 0x151410e8b6716b6 0x32400a81bc839b 0x131c0ce40c9813a)) (q (w 0xa0c1af419d8466 0x3944df428386ca 0xd243bd83c900ee 0x1de2df8a0104a6) (w 0x2dc40584511079 0x1941a742cb89fa 0x4021a4c34d0136 0x21dc1c3434f803a))) (q (q (w 0xe4c212817105b2 0x1b7a16cc2730a7a 0xd7e04a80a114d6 0x47a1c3c215071d) (w 0x246c396438f940a 0x7c3bf43c78f1e 0x2cd431443df8042 0xd521f0c4770f9a)) (q (w 0x10e21abc3570592 0x1bfa1fec48301f2 0x1bf43be846f0046 0x40e081812c8823) (w 0x63c2458c0b07ed 0xf961f28844831f 0x280a20ac14b0d95 0x123c3d242318462))))) (q (q (q (q (w 0xf6e1ed8bba8863 0x105a21aca230259 0x19c41b9841b091a 0xf6c20d437b86f6) (w 0x1a2436543db912a 0x27c1278b28882f 0x106e4d686ba849f 0x8645d384e311b9)) (q (w 0xeec0a7804d0a26 0xbe45c3404d87f6 0x8fc0bd81570396 0xb1433b86150436) (w 0x102448688ef081a 0xe0a0a7c3a111e2 0x5bc0e841578702 0xfd4152417b8186))) (q (q (w 0x36a0e5c5ad0216 0x76206dc1a314c6 0x1d0406341d98a7e 0x1d5c4ec861285f3) (w 0x11ec13a889b0f2e 0x10840a688f70496 0x9d21c1c39516be 0x23ea21cc0cd002a)) (q (w 0x1e3221ec0170fba 0x125c1b2864b01ae 0xe5c19d8577062e 0xbc0568011002e) (w 0x14fc06680c704ea 0x3c05f8282805f 0x146c0d683bb057e 0x10f401740d78a32)))) (q (q (q (w 0x71404a80cd04ea 0xbe06b810704b2 0x62c46e82810259 0x17401782790466) (w 0xfec357868f020e 0x134c29d833f1506 0xbe12c855114e2 0x17ec3ab8b071609)) (q (w 0xe541c184390f2e 0x108419f8a8311f6 0x9642a88a71005e 0x1ac435686b703b2) (w 0x1e2434f8b28805f 0x10342b882c50c66 0x2d7c541840912ca 0x62e19f83a111e2))) (q (q (w 0x234401084ab11d1 0x2d7c2b841c58842 0x7ec07f80eb0bf2 0x11dc2b385db0042) (w 0x1ab41d0818b1132 0x1aca017c1d9005e 0x6820c5c6b7024a 0xf741248b29003e)) (q (w 0x256448688ef058a 0x15f4075801f8c22 0x1ac20d0c3a100fa 0x26643168099064e) (w 0x62c1d081a101d6 0x624029889e8133 0x1e5c30b80cd018e 0x234309860f0baa)))))) (q (q (q (q (q (w 0x23611d8241042e 0x227c00b80150299 0x183c3cb80cd018e 0x2340fd81f30c26) (w 0x5e21088f5072a 0x76401780990d59 0xb344408576805f 0x2361cb839907ba)) (q (w 0x13406b82470685 0x13629d810704ee 0x1aaa017c02f0d4d 0xbe017809980fa) (w 0x31e1ce855f0239 0x2c345e6881f09c1 0x91c28c825a819b 0x11d413b84430882))) (q (q (w 0x7cc06380cd023b 0x1e0c0c1826303de 0xe5c1238344818f 0xc4402e878b052a) (w 0x2d7c06340cd86da 0x35c06682f70d1e 0x31e08382770d62 0x159c34783970f15)) (q (w 0x23dc5b181c50f06 0x31c35886af08ee 0x24c1f3853b0d6e 0x1a9c0ec802f09a6) (w 0x7640928092818f 0x86421886ae819b 0x1adc35386b1002e 0xc3c2d680e101ca)))) (q (q (q (w 0xbc06380cd0d66 0x5e29f802f0282 0x134356402f8162 0xe8400f40b187f6) (w 0x15f4058877d01d6 0x49435b8b93069a 0x76400b802f0d8a 0x15f4052804c803f)) (q (w 0x7c36786d90292 0x5c0ec86c5024a 0x72c06e8a3c803f 0x8640c98495078a) (w 0x1b142d689cf01c2 0xdb41f3853b002e 0x1bca00fc01f019a 0xbe01d833708de))) (q (q (w 0x10e41082470085 0x1bba026c6c5002d 0x22c05c40a588da 0x22c05286f08117) (w 0x3ac0a740b18efa 0xcdc0b680a48173 0x2e435640a58076 0x2c435b84d30852)) (q (w 0x76402680a509a6 0x504353801f002e 0x5e354853f003e 0x149c1bc83410549) (w 0x2b3200fc5a51326 0xf7c27e810111e6 0xb5c19e8339063a 0x1dfc0f78143003e))))) (q (q (q (q (w 0x1acc23781a30f5a 0x1ac40508429002e 0x11dc40e401f8d5a 0x22ec35782d70d6e) (w 0x1ab405080170d66 0x13604c801f803e 0xbc38c882d0de1 0x7c359804d08de)) (q (w 0x1bf417e86ec805f 0x7e359801f005e 0x30428a880f0e95 0xdb407080e50142) (w 0x1aac29d809307ce 0x5c00f85b10066 0xbe01986aa803f 0xbd2026c1ef0239))) (q (q (w 0x7e3548017003e 0x1dfc3b881fd13d1 0xfd432c40938f5a 0x16bc519822f0432) (w 0x5c00f819b0a76 0x7c0f186aa803f 0x5c17a86a90142 0x102c046840c802f)) (q (w 0x272200fc53f1506 0xa9409d832b0fa6 0x10943e78527020a 0x23613281190236) (w 0x9c1968049001d 0xcc4139810910fa 0xfc41df402786da 0x149c1c581390682)))) (q (q (q (w 0x76435b85a50452 0x2a641004049802e 0x227c4ae8621021e 0x23f418f8143015a) (w 0x1c3439588230146 0x15f402488bb0346 0x5c0ec8273046a 0x11dc1ef82a88093)) (q (w 0xe8405082a1067a 0x112402480998346 0x12635680170d66 0x124052c70f0d6d) (w 0x20b404c86f28163 0xaf44a586ec8133 0x112402480b10132 0x76400b8305002e))) (q (q (w 0x124013802e8093 0x27540464049802e 0x1ca2046c539084a 0x11042228475048e) (w 0x266212810704ee 0x26e2058c7531531 0x9d4347833500ba 0x1e2205cc2470496)) (q (w 0x5ac3ab81470162 0xba445086410c12 0xfec0ce8279003e 0x2d7c54180b91162) (w 0xd34224857d01d6 0x154453886af04e6 0x12400b808d04b2 0x7e00b808d06a6))))))) (q (q (q (q (q (q (w 0x5ac576806d047d 0x3ac175829d0c82 0x7c359406d85e2 0x7e35b86ad0d4e) (w 0x1e243198655049d 0xba42b886150492 0x18445af890d11de 0x2361d088f101d6)) (q (w 0x17e431040b18d66 0x15245838b0503fe 0x206421785670542 0x66444c85db08ee) (w 0x2c436a80990da2 0x7c02480170742 0x1ff41c3401f8d5a 0x5e40c9818d1612))) (q (q (w 0xf74586847509de 0x243417383c9058a 0x15f407586110812 0x20e2058c3a10972) (w 0xfec49a8067015a 0x12e4512890b021e 0x29400fc017003e 0x23404586f280cf)) (q (w 0x105c04c8198811b 0x5c03383a1011a 0x21ca046c01f0092 0xe741d2880b1722) (w 0xc6452b84250132 0x1bb435f870300fa 0x5c29c857d011a 0x2c2046c01f0092)))) (q (q (q (w 0x5c04684d30116 0x1b32033c0670aba 0x134c00f80670116 0xf241834067811a) (w 0x23403386ed1526 0x12417a8017003e 0x7c0138016803f 0xd3a00bc01f0f3e)) (q (w 0x2d8c593877108ee 0x8440be85fd0c2a 0x7e40758b03054e 0x180c00285d0803f) (w 0x5e00b86a8800b 0x10042b28a5f11ad 0x2e5c3f880cb09f2 0x20f40af8ac51086))) (q (q (w 0x2d02013c09d012e 0x2ec59a84f9172e 0x7e423b87cd10e2 0x1260d18a2d01b2) (w 0x4c30788430009 0x98c5af88690196 0x232a002c0b701ce 0x155c15240678746)) (q (w 0x14ec2d6810b0b2e 0x7d446d408b87ce 0x2661b0860e811b 0x68c4c6841b138d) (w 0x4841ad40b181d6 0xc9429d8a0f0d82 0x20d40a940b986d2 0x14ec4738973015a))))) (q (q (q (q (w 0xde4152825106d2 0xa3205dc0170832 0x9ec3c6800f00b2 0xc9414783090616) (w 0x166152825106d2 0x1ab407583fb0175 0x5c29f80b90b92 0x20fc2d040bb8d4e)) (q (w 0x30629d8979099e 0x21243d681f10161 0x25453540b181d6 0xf541f080930d5e) (w 0x15f435b8743119a 0x2ec35982350172 0x1b1412f8017001a 0x12c05e800f0022))) (q (q (w 0x2b4192836906b6 0x4600b853b11ce 0x1e342ab8427008d 0x9741478059004a) (w 0x2e4025835b0022 0x14ec00683690832 0x1032008c017064a 0x238c0084047875a)) (q (w 0x4d42cb4011802e 0xd6c056895f0aae 0x24ec1b488e7092a 0x14ec0ec819b0b5e) (w 0x16600b8011064a 0x248205cc89f1079 0xa1414f81ad075e 0x12c1ad84270f1a)))) (q (q (q (w 0x14ec1b48023051e 0x4412e80c1064a 0x5c4718059002e 0x461fd8017001a) (w 0x16c15c82d50511 0x9cc48b82910516 0x1eb2025c25106d2 0x2a202cc77f17de)) (q (w 0xa92054c91101be 0x59c2c540bb8606 0x77431140c18446 0x6ec5f881bc818f) (w 0x8ec231858a819b 0x19042b440d78356 0x366075839f0732 0xe6406c83d301ad))) (q (q (w 0x87407580a1073e 0x9fc24d81e881af 0x5cc030859f0d82 0x147c29b80450e8a) (w 0x1ae406b86b280c3 0xe5c11a890700c2 0x222030c6b50d52 0x26dc044c2a5084e)) (q (w 0xb5405589f1141e 0xdac26c89c5064a 0x14dc28f8061064a 0x1861cb86b5008a) (w 0x14dc3f982510575 0xffc1cb87bf0796 0x7458f40d7846a 0x1f243f282170302)))))) (q (q (q (q (q (w 0x7e43f78241131a 0x35c16b40d98346 0x1ae206bc6b500c2 0x35c03082d712ae) (w 0xf243bc40d78d6a 0x35c16b85450f7e 0x1adc35a8061072e 0x122c0ea406180c2)) (q (w 0x16fc3d040d7884a 0x296c20940df97da 0x3862d4812907ce 0x11437e8b170d6d) (w 0x3861b780e081cf 0x27c44db82510111 0x271429182d50156 0xc941e5836b09b2))) (q (q (w 0x37a044c537008a 0xf9c07084130602 0x1ada055c36f0b52 0x1ab41b785370256) (w 0x2ac03b86b881bf 0x2c5c35940e1872e 0x37c35886b901c2 0x1841cb86ad0156)) (q (w 0xc3c1094061808a 0x124c1f282a48157 0x1ad206fc5b903d6 0x1baa030cc0300c2) (w 0x18435a40e190ce 0x584556875880c3 0x12ac22b41058446 0x40e02d81028213)))) (q (q (q (w 0x42e0fa81fd0c1d 0x103417489c107b9 0x2840758a830812 0x166c47082a48237) (w 0x257c1c6411d86da 0xdb42dc8493151a 0xae0158460824b 0x1d32094c7e30dbd)) (q (w 0x114358413582aa 0x231409041398d6a 0x14dc19288c1145e 0x1ad435484a706e2) (w 0x2104044412185be 0xc941b8853712ce 0x46c37540898d6a 0xd3409c81210112))) (q (q (w 0x1ab403086b51806 0x1c5403c87128113 0x2c5c16f86e880f3 0x1c8451886ea8237) (w 0x1e602280790236 0x4d403c80e70e09 0x1e635a8c030112 0x22658b87cb0fc9)) (q (w 0x1baa073c05d100d 0x2260fc80890e56 0x1ada08dc7b50d6d 0x1e4006812b0112) (w 0xdc429b80451806 0x1ada03cc6b30d6a 0x1f94044c3710ec6 0x1aba090ca6b012a))))) (q (q (q (q (w 0x22609080890f56 0x1adc51880d90dc5 0xdc43b1804501d6 0x4a438141218112) (w 0xdc43b189830242 0x1e40308c070112 0xcba03cc6b30d6a 0x2261e689511142)) (q (w 0x1d7c500811b0e09 0x1b7a08dc36b0a46 0x241c35b407780ee 0x3a094c2370243) (w 0x27e412b83c310da 0x4a404a87bd09b2 0xdc448385370f26 0x4a6291832507fe))) (q (q (w 0x48451887b50dd5 0x1dc37541218252 0x48435b811b0fc6 0x1e40308c07120e) (w 0x64c08140618d6a 0x25ec091838f001e 0x11410c83fb03da 0x142c28385a70a6e)) (q (w 0x1ad4030837112fa 0x68c5f1406180f2 0x3d41bd4077816e 0x69c4c840798b62) (w 0xc3c1b983da81eb 0x3a402841038b82 0x155411383aa80a3 0x52c36b411b8416)))) (q (q (q (w 0x18435541218e3a 0x1d8c06c86b68247 0x2be435486b906ee 0x300c02286b1106e) (w 0x18435586b50d66 0x1140eb8828808b 0x1161f186ad0d6a 0x1f02030c7eb0811)) (q (w 0x2dc40080c9025e 0x3661e8834b0346 0x15aa02dc05b1251 0x64408f412987a2) (w 0x14cc3f9411f825a 0x48c5158c068257 0x1ad409586b8825b 0x2b5c5ef81228257))) (q (q (w 0x4b4603812b0dbe 0x25f451586b88257 0x114091852306ea 0x4ac3548c070d6a) (w 0x48e0918c0710aa 0x48c2d3812d0d71 0x252a022c0450d6a 0x45c54c40918122)) (q (w 0x173c10086010262 0xc7c15180af0c3e 0x2d0405c41238286 0x59c08240b98c1e) (w 0x2b8c32041058346 0x11dc30983a30736 0x4ae2a281f5105e 0x1f6c3e888c904e1))))))))) (q (q (q (q (q (q (q (q (w 0x17b2096c0eb043a 0xf343a180d3113e 0x153406a822103ce 0x6ec04b87c9003a) (w 0x51410640d38346 0x6ec00e80971322 0x7602281a30f92 0x2ce209ac13f17a1)) (q (w 0xcdc38940898112 0x1adc03286aa8273 0x183c31480708277 0x1c60d1808d14c6) (w 0x2620a2c14b0d99 0x105437440998ee2 0x5160a286f68293 0x65a0a6c26d0375))) (q (q (w 0x46c11383b50176 0x16ec29480f1127e 0x90c08c81768177 0x16ec18680bb040a) (w 0x4437840bb8336 0x149c06b40f18e2a 0x46638186fb01af 0x46e39080110ded)) (q (w 0x191c324829b0969 0x12041bf835c829f 0x2cd4046822101aa 0x2cd4361808c82a7) (w 0x1b6c00886cc811b 0x1e5459189d882ab 0xee406f4161915e 0x7d406940df86ce)))) (q (q (q (w 0x5b60d18b2082cf 0x5ce0d1898d0d75 0x5320bbc2090db1 0xf620a6c1fd037e) (w 0x50c3bf41798a96 0x16ec0c741438f5a 0x7dc0e98a1e8303 0x62e21083fc8307)) (q (w 0x188c3e4834f0f59 0x27620c6c60f0bf2 0x1004211833d0c8a 0xf7c04e86010c0e) (w 0x91456281171092 0x34c1e688af0fae 0xfa0c7c0d50442 0x6320c8c0c50186))) (q (q (w 0xc6c3244193831e 0x108c333850307b2 0x45c30086070c0a 0xb3445787d7048a) (w 0x69406a82210e8e 0x6360c9818d0a9a 0xf4c26e82ef0911 0x30446481050a96)) (q (w 0x64e0c684af050e 0x13745a682ad0e11 0x162c25788c9020a 0x41619482230a96) (w 0x6360c684af0326 0x2a3c06682450245 0x64e0d1877f0f5a 0x13820cbc27d0fad))))) (q (q (q (q (w 0x13820cccb1b1142 0xe220cecaab1226 0x1354202843709fa 0x66414c824d033a) (w 0x160c2bf8805030a 0x186430a8637095a 0x254445241998c16 0x66402886930d46)) (q (w 0x34441e80310196 0x188c2f7889f0f92 0x1854309860f0172 0x27404b81970442) (w 0x6340d181930142 0x1a421782b480a3 0x191417984e10a06 0x1a630987891636))) (q (q (w 0x10dc26a84d700e5 0xe2402f824d09fa 0x160c2bf80690532 0x179430a8637095a) (w 0x2c6c1f540698c26 0x1bc26e41998f12 0x1fc281406f89b6 0x1fe0cc854b0b0a)) (q (w 0x191416981e50a05 0x10b403f829b05da 0x1a401e806f08f2 0xdc01880cb01de) (w 0x1f241d480d1107a 0x197c2f785f3113e 0x184c30780b90c46 0x25c0cb82210c2a)))) (q (q (q (w 0x68c0c980a1013a 0x1be48981b880d3 0x1bb203fc4ff0369 0x52436f40d1828a) (w 0x63402880688333 0x2a3c454895280a3 0x68c06082230222 0x5a2034c4af0d26)) (q (w 0x5a201ac039006a 0xd40658031005a 0xfa016c047090e 0x100c55684df02b6) (w 0x99c01680c50186 0x10dc33c81750c72 0x13dc320829d0c86 0x2ec43ca858b0c1a))) (q (q (w 0x284257869309da 0x16040c88060805b 0x1fc100826700de 0x18940ba86390c8e) (w 0x190414e86430c1a 0xba445180970142 0x5940ac84dd09be 0x1a4c034802d02be)) (q (w 0x12bc08284af0262 0x4ea016c18d00a2 0x11435c80170022 0x440048704806b) (w 0xd2004c11b01a2 0x1294063402d805a 0xa4c196805a806b 0xcc452d83e906b6)))))) (q (q (q (q (q (w 0xe6139853d06da 0x6ac10e82710fb5 0x25c10e8196807f 0x1aaa01fc03f013a) (w 0x114023c6b90022 0x2c2415b403f807e 0x87c26f8b4d1762 0x5f421d84af0366)) (q (w 0x114016803f008e 0x64c0c78058805b 0x48c07e86ae807f 0x3dc262803f0222) (w 0xfe0d1877f0f5a 0x17a436680bb0051 0xc40658bf51082 0x2e444f883d021e))) (q (q (w 0x1140cb82210c1e 0xfc04b809d012a 0xa601686b30d62 0x3041e488e30d55) (w 0xfa014c6b10052 0x1ac4359802915ae 0x1bf2014c6b7005a 0x231201fc6d30eba)) (q (w 0xfc028c8e3141e 0x1b440a586fa80b7 0xc7c05981230146 0x664395881701ae) (w 0xfe01f81a300b6 0x1c0c36c8bb5035d 0x1acc01480d1007e 0x4435c4029805a)))) (q (q (q (w 0x1140148046805b 0x8d40ec80448053 0x8b2014c029007f 0xcec19e839f0802) (w 0xb741ef88491162 0x186354805b8142 0x1a6028804508e2 0xb8402d88e30dd1)) (q (w 0x1a4345839302e2 0x11400884d308e2 0x12ec42085e880d3 0x88c066810f012a) (w 0x2b40d18743107a 0x35c365406f922e 0x28c357407f8302 0x205c18f80b30246))) (q (q (w 0x1fc0d186a90e56 0xa92037c6b300de 0x238c1fc83f30096 0x13e420089408097) (w 0x1c3419d833d0726 0x48c05183df1092 0x1cac40b831f0166 0x68c02586e90142)) (q (w 0x1ac4014806900de 0x4b40f880d280d3 0x4dc311406980d2 0x13e418b832906ca) (w 0xf7c064833b015a 0x664050872b05ba 0x9cc29e81a300a2 0x1b42037c04508e2))))) (q (q (q (q (w 0x30608c80bb8296 0xa1c346803513b5 0xcec19e84f9072e 0x205c0f780c10866) (w 0x66403f80a10e56 0x1bc359889300a2 0x2bbc0568768806b 0xfb419d804f062e)) (q (w 0xedc52d80a1048e 0xdb400683310332 0xd613980350e06 0x175c08783c90f45) (w 0x9cc01a821d0fb6 0xb401486b100d2 0x1ada014c6ab008a 0xa602280290692))) (q (q (w 0x1ac40a1804b15ad 0x26c35540298052 0x1adc02280290272 0xb8c1fc80e28053) (w 0x31a01ac393134e 0x129c3a3801d026a 0x1ae400ec1a30e66 0x146022846f0022)) (q (w 0x1eb402c80cd02c1 0x6dc06940698346 0x3e407e806902da 0x11b421088f3041e) (w 0x1abc02281a30ece 0x1acc01186b90666 0xa4022801100a2 0x114237801c80a3)))) (q (q (q (w 0x28c4b188f8803b 0xfdc22785030d5e 0x153454c8245123a 0x16406681ef018e) (w 0x2b5c56c86a70286 0xa40d187670d52 0xa4028801d0d66 0x1aac02280110d72)) (q (w 0x5ca00ec045047a 0x28a40c1823b03e2 0x212435c8051843a 0xa4022801101d6) (w 0x21240284059803a 0x7600e802901d6 0x26340fb81f102d9 0x85c0b640518346))) (q (q (w 0x90411d87c9027a 0x263407580b100a2 0x4ec02240518346 0x1a400b82da80d3) (w 0x760228059003a 0x8c42e780a30df5 0xf6444981250cc2 0x35435989811382)) (q (w 0x2bc25384b103b6 0xc7c0638bef0166 0x50c3b381ef01ee 0xd340d1872b102e) (w 0x16604281990142 0x34401980650291 0x11402c80698d7e 0x164004815480b3))))))) (q (q (q (q (q (q (w 0x260228069069a 0x1b7a02cc35f0df5 0x3437540698822 0x22037c0110e0a) (w 0x1adc014801d007e 0x1ac402586aa8013 0x1dac26a87d8803b 0x191c324839b1556)) (q (w 0x40432780030a06 0x42c099812b0bf2 0x1dfc0d187a70ee2 0xa62a282870f5a) (w 0x26444f80311079 0x1eb408587710172 0x2a3c0a78af6807f 0xa433e803f0006))) (q (q (w 0x1dc4085860b0266 0xa1c3d681a30f4e 0x245c36240298a8a 0x2b42398ac909a6) (w 0xa432b80c9151e 0x1e9c199810b007e 0x151414387ad0346 0x1143bf80f70012)) (q (w 0xa4095805a8097 0x151414387ad0f4e 0xa63d38029019e 0xa4547806108e5) (w 0x12c085803f0cae 0x15140d187ad050e 0x2b5a014c0090f4e 0x244014801d803a)))) (q (q (q (w 0x18a412280b88053 0x11401480468097 0x282c05b802680b7 0xa402d81a31296) (w 0x5c37540278012 0x25c00f88b48053 0x7e44a58849042e 0x9c07582110fde)) (q (w 0x26200fc00900b6 0x108454788f300aa 0x1142378088804f 0x1d9c236802680b7) (w 0x9e022807b0346 0x17402b8313023d 0x8c36586950336 0x1acc06780270d5e))) (q (q (w 0x16c07b80e501d2 0x184c3bf85dd05f2 0x5b42ea860f0c2a 0x1ec0d187670892) (w 0x7c022804702ce 0x9e00f80510012 0x15141e8840701b1 0xe8c3ff873480af)) (q (w 0x98403883cf0802 0x4540d180c9025e 0x15c05b883d0226 0x16e1d1863080af) (w 0x2400f8057004d 0xfa00fc01f00a2 0x9e0a68545050e 0x1be201fc8490012))))) (q (q (q (q (w 0x1bc01486ed00f2 0x1c1401c86f880a3 0x5540288333002e 0x7c01f805781e2) (w 0xd4357403f808a 0x1f5c10a86b10d56 0x3243018117015a 0x9c547860f0002)) (q (w 0x15142be81a3050e 0x11402b8771029a 0x7c00484d301ca 0xb443b54035807e) (w 0x2b841638073059e 0x3bc0c3814f01b6 0x194c2f986170a06 0xc00a801b0d06))) (q (q (w 0x184c30785d50266 0xa1c0138a8f0c2a 0x15140d187ad0efe 0x11402b8771029a) (w 0x7c004803f006a 0x2e00582d88007 0xa00ac75d0d95 0xe441344003803a)) (q (w 0x32431d81c908b6 0x1d9c04982b10002 0xf0423b8a150346 0x11c022846f094e) (w 0x13c21a401b808a 0x1bec5478099113e 0x68c36780410336 0x1dfc07b87710c1e)))) (q (q (q (w 0x560068014803b 0x540d187670039 0x1ab200ec14d0afa 0xe5c17c80e50156) (w 0x68c3b380db0c1e 0x1aac00e8771029a 0x1c1200ec01b0d66 0x7400881550eba)) (q (w 0x11400d86b30d56 0x1aac00680588037 0x129c1e0847715ae 0x11bc004801f0036) (w 0x55200ec0450006 0x54c0b6402780a2 0x1a402c818b0386 0x7435986ab002a))) (q (q (w 0x112400d80a1004e 0x7c00480450006 0xe5c0d886ae8007 0x11c406587d901ca) (w 0xf5c041803108fe 0xb9441e80b90792 0x88435487550b06 0x214450580b7050e)) (q (w 0x28435680450a8a 0x7c001894b013a 0x19742fd40158012 0x1f242b1810108fa) (w 0xe0427c885100ee 0x2b141f0807114ca 0x282c05b883d02be 0x27405080150346)))))) (q (q (q (q (q (w 0x7c001894b012e 0x40c35340158012 0xc406580e50d5a 0x88c354883d1682) (w 0x282c05b807b0442 0x3ba00dc94b0142 0x17d402f818700e6 0x196c32f85e30c36)) (q (w 0x23415982c5074e 0x23c03b804b0ac6 0x32c1c084f906b2 0xdc0388a65007a) (w 0x20f40af8ac50062 0x68c50580b70036 0x27404b80150d66 0x7c004894b0142))) (q (q (w 0x32407a40158006 0xb2c569807b0442 0x15140d18a0b016e 0x53403b87ac8037) (w 0xe9c14b808c803b 0x5d4313865f044a 0x55c00e80a10fd2 0x20f408a811300e2)) (q (w 0x282c05b82cb0192 0xc00a801b0346 0x1b32001c01f0012 0x299200ac6d30072) (w 0x124562885109f2 0xaaa00dc21b0346 0x67c31a81570952 0x6c23782cb02da)))) (q (q (q (w 0x20f406481c7012e 0x21543f282170436 0x68c4538a0b016e 0x171a00dc04503f2) (w 0x25dc1f782a50762 0x1dd435980230d72 0xcc014855d012a 0x434359401d808a)) (q (w 0x7411b83970d72 0x1ab402280330052 0xc00f801b1456 0x34355401b8012) (w 0x1ab400d80a10d52 0x2400187e5003e 0x171c4bb89d28007 0x73c00740098046))) (q (q (w 0x95c4af83f91422 0x17a41a383b51082 0x6e294832506d2 0x1cb2005c36d0015) (w 0xd7200ec78f06a2 0x6a00fc3a5073a 0x1cdc101401b941e 0xc10e838504de)) (q (w 0xc61a6813a804f 0x941b48bd90f25 0xc083832504aa 0x1c4405683c6804b) (w 0x1aca01ac4a7043a 0x2c2410387d5004e 0xde10e80eb04de 0x136a01fc373148d))))) (q (q (q (q (w 0xbec25284551356 0x26a434b8ba700ba 0x1bcc23780370df2 0xbd4104403780ca) (w 0x107c01f86ed006e 0x126424b85130a2e 0x2f64564836308ea 0x10a4011825513da)) (q (w 0x19401281070666 0x204201bc0030d6e 0x41c5e0403f8006 0xdc35a40418006) (w 0xc0434037807e 0x8c01286f2808b 0x27b423a83c08093 0xc0838037094e))) (q (q (w 0x960128ac88097 0x12408384290096 0x11bc012404b8006 0x12408384290096) (w 0x2c22012c0470006 0x3ac11c891d0152 0x49a024c545043a 0x1aca025c0b70252)) (q (w 0xc17a40238046 0x19042078756809f 0x1c1908357054e 0x19c06580131086) (w 0x4bc07589c716be 0xdc3538003016e 0x8c012804f0666 0xfc35a80450d5a)))) (q (q (q (w 0x10c02687d88047 0x2be437540258006 0x2f240704037802e 0x5c01b803b0896) (w 0xee01186a8806f 0x45c02984a70311 0x180c2e8861d02d6 0x243c4a9895114de)) (q (w 0x78406a87471532 0x4fc1d0839f0406 0x18740c440438006 0x1b45d787971142) (w 0x102420683d30492 0x232409f80b30086 0x22cc1d9823b115e 0x10e075821d0fa2))) (q (q (w 0x8c01b803b008e 0x11600182fe806f 0xde01f86b5006e 0x3fa026c003014d) (w 0xc12940518006 0x15e001820280a7 0xa3a003c003000d 0xc46a40598006)) (q (w 0x186001873880bf 0x41a031c00300c5 0x7ec18a40038006 0x12dc392877303e6) (w 0x1a601b86ac80cf 0x104118806317a9 0xc18786b70b72 0x152c1bf85888083)))))))) (q (q (q (q (q (q (w 0x106020806880c7 0x8c354801f0049 0xc1a6821d006e 0x374045401f8082) (w 0x16b45e989bf023a 0xb438f83e70a76 0xc03482c1003e 0x8c01f81408007)) (q (w 0xe02280690006 0x7e1cb8b9b0839 0x1c5a001c0030d65 0x11bc01a4025807e) (w 0x114016c36d0d62 0xfc35a800300d2 0x17c40408a268083 0xa740d481f3097a))) (q (q (w 0x2c02040458f12 0x1a42be800309a6 0x1a4017803a8007 0xe01f86b50006) (w 0x11a005c0290dcd 0x1c12014c6b50006 0x1c02017c0170066 0xa41a6802f0282)) (q (w 0x8c001800b006e 0x1ddc0074003807e 0x1ada011c05906d2 0x231401140298092) (w 0x6e00d8a0f009a 0x6431f40238052 0x192430b85e70bb2 0x6607583230ca2)))) (q (q (q (w 0x572011c0230d51 0x276421081170cfe 0x1d1c06a890f0032 0x4fc02b854d1532) (w 0x22bc46487950166 0x12458483b30476 0x3ac01186ef043a 0x6635686a70006)) (q (w 0x245c34280350d61 0x8e00184d306d2 0x2fc05e8059001d 0x2c5c137400f8046) (w 0x3c00c4023804e 0x2d7c011400f8d6a 0x8e10e80eb040e 0x3e00c800f0dce))) (q (q (w 0x6400780230de9 0x1ab2007c6a70d5a 0x13c353800f0086 0x2be40bb400f807e) (w 0x1b5a00cca17069a 0x12c00c402395f2 0x6601f800f0046 0x8e36b80650db1)) (q (w 0x3a00cc04f0031 0x294007802315f2 0x1c32013c00f069a 0xa6001870b02a2) (w 0x2c5427e8b0700c1 0x11dc238872506aa 0x283405b86d10dae 0x9c00c800f07a2))))) (q (q (q (q (w 0x3e027803f0006 0x1c4445b8b730399 0x1ab200cc0b7043a 0xac4e7400f801e) (w 0x37c2dc836d061e 0xc35740278006 0x1404554837c8057 0x8fc3d981d10186)) (q (w 0x3c1ff88c902c6 0x2d9c3bd82cd043a 0x14c500402f8a8a 0xfa401386b6806b) (w 0x5ec1934037801e 0x18c210809f11b2 0x114033837d0636 0x3c1ff802f1312))) (q (q (w 0x8e43b98725059a 0x87401588af0a8a 0x10600686a88077 0xef201dc00f0076) (w 0xd7414d898b03e6 0x1dcc4c4802f0472 0x874015800f07fe 0xec23680410a8a)) (q (w 0xbe015800f006e 0xfa43ae80270db1 0x1f62013c00f005e 0x170400f819b125a) (w 0xdb4353800f07fe 0xbc013800f061e 0xffc0068198803f 0x1acc00f86aa801b)))) (q (q (q (w 0x9e01f86f4803f 0x3c01a801f0d69 0xbc00f8026805f 0x9c00f8024804f) (w 0x114c4198138803f 0x87455c81d115fa 0x7a012c34d016e 0x7c012802b0032)) (q (w 0x8a00cc04f0d4e 0x7e0198149009e 0x6601f80190d69 0x3c00c80390059) (w 0x8e355803f0d6a 0x1c32012c2c30211 0x5e2013c0030176 0xffc3c785870592))) (q (q (w 0xb600c84a7001e 0x614006816f00d5 0x1d92006c60b0c32 0x129c0a2800d004a) (w 0x11ac21084ab118e 0x8c0138019110e 0x199c01681c9001e 0x108425587470c26)) (q (w 0x11ac43088c7110e 0x129c0078023004e 0x8c00a400d8032 0x17dc0284015801e) (w 0xe438940258baa 0x340a280150296 0x8c090800f0046 0x1b42006c03f001e)))))) (q (q (q (q (w 0x6423784a70856 0x34011804f0006 0x1ac401c800e801b 0xfc36b400d801a) (w 0x3600686a10046 0x34011804f0d99 0x1c4410e801c801b 0x642538471001a)) (q (w 0xd34014800f003e 0x6200ac53f001a 0x3ea00ec00d159e 0x6a45a08ac51636) (w 0x74401e84af09fe 0x2bf41728711144e 0x744568015016e 0xd34014801908e2))) (q (q (w 0x7c10e853f001a 0x5629f800d001e 0x9427f800111fd 0x2af41578903086e) (w 0x1c940f981fb095e 0x11c43ec8b150ee6 0x2c5c2a2800d08ee 0x610e80150032)) (q (w 0x3400087f70e0d 0x87400a8019162e 0xabc0a340018006 0xcc1ff80b500be) (w 0x15145e28ae3001e 0x11c4006801508ee 0x2dc17281df0032 0x6423b8b150002)))) (q (q (q (w 0x1ad4015800d002a 0xfbc0044001807e 0x46c00d86aa8007 0x11a004c0310002) (w 0x2c50b800d8002 0x2635a80010012 0x5fa007c00d0d69 0xe6c02d8789081e)) (q (w 0x10244778b4a802b 0x23d447d895b002a 0x3b4236842110d2 0x177c02d8570802b) (w 0x4c00a80550bc2 0x3ac47d88f50196 0x11b42a780b70842 0x151c2338adc802b))) (q (q (w 0x7ec40186350ace 0x6623b8b63004a 0x435c80030d65 0x12ac01080188007) (w 0x11dc46889bd0456 0xc236807d0842 0x2c2ae80150d5a 0xac004846d00fa)) (w 0xe35a8001001e 0xd62000c0010d71 0xc1c1e48af300ea 0x9816e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,254),(1,16643842113),(2,4612194981266212790289),(3,378313914779222020),(4,140203907670103),(6,991318),(8,17114521721),(9,2147663877),(11,17114497145),(31,249),(39,193),(115,123709555245201),(157,117662039375993),(202,119861063303365),(224,8302021240249244057760),(309,459410047710519335),(427,47834259382294),(984,47834393460768),(1057,5838544903),(1082,1040450275071107208),(1251,53330676203540),(1354,5839044627),(1363,5838782483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x2a54553835704d5 0x1ec442180070642 0x3ac4e380cb0026 0x7040ca4007816e) (w 0xc4443a80f301ce 0x4ec002868f00ba 0x1c35986ad06e6 0xccc00886b10012)) (w 0x40068003002e 0x13c353803f0d6a 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h20 h27 h28 h44 h58 h59 h64 h78 h79 h92 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u84 := (R (R (R Z3943 u14 14) u20 20) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1524 u14 14),Z2439,Z3500⟩,⟨(R u1 Z417 1),(R u100 Z1845 100),Z2770,Z3823⟩,⟨(R (R Z906 u17 17) u20 20),Z2045,(R u57 Z2928 57),Z4138⟩,⟨Z1197,(R u37 Z2281 37),Z3227,Z1197⟩⟩,⟨⟨(R u1 Z45 1),(R u27 Z1566 27),(R u57 Z2490 57),Z3601⟩,⟨(R u12 Z475 12),(R u101 Z1891 101),(R Z2803 u117 117),Z3915⟩,⟨(R u92 (R u84 Z1017 84) 92),(R u57 Z2080 57),(R u121 Z2974 121),Z4167⟩,⟨Z1235,Z2341,Z3292,Z1235⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2589 u116 116),Z3663⟩,⟨(R (R Z562 u76 76) u91 91),(R u101 Z1939 101),Z2841,Z4042⟩,⟨(R u21 Z1080 21),Z2164,(R Z3099 u116 116),(R u21 Z1080 21)⟩,⟨(R u92 Z1326 92),(R Z2378 u78 78),Z3310,(R u92 Z1326 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1782,(R Z2642 u116 116),Z3752⟩,⟨(R u79 Z773 79),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184),Z4116⟩,⟨(R u21 Z1141 21),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩,⟨(R u21 Z1456 21),Z2411,Z3359,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1539,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u65 Z440 65),(R u100 Z1857 100),(R Z2778 u53 53),Z3868⟩,⟨(R u84 Z925 84),(R u100 Z2050 100),(R u121 Z2932 121),Z4144⟩,⟨(R Z1205 u20 20),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),Z1583,Z2541,Z3610⟩,⟨Z505,(R u37 Z1906 37),Z2812,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u92 (R u84 Z1029 84) 92),(R u121 Z2100 121),(R u121 Z2978 121),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2352 u14 14),Z3296,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1729,Z2594,Z3670⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 Z1969 37),Z2851,Z4049⟩,⟨(R u85 Z1104 85),Z2168,(R u57 Z3112 57),(R u85 Z1104 85)⟩,⟨(R u27 Z1358 27),Z2382,Z3316,(R u27 Z1358 27)⟩⟩,⟨⟨Z367,(R (R Z1787 u33 33) u36 36),Z2646,Z3756⟩,⟨(R u12 Z795 12),Z2019,Z2901,Z4122⟩,⟨(R Z1154 u151 151),(R u100 Z2251 100),Z3193,(R Z1154 u151 151)⟩,⟨(R u85 Z1475 85),(R u79 Z2415 79),Z3417,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨Z35,(R Z1549 u78 78),Z2477,Z3522⟩,⟨(R u65 Z449 65),(R (R u100 Z1868 100) u116 116),Z2793,Z3901⟩,⟨(R u27 Z953 27),(R u100 Z2055 100),(R u121 Z2937 121),Z4150⟩,⟨Z1218,(R u101 Z2316 101),Z3245,Z1218⟩⟩,⟨⟨(R u1 Z91 1),(R u79 Z1595 79),Z2553,Z3632⟩,⟨(R u12 Z516 12),(R u37 Z1911 37),Z2823,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1050 21),(R Z2112 u97 97),(R u121 Z2982 121),(R u21 Z1050 21)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2356,Z3300,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u12 Z146 12),(R u100 Z1749 100),Z2610,Z3701⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1974 37),(R Z2858 u117 117),Z4071⟩,⟨(R u85 Z1111 85),Z2188,(R u121 Z3132 121),(R u85 Z1111 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2388,Z3321,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z375 u136 136),(R u100 Z1798 100),Z2658,Z3774⟩,⟨(R u79 Z811 79),Z2026,Z2909,Z4126⟩,⟨(R u85 Z1168 85),(R u100 Z2257 100),Z3205,(R u85 Z1168 85)⟩,⟨Z1501,Z2420,Z3449,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1557,Z2485,Z3546⟩,⟨(R u12 Z463 12),(R u37 Z1875 37),Z2797,Z3909⟩,⟨(R u84 Z969 84),(R u57 Z2067 57),(R u121 Z2943 121),Z4163⟩,⟨(R u84 Z1225 84),Z2330,Z3261,(R u84 Z1225 84)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R u27 Z528 27),(R u101 Z1933 101),Z2837,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121),(R u85 Z1066 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3304,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u100 Z1754 100),(R (R Z2618 u59 59) u179 179),Z3742⟩,⟨(R u79 Z660 79),(R u101 Z1987 101),Z2875,Z4077⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121),(R u21 Z1131 21)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),(R Z2404 u15 15),Z3327,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨Z399,Z1808,Z2765,Z3816⟩,⟨Z901,(R Z2034 u36 36),(R u57 Z2924 57),Z4132⟩,⟨Z1182,(R u100 Z2266 100),Z3209,Z1182⟩,⟨Z1513,(R u79 Z2426 79),Z3491,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1525 u14 14),Z2444,Z3501⟩,⟨(R Z429 u137 137),(R u100 Z1846 100),Z2771,Z3825⟩,⟨(R u84 Z921 84),Z2047,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨Z1202,(R u37 Z2284 37),Z3231,Z1202⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1571 27),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3602⟩,⟨Z479,(R u101 Z1895 101),(R Z2804 u117 117),Z3916⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z2086 u33 33),(R u121 Z2975 121),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2343,Z3293,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1633 92),(R Z2590 u116 116),Z3665⟩,⟨(R u12 Z566 12),(R u37 Z1959 37),Z2842,Z4043⟩,⟨(R u21 Z1081 21),Z2165,Z3105,(R u21 Z1081 21)⟩,⟨(R u92 Z1328 92),(R Z2379 u78 78),Z3312,(R u92 Z1328 92)⟩⟩,⟨⟨(R u79 Z331 79),Z1783,(R Z2643 u116 116),Z3753⟩,⟨(R u79 Z775 79),(R u101 Z2000 101),Z2887,Z4117⟩,⟨(R u21 Z1142 21),Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩,⟨(R u21 Z1461 21),(R u79 Z2412 79),Z3376,(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1541,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3517⟩,⟨(R u65 Z441 65),(R (R u100 Z1865 100) u116 116),Z2790,Z3871⟩,⟨Z927,Z2051,(R u121 Z2933 121),Z4145⟩,⟨(R u84 Z1214 84),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u84 Z1214 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u79 Z1587 79),Z2547,Z3611⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 Z1907 37),Z2813,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u121 Z2102 121),(R u121 Z2979 121),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2353 u14 14),Z3297,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u65 Z129 65),Z1732,Z2600,Z3694⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1970 37),(R Z2853 u117 117),Z4068⟩,⟨(R u85 Z1106 85),Z2169,(R u57 Z3117 57),(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2383,Z3317,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z370,(R (R Z1788 u33 33) u36 36),Z2648,Z3757⟩,⟨(R u12 Z796 12),Z2020,(R Z2906 u116 116),Z4123⟩,⟨(R u85 Z1156 85),Z2252,Z3199,(R u85 Z1156 85)⟩,⟨(R u85 Z1484 85),Z2416,Z3441,(R u85 Z1484 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1552 u78 78),Z2482,Z3524⟩,⟨(R u65 Z450 65),(R (R u100 Z1869 100) u116 116),Z2794,Z3903⟩,⟨(R u27 Z954 27),(R u100 Z2056 100),(R u121 Z2939 121),Z4152⟩,⟨(R u84 Z1221 84),(R u101 Z2320 101),Z3258,(R u84 Z1221 84)⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1599 79),Z2557,Z3635⟩,⟨(R u27 (R u12 Z520 12) 27),(R u37 Z1913 37),Z2824,(R (R Z3957 u14 14) u78 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2117,(R u121 Z3026 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1288,Z2358,Z3301,Z1288⟩⟩,⟨⟨(R u12 Z152 12),(R u100 Z1750 100),Z2613,Z3703⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1983 u167 167),Z2859,Z4072⟩,⟨Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121),Z1128⟩,⟨(R u92 (R u84 Z1431 84) 92),Z2390,Z3322,(R u92 (R u84 Z1431 84) 92)⟩⟩,⟨⟨(R Z376 u136 136),(R u100 Z1799 100),(R (R Z2670 u20 20) u36 36),Z3794⟩,⟨(R u79 Z812 79),Z2027,(R Z2910 u116 116),Z4129⟩,⟨(R u85 Z1170 85),(R u100 Z2260 100),Z3206,(R u85 Z1170 85)⟩,⟨Z1504,(R u79 Z2421 79),Z3473,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u27 Z1558 27),Z2486,Z3548⟩,⟨Z469,(R u37 Z1879 37),Z2799,Z3910⟩,⟨(R u84 Z972 84),(R u57 Z2070 57),(R u121 Z2944 121),Z4164⟩,⟨(R u84 Z1226 84),Z2332,Z3262,(R u84 Z1226 84)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3649⟩,⟨(R u27 Z532 27),(R u101 Z1934 101),Z2838,Z4035⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3305,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1758,(R (R Z2619 u59 59) u179 179),Z3746⟩,⟨(R u79 Z751 79),(R u101 Z1995 101),(R (R Z2880 u64 64) u184 184),Z4078⟩,⟨(R u21 Z1132 21),Z2217,(R u121 Z3150 121),(R u21 Z1132 21)⟩,⟨Z1447,(R Z2406 u15 15),Z3328,Z1447⟩⟩,⟨⟨Z404,Z1810,Z2766,Z3817⟩,⟨Z902,(R u100 Z2042 100),(R u57 Z2925 57),Z4133⟩,⟨Z1190,(R Z2272 u76 76),Z3210,Z1190⟩,⟨Z1515,(R u79 Z2427 79),Z3495,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1530,Z2450,Z3503⟩,⟨(R u65 Z434 65),(R u100 Z1848 100),(R Z2776 u53 53),Z3854⟩,⟨(R u84 Z922 84),(R u100 Z2048 100),(R u121 Z2930 121),Z4140⟩,⟨(R Z1203 u20 20),(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1577 u15 15),(R u121 Z2516 121),Z3603⟩,⟨(R Z484 u14 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R u121 Z2093 121),(R u121 Z2976 121),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u57 Z1242 57),Z2346,Z3294,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z117 65),Z1656,(R Z2591 u116 116),Z3666⟩,⟨(R u12 Z576 12),(R u37 Z1960 37),Z2849,Z4046⟩,⟨(R u21 Z1083 21),Z2166,(R u57 Z3106 57),(R u21 Z1083 21)⟩,⟨Z1339,(R Z2380 u78 78),Z3314,Z1339⟩⟩,⟨⟨(R u79 Z334 79),Z1785,(R Z2644 u116 116),Z3754⟩,⟨Z777,Z2009,Z2893,Z4120⟩,⟨(R u21 Z1143 21),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1143 21)⟩,⟨(R u21 Z1462 21),Z2413,Z3378,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1544,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩,⟨(R u65 Z443 65),(R u100 Z1866 100),Z2791,Z3872⟩,⟨Z929,Z2053,(R u121 Z2935 121),Z4146⟩,⟨(R u84 Z1215 84),(R u101 Z2310 101),Z3239,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z89 1),Z1588,Z2548,Z3612⟩,⟨Z512,(R u37 Z1908 37),Z2814,(R (R Z3952 u14 14) u78 78)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u121 Z2106 121),(R u121 Z2980 121),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u121 Z1271 121),(R Z2354 u14 14),Z3298,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1734 u33 33) u36 36),Z2604,Z3696⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1972 37),(R Z2855 u117 117),Z4069⟩,⟨(R u85 Z1107 85),Z2170,(R u57 Z3118 57),(R u85 Z1107 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2385,Z3318,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z372,(R u100 Z1796 100),Z2649,Z3767⟩,⟨Z797,Z2021,(R Z2907 u116 116),Z4124⟩,⟨(R u85 Z1157 85),(R u100 Z2254 100),Z3200,(R u85 Z1157 85)⟩,⟨(R u85 Z1490 85),(R u79 Z2417 79),Z3445,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1553,Z2483,Z3525⟩,⟨Z459,(R (R u100 Z1870 100) u116 116),Z2795,Z3907⟩,⟨(R u27 Z956 27),Z2061,(R u121 Z2940 121),Z4153⟩,⟨Z1223,Z2325,Z3259,Z1223⟩⟩,⟨⟨(R u1 Z99 1),Z1606,Z2560,Z3639⟩,⟨(R u12 Z521 12),(R Z1931 u166 166),(R Z2829 u53 53),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),Z2135,(R u121 Z3027 121),(R u85 Z1060 85)⟩,⟨Z1296,Z2361,Z3302,Z1296⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u100 Z1752 100),(R (R Z2615 u59 59) u179 179),Z3704⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1985 101),Z2862,Z4075⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121),Z1129⟩,⟨(R u92 (R u84 Z1435 84) 92),Z2394,Z3323,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨Z383,(R u100 Z1800 100),Z2753,Z3795⟩,⟨(R u79 Z813 79),Z2031,(R Z2911 u116 116),Z4130⟩,⟨(R u85 Z1171 85),Z2261,Z3207,(R u85 Z1171 85)⟩,⟨Z1507,(R u79 Z2424 79),Z3475,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u27 Z1560 27),Z2487,Z3550⟩,⟨(R u12 Z473 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2800 u117 117),Z3911⟩,⟨Z981,(R u57 Z2074 57),(R u121 Z2945 121),Z4165⟩,⟨(R u84 Z1227 84),Z2335,Z3263,(R u84 Z1227 84)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1630 u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨(R u79 Z551 79),(R u101 Z1936 101),Z2839,Z4039⟩,⟨(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121),(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3306,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z1763 u97 97),Z2639,Z3747⟩,⟨(R u79 Z756 79),(R u101 Z1996 101),(R (R Z2881 u64 64) u184 184),Z4114⟩,⟨(R u21 Z1133 21),Z2218,Z3158,(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R Z2408 u15 15),Z3351,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z414 1),Z1811,Z2767,Z3820⟩,⟨Z903,(R u100 Z2043 100),(R u57 Z2926 57),Z4134⟩,⟨Z1191,Z2276,Z3211,Z1191⟩,⟨Z1518,(R u79 Z2428 79),Z3496,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u65 Z437 65),(R u100 Z1851 100),(R Z2777 u53 53),Z3866⟩,⟨(R u84 Z924 84),(R u100 Z2049 100),(R u121 Z2931 121),Z4141⟩,⟨(R Z1204 u20 20),(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1204 u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u79 Z1582 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3608⟩,⟨Z495,Z1905,Z2811,(R (R Z3946 u14 14) u78 78)⟩,⟨(R u84 Z1027 84),(R u121 Z2096 121),(R u121 Z2977 121),(R u84 Z1027 84)⟩,⟨(R u57 Z1245 57),(R Z2351 u14 14),Z3295,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1712,(R Z2593 u116 116),Z3668⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u37 Z1961 37),Z2850,Z4048⟩,⟨(R u21 Z1085 21),Z2167,(R u57 Z3111 57),(R u21 Z1085 21)⟩,⟨(R u27 Z1352 27),(R Z2381 u78 78),Z3315,(R u27 Z1352 27)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1786 u33 33) u36 36),(R Z2645 u116 116),Z3755⟩,⟨(R u12 Z794 12),Z2011,Z2899,Z4121⟩,⟨(R u21 Z1144 21),Z2250,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1144 21)⟩,⟨(R Z1470 u157 157),Z2414,Z3390,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1547 u78 78),Z2465,Z3521⟩,⟨(R u65 Z446 65),(R (R u100 Z1867 100) u116 116),Z2792,(R (R Z3896 u14 14) u78 78)⟩,⟨Z936,(R u100 Z2054 100),(R u121 Z2936 121),Z4147⟩,⟨Z1217,(R u101 Z2311 101),Z3242,Z1217⟩⟩,⟨⟨(R u1 Z90 1),(R u79 Z1589 79),Z2551,Z3613⟩,⟨(R u27 (R u12 Z515 12) 27),(R u37 Z1910 37),Z2815,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),(R u121 Z2109 121),(R u121 Z2981 121),(R u21 Z1046 21)⟩,⟨(R u121 Z1280 121),(R Z2355 u14 14),Z3299,(R u121 Z1280 121)⟩⟩,⟨⟨Z141,(R (R Z1735 u33 33) u36 36),Z2607,Z3697⟩,⟨Z618,(R u37 Z1973 37),(R Z2856 u117 117),Z4070⟩,⟨(R u85 Z1109 85),Z2181,(R Z3129 u53 53),(R u85 Z1109 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2387,Z3319,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z373,(R u100 Z1797 100),Z2652,Z3769⟩,⟨(R (R Z801 u14 14) u15 15),Z2025,(R Z2908 u116 116),Z4125⟩,⟨(R u85 Z1159 85),Z2255,Z3204,(R u85 Z1159 85)⟩,⟨Z1500,(R u79 Z2418 79),Z3447,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u27 Z1554 27),Z2484,Z3545⟩,⟨(R u12 Z462 12),(R u37 Z1873 37),Z2796,Z3908⟩,⟨(R (R Z959 u17 17) u20 20),Z2064,(R u121 Z2942 121),Z4162⟩,⟨Z1224,Z2329,Z3260,Z1224⟩⟩,⟨⟨(R u1 Z100 1),Z1609,(R (R Z2562 u58 58) u178 178),Z3641⟩,⟨(R u27 (R u12 Z522 12) 27),(R u101 Z1932 101),(R Z2830 u53 53),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3028 121),(R u85 Z1062 85)⟩,⟨Z1305,Z2366,Z3303,Z1305⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1753 100),(R (R Z2616 u59 59) u179 179),Z3706⟩,⟨(R u79 Z657 79),(R u101 Z1986 101),Z2863,Z4076⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121),(R u21 Z1130 21)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z2399,Z3325,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨Z394,(R u100 Z1801 100),Z2764,Z3800⟩,⟨Z883,(R Z2033 u36 36),(R u57 Z2923 57),Z4131⟩,⟨Z1180,(R u100 Z2263 100),Z3208,Z1180⟩,⟨Z1511,Z2425,Z3488,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1562,Z2488,Z3598⟩,⟨(R u12 Z474 12),(R u101 Z1889 101),(R Z2802 u117 117),Z3914⟩,⟨(R (R Z988 u81 81) u91 91),(R u57 Z2076 57),(R u121 Z2973 121),Z4166⟩,⟨Z1228,Z2340,Z3291,Z1228⟩⟩,⟨⟨(R Z113 u131 131),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2588 u116 116),Z3661⟩,⟨(R u79 Z556 79),(R u101 Z1937 101),Z2840,Z4041⟩,⟨(R u21 Z1078 21),Z2161,Z3052,(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3307,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1765,(R Z2641 u116 116),Z3749⟩,⟨(R u79 Z772 79),(R u101 Z1997 101),(R (R Z2884 u64 64) u184 184),Z4115⟩,⟨(R u21 Z1140 21),Z2219,Z3178,(R u21 Z1140 21)⟩,⟨(R u21 Z1452 21),Z2409,Z3353,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z415 1),(R Z1817 u97 97),Z2768,Z3821⟩,⟨(R (R Z904 u17 17) u20 20),(R u100 Z2044 100),(R u57 Z2927 57),Z4137⟩,⟨Z1196,(R u37 Z2278 37),Z3226,Z1196⟩,⟨(R Z1521 u14 14),Z2435,Z3498,(R Z1521 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
