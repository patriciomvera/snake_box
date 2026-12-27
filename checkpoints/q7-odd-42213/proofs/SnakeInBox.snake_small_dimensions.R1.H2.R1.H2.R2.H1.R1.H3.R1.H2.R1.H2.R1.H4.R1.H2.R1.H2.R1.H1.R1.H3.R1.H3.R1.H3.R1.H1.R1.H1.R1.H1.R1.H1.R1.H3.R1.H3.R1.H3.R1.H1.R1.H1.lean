import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2722804 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 51132995510293) (lf 69826438225983)) (node (lf 1204243) (lf 34088551759894) (lf 69825498701915) (lf 3211569)) (node (lf 118209782145159) (lf 141300197744829) (lf 61029808136231) (lf 126455917625396)) (node (lf 55528894341157) (lf 6241755205) (lf 131407143362735) (lf 55528894341157))) (node (node (lf 11074084997) (lf 62126769446959) (lf 51682885648406) (lf 141304358969585)) (node (lf 5704425491) (lf 16845873339) (lf 15101321423) (lf 3293515)) (node (lf 7969714099905612644488) (lf 5167947781) (lf 66527500755045) (lf 125357211287616)) (node (lf 1324114368627269638) (lf 6376005711) (lf 9445818464107210014928) (lf 1324114368627269638))) (node (node (lf 11208302727) (lf 16174817457) (lf 123709622509721) (lf 3187075)) (node (lf 117108257235077) (lf 35738356244535) (lf 53332488618016) (lf 3244399)) (node (lf 6241624097) (lf 6912860231) (lf 16175145189) (lf 1753174)) (node (lf 127554490237064) (lf 1712209) (lf 2056419) (lf 127554490237064))) (node (node (lf 10268778629) (lf 33538661720085) (lf 14967087323) (lf 3178789)) (node (lf 10256777044238822162438) (lf 140200686117039) (lf 1876069) (lf 139647641436176)) (node (lf 6510092321) (lf 5436383241) (lf 62129856897103) (lf 139653412798566)) (node (lf 7315365933) (lf 1080987069898670284) (lf 16577650871) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 4058562945784431820814) (lf 50583239688212) (lf 69826371108926)) (node (lf 3025491222364862709779) (lf 1107989974220161190) (lf 69825364451415) (lf 3277119)) (node (lf 13745439023113) (lf 141300197728433) (lf 495453140528185382) (lf 116560447045686)) (node (lf 12148121765) (lf 14027432133) (lf 1144045712428351662) (lf 12148121765))) (node (node (lf 11074183301) (lf 11216124826914795126800) (lf 122610110881991) (lf 141304358904001)) (node (lf 5704458261) (lf 1548349) (lf 140202699579599) (lf 3211615)) (node (lf 972865490711117960) (lf 55531042086981) (lf 8121032807) (lf 139650862661696)) (node (lf 12282290311) (lf 5302181903) (lf 9445818463007429755056) (lf 12282290311))) (node (node (lf 13355901063) (lf 3959857203) (lf 136903762026649) (lf 3260675)) (node (lf 954846693886673028) (lf 69823350956079) (lf 141302345441441) (lf 3252619)) (node (lf 14966841505) (lf 56630687883271) (lf 1941613) (lf 131956428636256)) (node (lf 483373) (lf 6510223437) (lf 1859763) (lf 483373))) (node (node (lf 112161729912964) (lf 32988905898004) (lf 53332555817045) (lf 3162407)) (node (lf 10268893319) (lf 17114325179) (lf 486445941139456036) (lf 116558433779736)) (node (lf 53330676293649) (lf 57179973926920) (lf 69826438291535) (lf 2031736)) (node (lf 15906250925) (lf 5704933395) (lf 140754200477912) (lf 15906250925)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 990910679573217428) (lf 140204578824383)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 3342661)) (node (lf 17593863946248) (lf 1153027620231151792) (lf 9076870068535266394310) (lf 126456051843126)) (node (lf 15369412773) (lf 14832738501) (lf 508967238012370992) (lf 15369412773))) (node (node (lf 1105927) (lf 106114751783057) (lf 9076798002144061571222) (lf 141303956119745)) (node (lf 3556941829) (lf 35738221977645) (lf 9371954918371161194702) (lf 3342687)) (node (lf 14698111123) (lf 125908377247941) (lf 8121098345) (lf 131955623329876)) (node (lf 127005875298439) (lf 14027448519) (lf 811091) (lf 127005875298439))) (node (node (lf 1677795335) (lf 11289668611578937106450) (lf 1117012018962530456) (lf 3211529)) (node (lf 47830433718291) (lf 11732696719620923932718) (lf 9445746397716005126304) (lf 100065222246416)) (node (lf 999903581619536014) (lf 127008023044231) (lf 1639370194458083372) (lf 126459138850916)) (node (lf 12483674284) (lf 6510223377) (lf 16712130791) (lf 12483674284))) (node (node (lf 927837190414786694) (lf 846776247694688404) (lf 6510321749) (lf 3326247)) (node (lf 118207768879239) (lf 17114325167) (lf 1062977070778040516) (lf 126454038577176)) (node (lf 12953329809) (lf 181425459019852) (lf 13503584176538181550126) (lf 12953329809)) (node (lf 15906349229) (lf 12470404365078758055954) (lf 8523833403) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 16040452239) (lf 1761367) (lf 9445881521099733975230)) (node (lf 1677893651) (lf 8254906427) (lf 123710025162959) (lf 3162443)) (node (lf 119307280507017) (lf 1153027620096835744) (lf 9076870068535266164902) (lf 139650191573046)) (node (lf 1368103) (lf 14832738445) (lf 141303419363561) (lf 1368103))) (node (node (lf 2617434119) (lf 16174686381) (lf 123709622509781) (lf 1157564758855778496)) (node (lf 99516071190675) (lf 106115557187765) (lf 53332689952801) (lf 3178861)) (node (lf 6241624091) (lf 116561924366468) (lf 136905372803303) (lf 123159664394326)) (node (lf 15637717129) (lf 13893165199) (lf 2056439) (lf 15637717129))) (node (node (lf 9739988966106397196292) (lf 12550856883) (lf 6241869907) (lf 3227927)) (node (lf 47832446984211) (lf 106115691372719) (lf 6913040483) (lf 126453501706256)) (node (lf 4362346521) (lf 7047012421) (lf 130307497500845) (lf 139653278580836)) (node (lf 7315267629) (lf 123709085573265) (lf 17114783959) (lf 7315267629))) (node (node (lf 7674638247921714299016) (lf 34638307581975) (lf 123709890928845) (lf 3260715)) (node (lf 118209782145171) (lf 35738289143856) (lf 1062977070777794724) (lf 139648178307096)) (node (lf 123705863905425) (lf 1679437) (lf 140203907735759) (lf 123705863905425)) (node (lf 3288719399) (lf 14698602707) (lf 16846119099) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 50583239802948) (lf 69827176546398)) (node (lf 1543675923) (lf 100617327796375) (lf 53332690001999) (lf 3326257)) (node (lf 7896026202252887867526) (lf 141300197744817) (lf 495453140528414790) (lf 1474612)) (node (lf 55528894275589) (lf 7315497029) (lf 140203773255855) (lf 55528894275589))) (node (node (lf 13221568645) (lf 62126769446957) (lf 47834259308566) (lf 141304358969569)) (node (lf 46732801122323) (lf 16845889723) (lf 17114603743) (lf 3342667)) (node (lf 972865490711134356) (lf 6778691653) (lf 7047274597) (lf 126456722931776)) (node (lf 12282355879) (lf 7449747535) (lf 9445818464107210014896) (lf 12282355879))) (node (node (lf 13355786375) (lf 16174686353) (lf 136903762043033) (lf 3195139)) (node (lf 117110136316053) (lf 69823350956091) (lf 141302345474265) (lf 3260783)) (node (lf 6241624085) (lf 6912925767) (lf 16712016101) (lf 139652339056726)) (node (lf 127555161342088) (lf 6510223439) (lf 2056403) (lf 127555161342088))) (node (node (lf 10268844169) (lf 32988906012708) (lf 14832853147) (lf 3227941)) (node (lf 10268893331) (lf 17114341567) (lf 55531981545509) (lf 98966247473176)) (node (lf 35736342700049) (lf 7046995977) (lf 62129856897071) (lf 136355548954736)) (node (lf 11879686309) (lf 1728595) (lf 2039929) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 117112149942421) (lf 141304358985967)) (node (lf 10134659219) (lf 1107989974220161174) (lf 69825364418639) (lf 3350935)) (node (lf 18143619751945) (lf 141300197728417) (lf 128108608413863) (lf 117659958689846)) (node (lf 11611185285) (lf 14832771277) (lf 1974385) (lf 11611185285))) (node (node (lf 13221666949) (lf 12953460911) (lf 119311441649815) (lf 141304358772929)) (node (lf 29138736029701) (lf 35738222026805) (lf 14967038159) (lf 3277151)) (node (lf 1269787) (lf 46734412128261) (lf 66528037642341) (lf 123159530176596)) (node (lf 15503646887) (lf 7449862223) (lf 1007715) (lf 15503646887))) (node (node (lf 13356032135) (lf 3557187603) (lf 136904298930329) (lf 3293443)) (node (lf 954862087049461892) (lf 69823216705591) (lf 9445746397716005191888) (lf 3187075)) (node (lf 999887088542466190) (lf 12027736550504854511622) (lf 62129722662989) (lf 136354475212896)) (node (lf 163831125229612) (lf 7583965261) (lf 1728691) (lf 163831125229612))) (node (node (lf 9731956871) (lf 103366241173668) (lf 6510321755) (lf 3211559)) (node (lf 12282175639) (lf 12819292335) (lf 468429893160960036) (lf 117657945423896)) (node (lf 10805780625) (lf 57179973910536) (lf 69826438291503) (lf 139654620758136)) (node (lf 12684992677) (lf 6107619411) (lf 136905708339416) (lf 12684992677)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 972894631594852500) (lf 140203773386943)) (node (lf 14161240211) (lf 1531963) (lf 123710025195735) (lf 3162439)) (node (lf 17593863929864) (lf 1153027620231151776) (lf 9076870068535266394278) (lf 131953610063926)) (node (lf 15369281669) (lf 15906480325) (lf 508966138500743216) (lf 15369281669))) (node (node (lf 1543577607) (lf 132504104607919) (lf 9076770979996205891734) (lf 141303419248833)) (node (lf 5704425477) (lf 4362575925) (lf 1843297) (lf 3162467)) (node (lf 14698373275) (lf 117111747289221) (lf 132506789404901) (lf 136353669906516)) (node (lf 1035927981531652230) (lf 14966989007) (lf 811059) (lf 1035927981531652230))) (node (node (lf 13745036271621) (lf 12282405043) (lf 1117015867454570648) (lf 3244301)) (node (lf 30238247673863) (lf 106115691405495) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 999903581216882830) (lf 117661570228358) (lf 132507057823949) (lf 131956697071716)) (node (lf 1417261) (lf 7583965201) (lf 16712130775) (lf 1417261))) (node (node (lf 26940249612297) (lf 103366241058964) (lf 6510321741) (lf 3162411)) (node (lf 118209782161559) (lf 1581121) (lf 1062977070778040484) (lf 131951596797976)) (node (lf 15100813457) (lf 1695949) (lf 140203907735783) (lf 15100813457)) (node (lf 15906218125) (lf 14430150867) (lf 1702429936633724986) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 52232641470535) (lf 9445881521099197104318)) (node (lf 29138736029715) (lf 4501284810151336230938) (lf 140202833862871) (lf 3195211)) (node (lf 119307817394325) (lf 1613893) (lf 9076870067985174806694) (lf 116561118134336)) (node (lf 56628540203047) (lf 15906480269) (lf 141303419363505) (lf 56628540203047))) (node (node (lf 4764917767) (lf 106114751766673) (lf 136903762043093) (lf 1157564758318907584)) (node (lf 117108257235091) (lf 106115557138605) (lf 53332622934096) (lf 3309933)) (node (lf 4093911061) (lf 125358017388676) (lf 16175145191) (lf 125358687682646)) (node (lf 96768164659336) (lf 16040845519) (lf 2023651) (lf 96768164659336))) (node (node (lf 9731907719) (lf 12282388627) (lf 8255152219) (lf 3277079)) (node (lf 47832446984199) (lf 12953575607) (lf 194620404039779) (lf 131951059927056)) (node (lf 6509830169) (lf 4765294601) (lf 131957301805228) (lf 131956831289446)) (node (lf 4094009381) (lf 132505178595473) (lf 17114783927) (lf 4094009381))) (node (node (lf 7674638256168252850316) (lf 34088551858214) (lf 123160135155916) (lf 3309867)) (node (lf 12282159239) (lf 35738289143840) (lf 1892455) (lf 100067638165556)) (node (lf 123708011454617) (lf 5436448837) (lf 140203907735727) (lf 123708011454617)) (node (lf 4228259887) (lf 14430134419) (lf 2089087) (lf 4228259887))))) (node (node (node (node (lf 141838207991812) (lf 4228243471) (lf 50583239802900) (lf 69827176546366)) (node (lf 5570207763) (lf 105015642742935) (lf 69825498701911) (lf 3309875)) (node (lf 1253401) (lf 141300197744801) (lf 495453140528414758) (lf 139650057355316)) (node (lf 1315079681447600132) (lf 7315628109) (lf 1080995317645164718) (lf 1315079681447600132))) (node (node (lf 10000375941) (lf 62126769446929) (lf 51682885550102) (lf 141304358969537)) (node (lf 1677893637) (lf 12550824091) (lf 140202699612375) (lf 3211601)) (node (lf 972861642219094152) (lf 5704818693) (lf 66528037642343) (lf 131954281152576)) (node (lf 11745419399) (lf 6375989319) (lf 8892402629997261095088) (lf 11745419399))) (node (node (lf 13355835527) (lf 1466419) (lf 136904298930389) (lf 3227907)) (node (lf 117110136283269) (lf 35738356211759) (lf 141302345474257) (lf 3285391)) (node (lf 270233571573268492) (lf 5839052807) (lf 16712081641) (lf 125359358771296)) (node (lf 127555161325704) (lf 7583965263) (lf 2056371) (lf 127555161325704))) (node (node (lf 9887797121270329483268) (lf 32988906012692) (lf 14698569883) (lf 3309861)) (node (lf 100615582834835) (lf 12819325111) (lf 59930162274341) (lf 100065759117336)) (node (lf 53328528744465) (lf 57179973926980) (lf 69826572574799) (lf 1966192)) (node (lf 12685025453) (lf 5839167571) (lf 1153058410315186392) (lf 12685025453)))) (node (node (node (lf 9798992004) (lf 12819243183) (lf 119311307415701) (lf 141304358953199)) (node (lf 10403094675) (lf 1107986125593821334) (lf 12913153249393756520526) (lf 3227973)) (node (lf 17593863946260) (lf 141300197630113) (lf 127008828350631) (lf 123157516910646)) (node (lf 15369347237) (lf 15906513101) (lf 508967238281003088) (lf 15369347237))) (node (node (lf 13221798021) (lf 11879702673) (lf 9076798002144061571270) (lf 141303956250849)) (node (lf 46730922074117) (lf 4362575931) (lf 17114587351) (lf 3293535)) (node (lf 1270064576834265106) (lf 55531042021381) (lf 7584161893) (lf 125358553464916)) (node (lf 15503515783) (lf 7449731087) (lf 1007699) (lf 15503515783))) (node (node (lf 1122313) (lf 3959873587) (lf 1117015867454570708) (lf 3326211)) (node (lf 1237015) (lf 69823216672815) (lf 8302034753247350751392) (lf 3219847)) (node (lf 999903581619568790) (lf 127008023109831) (lf 62129722662957) (lf 1835104)) (node (lf 1433773) (lf 62128917192781) (lf 1126035161941164210) (lf 1433773))) (node (node (lf 11745239183) (lf 103366241173652) (lf 6241869909) (lf 3227943)) (node (lf 14429659287) (lf 140200551833775) (lf 486445941139210276) (lf 123155503644696)) (node (lf 12953329817) (lf 647245) (lf 13503521126143398363182) (lf 2080894)) (node (lf 15906218149) (lf 5839151123) (lf 140754200363224) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 990909030104334484) (lf 9445881521099734106334)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 140202833862875) (lf 3211591)) (node (lf 88520954929289) (lf 9445602264933595480224) (lf 8781695141208057757862) (lf 136351656640566)) (node (lf 125906229502117) (lf 13758931085) (lf 141303419363565) (lf 125906229502117))) (node (node (lf 2617319431) (lf 12953460909) (lf 9076798002144061472918) (lf 1157564758855909600)) (node (lf 5704687637) (lf 4362575917) (lf 53332690051153) (lf 3309923)) (node (lf 119859250946194) (lf 125907840311429) (lf 136904835916005) (lf 1736788)) (node (lf 11208532105) (lf 14966972615) (lf 679987) (lf 11208532105))) (node (node (lf 1677795333) (lf 12550840499) (lf 1117015867454554264) (lf 3162391)) (node (lf 47830433718279) (lf 12953575611) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 1318945) (lf 126457663250566) (lf 132507057823917) (lf 136354743648356)) (node (lf 3288703013) (lf 101553901350691461298487312) (lf 16712130743) (lf 3288703013))) (node (node (lf 6493974569610265067656) (lf 1499191) (lf 6241820749) (lf 3195179)) (node (lf 12282159251) (lf 35738356260913) (lf 1044961022799544484) (lf 136349643374616)) (node (lf 15101075617) (lf 1794255) (lf 132507192058063) (lf 15101075617)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 17114816731) (lf 8707709976289488437388)))) (node (node (node (lf 9463472261) (lf 1450033) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 46730922074131) (lf 12819341499) (lf 15101321431) (lf 3244363)) (node (lf 119307817394313) (lf 5704884293) (lf 1908841) (lf 117660629778496)) (node (lf 56628540137479) (lf 1695823) (lf 141303419347121) (lf 56628540137479))) (node (node (lf 4765048839) (lf 132504104607917) (lf 119311441764505) (lf 1157561459784024256)) (node (lf 117110136283283) (lf 105565801365676) (lf 53332622934048) (lf 3342701)) (node (lf 6241394709) (lf 1630279) (lf 16712016103) (lf 131955757547606)) (node (lf 127555161342116) (lf 16040714383) (lf 2023635) (lf 127555161342116))) (node (node (lf 10268778631) (lf 12550824083) (lf 6376087635) (lf 3244315)) (node (lf 10256632912558071889926) (lf 140200686117047) (lf 15504023779) (lf 136349106503696)) (node (lf 4362346513) (lf 5436399625) (lf 1957999) (lf 136354877866086)) (node (lf 3020201997) (lf 132506252353741) (lf 16577781975) (lf 3020201997))) (node (node (lf 7674638256168252850312) (lf 34088551858198) (lf 1826911) (lf 3326251)) (node (lf 14429642887) (lf 35738289045536) (lf 57731273252903) (lf 117659824472116)) (node (lf 123708011454609) (lf 6241787981) (lf 140203773452495) (lf 123708011454609)) (node (lf 7449485359) (lf 981902380739747986) (lf 69827243663455) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 46734747664404) (lf 69827176415294)) (node (lf 1812127763) (lf 855784546461073558) (lf 69825498701903) (lf 3211583)) (node (lf 18143619768341) (lf 106115557105825) (lf 468430992672604198) (lf 105565330604086)) (node (lf 1315106069726666756) (lf 3984911095072614285324) (lf 1144046262788145326) (lf 1315106069726666756))) (node (node (lf 13221601413) (lf 11215908654132681342992) (lf 119311441748167) (lf 141304358904033)) (node (lf 3556974613) (lf 16845856923) (lf 17114587355) (lf 3162451)) (node (lf 972865490711134344) (lf 6778560517) (lf 7584161895) (lf 1572928)) (node (lf 15503581351) (lf 7449731143) (lf 9445818464106941382832) (lf 15503581351))) (node (node (lf 11208417415) (lf 3691421747) (lf 123709622493337) (lf 3252619)) (node (lf 810731505810817156) (lf 69823350956087) (lf 141302345441489) (lf 3342703)) (node (lf 12819112087) (lf 6912794631) (lf 1117024664621465828) (lf 126458870415456)) (node (lf 385069) (lf 62128917192783) (lf 1859795) (lf 385069))) (node (node (lf 95117487743109) (lf 29140413874196) (lf 1810525) (lf 3326245)) (node (lf 118207768879251) (lf 140200551866551) (lf 486445941139456068) (lf 105563317338136)) (node (lf 53330676293657) (lf 57179302821896) (lf 69826572574767) (lf 139654083887216)) (node (lf 11879686285) (lf 6107603027) (lf 140754200477928) (lf 11879686285)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 990910679573217476) (lf 141304358887615)) (node (lf 14161191059) (lf 1107989974220062870) (lf 12913288357932669026382) (lf 3293509)) (node (lf 13745371906056) (lf 869299194305052832) (lf 131407143297191) (lf 125356540198966)) (node (lf 12148056197) (lf 14027432077) (lf 508967238281003056) (lf 12148056197))) (node (node (lf 7231862348606289805445) (lf 16174686383) (lf 8191327264458147414166) (lf 141303956250817)) (node (lf 46732801155093) (lf 4094124085) (lf 17114587343) (lf 3318163)) (node (lf 12550627475) (lf 11953940565911115702276) (lf 8121032805) (lf 126458065109076)) (node (lf 127005875364007) (lf 4058707078566841466894) (lf 1007667) (lf 127005875364007))) (node (node (lf 1140924423) (lf 3691405331) (lf 1008925627905638552) (lf 3350935)) (node (lf 30238247673875) (lf 11732417495893935570990) (lf 9445746397716005191840) (lf 3342715)) (node (lf 999903581619568782) (lf 118211393151111) (lf 1639371844329504812) (lf 139653010145376)) (node (lf 1532079) (lf 7584096337) (lf 17114800375) (lf 1532079))) (node (node (lf 13892722831) (lf 99517749035156) (lf 53332555767885) (lf 3309863)) (node (lf 100615582834823) (lf 17114325175) (lf 130307497435301) (lf 125354526933016)) (node (lf 15100813465) (lf 745549) (lf 13503584177088541343790) (lf 15100813465)) (node (lf 12684992653) (lf 6107586579) (lf 8523833435) (lf 12684992653)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 990910679573102740) (lf 9445881521099734106302)) (node (lf 1220629) (lf 8254890043) (lf 15101321435) (lf 3293511)) (node (lf 119307817394327) (lf 1153027620231053472) (lf 9076843046387410583718) (lf 1490998)) (node (lf 125906229436549) (lf 15906611405) (lf 132507192107185) (lf 125906229436549))) (node (node (lf 4764803079) (lf 11879686289) (lf 9076798001593970114710) (lf 1157564758855909568)) (node (lf 46732801122309) (lf 4094074925) (lf 53332690051105) (lf 3342691)) (node (lf 4093911067) (lf 125908377182341) (lf 15638257893) (lf 139652204838996)) (node (lf 11879620745) (lf 16040714439) (lf 67076786634802) (lf 11879620745))) (node (node (lf 1677860873) (lf 12148170899) (lf 6376104027) (lf 3211543)) (node (lf 47832447000599) (lf 140200686117051) (lf 1859683) (lf 125353990062096)) (node (lf 2214797329) (lf 5436399685) (lf 132507057627309) (lf 1867876)) (node (lf 4094042157) (lf 132506252353743) (lf 17114783975) (lf 4094042157))) (node (node (lf 7674566190327676371080) (lf 34638307680295) (lf 123709890978005) (lf 3244331)) (node (lf 14429642899) (lf 35738356260897) (lf 1062975421309026468) (lf 1245208)) (node (lf 106113677861009) (lf 14631420108) (lf 132507192058031) (lf 106113677861009)) (node (lf 1433647) (lf 14295916691) (lf 17114816699) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 35737416622097) (lf 51682885648454) (lf 9408965512754617893054)) (node (lf 3556941843) (lf 12685107355) (lf 140202833862863) (lf 3260747)) (node (lf 720660063086346376) (lf 6778626117) (lf 62129454243941) (lf 123158187999296)) (node (lf 1324087980348203014) (lf 5436465223) (lf 132507057660081) (lf 1324087980348203014))) (node (node (lf 10134560903) (lf 12953460881) (lf 136904298930391) (lf 3162371)) (node (lf 99516071190661) (lf 1564735) (lf 53332622835744) (lf 3211631)) (node (lf 4093911053) (lf 5839118407) (lf 136905372803301) (lf 136353804124246)) (node (lf 1044931881714614408) (lf 8781650092566125265038) (lf 2023603) (lf 1044931881714614408))) (node (node (lf 9731907717) (lf 1482805) (lf 8255168603) (lf 3277083)) (node (lf 10256777027746147745798) (lf 12953575599) (lf 15436906723) (lf 1179664)) (node (lf 6509830161) (lf 7047012361) (lf 69826572574823) (lf 1884262)) (node (lf 7315234853) (lf 132506252353681) (lf 16577781943) (lf 7315234853))) (node (node (lf 7674638256168252833928) (lf 30239925518358) (lf 53332690034775) (lf 3178801)) (node (lf 14429905047) (lf 35738154827808) (lf 56631493189671) (lf 123157382692916)) (node (lf 1351717) (lf 7315529805) (lf 140203773452463) (lf 1351717)) (node (lf 4228243495) (lf 1744981) (lf 69827243532351) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa3a3b7c343083d 0x432143c2870b7e 0x94c145428f815e 0x1dce1f284208ee3) (w 0xb5e16b82e103a1 0x9923bac5ad0c0d 0x1de61238777815e 0x1dee2ec84a90859)) (q (w 0x1df628385b304fd 0x19043bfc661030d 0x1c23c0c0050c7e 0x172428947838432) (w 0x35c08647858b7e 0x1e262af86048f0f 0x9f23c5c0570221 0x16d4210478d8b5e))) (q (q (w 0x1e46123827c8f1f 0x10c23c9c3e50809 0x1e5e07687958bb2 0x2e43ccc0bf0019) (w 0x38c074800c8f37 0x10bc2de84348f3b 0x10d60538264885f 0x18c4393479f8566)) (q (w 0x5d439347a18e9a 0x49a3d2c74d0f47 0xb7c0e847a782de 0x5b409342d585aa) (w 0x1ea626c850285bf 0x1eae3b686250e4d 0x107a3d6c6cd0d35 0xbc40e847af87ca)))) (q (q (q (w 0x1ece29285908f63 0x49c0b782df0e3d 0x1ede17186188f6b 0x1c623dcc5b1083d) (w 0xa1a3ddc2e305b6 0x16c427547bd85de 0x176c177828a8f7f 0x1f0e2f0828a8f83)) (q (w 0x107c3e2c5ad0c05 0x1f261f284068f8f 0x181a3e5c2530f81 0x14843a247cd858e) (w 0x1f460c481d08f9f 0x7423e9c5bf04d9 0x91c13347d5846a 0x814100827a8faf))) (q (q (w 0x173c2e987428403 0x19ec35786a0840b 0x7423ecc1cb06e2 0x174c2f447db8af6) (w 0x1f7e0d4828c8fbb 0x1f8605e825704d9 0x1f1a3f1c0bd0019 0xa2a1d4c3a9075a)) (q (w 0xb8c18b43ad857e 0x193c33e47c782da 0xfcc208467d8396 0x1f9e2ed828a8fcb) (w 0xb6c3f4c1a9050d 0x1fb617181508fd7 0x19623cbc4ad0f2d 0x157c30446598d92))))) (q (q (q (q (w 0x1fc6129826c8fdf 0x14623f9c1e303a1 0xa1a3fac1ab0bbe 0xb9c0e847f78346) (w 0x1fe616d828a85cf 0x10ba3fdc2c705f9 0x17bc30347fd893a 0x16f42e5828c8fff)) (q (w 0x200e0b6811e9003 0x101a402c5db0519 0x19ec0e548078b6a 0x20262e785e88cf7) (w 0x1fb2405c241062d 0xa323f6c1750946 0x394006480d8bc2 0x204638c880f81de))) (q (q (w 0x9ea3f1c0c50fc5 0xe4c2ad4813858e 0x17e62fc85cc902b 0x1afa40bc5b504c9) (w 0x1f3240cc3710f5a 0x1214409881b8b5e 0x207e3648644903b 0x712410c0050cee)) (q (w 0x7b62ad81e903da 0xdc4002881f0d39 0x208e3e8826e903f 0x98a412c19904fd) (w 0x94c1374827848e 0x20ae242841e9053 0x1302416c3230805 0x9540e8482f88e2)))) (q (q (q (w 0x20ce2d9827a9063 0xd9241ac24704f5 0x193c32648378a5a 0x25612b80948c9b) (w 0x13d40f4859d1029 0x16760c884f3038a 0x193e20185b109cd 0x74240ac32306c9)) (q (w 0x9bc13682e503d6 0x173241cc2530ee2 0x9640e8483b84b2 0x20fe1638834907b) (w 0x11c4420c0b50809 0x21162e885e69087 0xf3c25f48478a16 0x212e19187209093))) (q (q (w 0x59c426c3cf0981 0xec42ab8376909f 0x16822abc5a70b46 0x1792428c5a703d2) (w 0x17dc0e848538876 0x121406b842490ab 0x2166191840890af 0x191632386450009)) (q (w 0x191e13385b50809 0x4322fcc3f90bf1 0x1b34321485b819a 0x121c2b680050d7e) (w 0xa043e6860501a6 0x217e191870e90bb 0xa2a430c1fd05f9 0x9aa431c1af107a)))))) (q (q (q (q (q (w 0x95c006486584a6 0x21a60d381d090cf 0x72a435c0af0fad 0xf4426048219042) (w 0x5fc18d84f490db 0x17dc12e85cc90df 0x21ce1e7836490e3 0xdc233bc6770395)) (q (w 0x5c4038469d8d3a 0x21de15c81d090eb 0x205629683cf1029 0x9cc136818f10cd) (w 0x1714150882290f3 0x20de19188369047 0x21ee3b686210ec9 0x1d5c43d833d1029))) (q (q (w 0x15642794815908e 0x7b601181ec8ab3 0x13cc27a83930672 0x3443881d090fb) (w 0x109c43e8193031a 0x179c31081a70bd6 0x142c02585d10eda 0x11c420444278a1a)) (q (w 0xffc213881490e3 0x2056014826c884f 0x11c443fc0a90811 0x220e238884c9103) (w 0x99a442c1eb04d9 0x16bc3034887815e 0x222e02a81129113 0x11bc201488d815a)))) (q (q (q (w 0x2234430885c911f 0x204c2d7824f0c0a 0xb1c0b3819909f6 0x18fc002485d8e2e) (w 0x2174213463f8c82 0x18bc42346418356 0x19063b286410e4e 0x1d5a42ec15b1099)) (q (w 0x54a430c3cf106e 0xb54097814d10ea 0x64c0c6800d03a2 0x12c19e886110fa) (w 0xd341ff850d0a16 0x10a40d386410b16 0x142c2e885eb0856 0x10a431d85e68853))) (q (q (w 0x17ec28584b30ba2 0x1bdc21386410b16 0x10a62388404884f 0x1c5c320c0d70845) (w 0x1bdc0d583e5067a 0x12f2213c4270e82 0x12143d7486188e2 0x21f6066842490eb)) (q (w 0x1302446c171061d 0xd86089840906c2 0x1042448c24704fd 0x2122449c09708ce) (w 0x8c006489582ce 0x7142e58257082a 0x21e40c481e504de 0xfdc00648978fc6))))) (q (q (q (q (w 0x9bc2e6818f1133 0x11ec44b88310fc6 0x10ec1a9837306ea 0x69c43c85eb1046) (w 0x1f8c286850b0ba2 0x16d413f48318096 0x20c244bc42310f3 0xcdc27a48318966)) (q (w 0x225e06b88969137 0x20c621388310e69 0x44a44ec2ef0c3d 0x109c39a489f8156) (w 0x228621d85ea884f 0x228e213850b0ba2 0x228c3a088570e2d 0xd4a451c6f7067a))) (q (q (w 0x216c21848a59142 0xfcc053889508fa 0x59c21385d10876 0x225c3a0485b8dee) (w 0x66419e887b10b6 0x1c9c38b88a30dee 0x216c17987aa90b7 0x121425d485b9146)) (q (w 0x228e122828a912b 0x229e1fb825b0b99 0x1bea454c2e90c3d 0x6ac42d86fd112e) (w 0x20c437b833d0332 0x142c2e885e7069a 0x12c2858427114a 0x11242f544278ba2)))) (q (q (q (w 0x109c28585d10dfb 0x1cd443a87aa9063 0x216e0b088828f57 0x1eae39a833d0f56) (w 0x21ec317881d0e4d 0x66438b87ab0eca 0x173407283fc8f57 0x74414e82a10ee2)) (q (w 0x6bc414826d03d6 0x1e6c3a087ab04a6 0x110c1a983750e06 0x142c02585d10bd6) (w 0x179c41884270a1a 0x1e4a1fec50b0ba2 0x17aa286c0b508e2 0x142c2e8879b8886))) (q (q (w 0xe3c1f047ab884e 0x1cd21f0c07d00ea 0x1eac3a086fd0a1a 0xff4213850b0ba2) (w 0x52e046814a87fb 0x1732213c3f30861 0x1aa2152c2a7054a 0x1244153c3710f5a)) (q (w 0x1eae2fb88a88a17 0xaf23d6c2bb10ed 0xf9432041eb83d6 0x20c61f28422903b) (w 0x104a43bc44b0bd5 0x188c3a648a587e6 0x211e1fe88470eda 0xe362d3838d0b45))))))) (q (q (q (q (q (q (w 0x22a621185b10a05 0xc5c18982310f59 0x1f7621f87dc9157 0x1f2456c3d306d1) (w 0x157c30148af80da 0x22ce31685e69163 0x74245ac5d10a72 0x126421648b78afe)) (q (w 0x94c40a88649173 0xfe4249842c902b 0x3e41fd84328927 0x78c13948bb8bc2) (w 0x126c30c41e38632 0x186245ec5e105ba 0x136428248bf8946 0x124025828c9183))) (q (q (w 0x23161db85869187 0x231e2b4856b0fb1 0x144a464c5b10a0d 0x8cc18b48cb89ba) (w 0x233e24e84d2919b 0x23461eb849909a5 0x1574469c33d0a35 0x49c00f812291ab)) (q (w 0x9b414e81ea91af 0x82c18b41eb84de 0x236615d87ad05aa 0xc4c18c823b05a9) (w 0x8c4036821a91b7 0xaec3d688d905aa 0x232421148d991b6 0x237e1a1842491bb)))) (q (q (q (w 0x23862ed82dd0511 0x9ca471c439084d 0x22f2472c01f0042 0xd0c39e48bd8c56) (w 0x23a61a1842291cf 0x145a3f9c20d0fe5 0x30c20948eb8086 0x22be18488ae91db)) (q (w 0xdaa477c5c904d5 0x172413748f187a6 0x23d61f988ec91e7 0x1422326c64d0009) (w 0x1b40a848f78686 0xb9e17682e691f3 0x9ba176c1cf0579 0x84414648fb832e))) (q (q (w 0x1dc2108c2530ee2 0x221413748fd8bbe 0x23fe24d8794910b 0x24060cc82bf050d) (w 0x542481c55f0b1d 0x241617582870426 0x141a483c2e70ee1 0x242e1a1890989b2)) (q (w 0x241a108c2111071 0x157c47b48398bb6 0x243642a8616920f 0x243e0ba82d5062d) (w 0xa22488c3431061 0x83c42a4913808e 0x245e26e8510922b 0x215248cc2db050d))))) (q (q (q (q (w 0x246e30e86190af6 0x247612980eb0f81 0x247e15d823d0631 0x21540e882e90c31) (w 0x186c2dc861c9243 0x187619187568c37 0x1dc23c1c3bd0f05 0x174c42949238baa)) (q (w 0x24962ea85e690a7 0x23d2450c5d31141 0x3ec3f548f5887a 0x242e291890a8fd7) (w 0x236a431c5df10c5 0x122c1d448db82e2 0x241e29389068753 0x1246cc17111b1))) (q (q (w 0x190c002464b8c96 0x1632480048c87 0x72a324c6730395 0x19e40e546738cea) (w 0x94634282508397 0xdc233ac69906e1 0x1a7c1b846798d36 0x1a6635083708d0b)) (q (w 0xfc21b8c6a306e1 0x1adc26d43f18d4e 0x1a7e35a84da8d37 0x17ca26dc6b309b5) (w 0x1b2c32a45f38d9e 0x19a636586688cab 0x1922349c6cb0d25 0x1b2c33a46498d96)))) (q (q (q (w 0xfc636583f08ceb 0x190a26dc6cb09b5 0x1b3433946438d9a 0x19e636686788ce7) (w 0x19b2331c6c90cc5 0x1b24346466d8d92 0x1a8636286c28d1b 0x72a002c6c50009)) (q (w 0x1b1434241cb8d8a 0x1a3e357868e8d0b 0x1ab234bc6af0d2d 0x1abc32546a38d5e) (w 0x1a6635786988c97 0x19c2333c68b0ccd 0x1a2c34146718d16 0x1a2e43182868d07))) (q (q (w 0x20822cec5430b39 0x145a353c24b0492 0x1abe0d586ad8bbe 0xaf2359c1eb0511) (w 0x9bc27982550aaa 0x15040c888f304e6 0x154c1ee85a08d6b 0x221415e826c8b43)) (q (w 0x99235bc5c50bee 0x95c13746c3848e 0x1f9a364c1910d8b 0xacc17f46cb85ce) (w 0x1b3e05a84068d9b 0x168a431c3430e01 0x19122d1c53b0ae6 0x108421283ed068a)))))) (q (q (q (q (q (w 0x24a61918758924f 0x94c495c18f04dd 0x24be297870e925b 0x24c63ab852b0ec9) (w 0x1cb6396852b0e61 0x2152499c52f0ead 0x185c2898555034e 0x13742eb85730b46)) (q (w 0x79448a45a38a82 0x186449ac61b122b 0x12b417183170626 0xa413549378bb2) (w 0xfa41f3881e9273 0x24f61e7836a9277 0x17a2403c80704c9 0x74249fc5d30876))) (q (q (w 0x191211dc23b0462 0xafc1874941819e 0x1ffe24087fe9287 0xf1e1e383cd06e1) (w 0x196a4a2c54b0b19 0x25260708947800a 0x252e34c86bb0aa1 0x33c4a6c24f04f9)) (q (w 0x94c07f87f8929f 0x25c20347f98bc2 0x254e234840292a3 0x9f24aac4810979) (w 0x11ac4aa49578b6a 0x25661ca806892ab 0x140a4adc0990c95 0x9ea4aec4d90abe)))) (q (q (q (w 0xf34260495f8b5e 0x258e069894092c3 0xa5416881cb0d11 0xb462ec861e8397) (w 0x1a260fd81fd0c09 0x25960fd81fd0c11 0x19d633a86b90a9d 0x7ec0fc895f0d11)) (q (w 0x259e0ec854e92bf 0x25a608080f90019 0xa02341c68306e1 0x1ca24b5c1fb03f2) (w 0xec283496d895a 0x7f40fc88c092df 0x25ce26c84e892e3 0x101420483291275))) (q (q (w 0xe941d5850292eb 0x25be01c896e92ef 0x169a4bcc4ad0ed9 0x136427345a78ae6) (w 0x25f61e1869c92f7 0x25fe34e80990c89 0x260616185f10c0d 0x1d9439386290ed9)) (q (w 0x26162b9861a9307 0x10524c3c4d912dd 0xaa417d498987e6 0xf441b5498b857e) (w 0x263e1bd8402931b 0x186430f85730c79 0x1dc62f087709323 0x10da4c9c0c50019))))) (q (q (q (q (w 0xdfc32749958096 0x25e43db499786f6 0x17c430247b78eda 0x104c1c8847a9333) (w 0x15dc0d785129337 0x267e2e0861e933b 0x100a4d0c3f3086d 0x206c13e49a387ce)) (q (w 0x18a416b891a9037 0x8cc16b890c934b 0xd9a119c629047a 0xe4419d490d864e) (w 0x2f44d3c4110826 0xdd423d49a98012 0x26b61d084bc9357 0x1a624d7c2f11235))) (q (q (w 0x1a724d8c4870902 0x12424d9c4870902 0xf9c4a9449188ae 0xfcc21d841092a7) (w 0x214e3108852936b 0x187a4dbc0ff0f81 0x85c3d649b9876e 0x5c446d88d91156)) (q (w 0x23661e884be9157 0x10da46dc5c504dd 0x145a4ddc0cd067a 0x206a2e3c4370b8e) (w 0x24e4136481b858e 0x26f61fd800c9273 0x26324dfc253136d 0xe9425f498d80ae)))) (q (q (q (w 0x142a4e0c3c306ca 0x4d40a949c38742 0x25c64b882fc938b 0xd924e3c977097d) (w 0x26b426049c98682 0x272e0d981be935b 0x2736162819b04f5 0x258c4e7c19d04fd)) (q (w 0x274633d86770c96 0xe8e1d1839f0a05 0x1afc2b749c7938e 0x27560d1828893a7) (w 0x6124ebc4a50859 0x2b420449d983be 0x211c289432d865a 0x211e2e785fb0a22))) (q (q (w 0xdda4edc3b706a9 0x277e23c89dd88ee 0x110c2f449e1881e 0xf3c25d45e98ba6) (w 0x1432d80dc93c7 0x1f400e8068800b 0x584430401d80f6 0x196e066828681bb)) (q (w 0x78a4f2c6231011 0x78e31582d70576 0x8ca4f3c47d083d 0x4d2119c5d70ae6) (w 0xc8c1b3429f853e 0x1264021835493d3 0x23aa4f5c4310866 0x189440448eb8082)))))))) (q (q (q (q (q (q (q (w 0x27b607984309013 0x27be07988010865 0x27c621883b506a9 0x174c4f9c3fb0866) (w 0x15841a0850293eb 0x27e616b831293ef 0xfc09449fb923e 0x23cc27a49fd8246)) (q (w 0x1e0e3c1861e93ff 0x1e0a500c07102a1 0x23243b747838b8a 0x33414381991193) (w 0x13ca501c8df057e 0x179a502c555032a 0x28262e88a078a72 0xff628883fd0a25))) (q (q (w 0x21d2505c4dd09e5 0x14fc2f348758686 0xfcc2194a0d8c42 0x28460cc890a941f) (w 0x94c2ea89131245 0x284e191887e9227 0x174429a84dd07f9 0x285e2b28602942b)) (q (w 0x193250cc1df0ce9 0xeba50dc0d101aa 0xea62b2833f0752 0x13aa1d7c6630d39) (w 0x8ec1874a1d8646 0x189430c423b82e2 0x28861918406943f 0x1642456c0571159)))) (q (q (q (w 0x147c2744a23844a 0x11742024a2589b2 0x13742e64a2788ae 0x103c01584109453) (w 0x28b60ad810c9457 0x2132517c1670219 0x91c2db4a3182c2 0x28d624280dc9467)) (q (w 0x134251bc21902a1 0x6441394a3987be 0x175c2b986149477 0xfcc21e8796947b) (w 0x290624f861a947f 0x2d4521c2b304c9 0x10ca523c247148b 0x9043e34a498bba))) (q (q (w 0x5b40914a4b8c52 0x293e0b68128949b 0x61a528c4a30c35 0x91c3cf4a538cc6) (w 0x295602b81128f3f 0x295e21883b50865 0x10c252cc17b0245 0x47a52dc5d30876)) (q (w 0xbea52ec16b00c6 0x56c3c34a5f858e 0x10441c8841294c3 0x266e4cd841094c7) (w 0x17b23bdc34d0ef5 0x105a318c44b0c62 0x1242184a6588f2 0xfcc21d8a67885a))))) (q (q (q (q (w 0x3f421b4a698ba6 0x10fc31685e494d7 0x25c13245e58ba6 0x29be02e81c294db) (w 0xc3a1a7c34f086d 0x118c2084a7185aa 0x170c5334a7388ca 0x56417d4a758b72)) (q (w 0x29e6074811e94ef 0x13d253dc1f30ab5 0x5bc2694a7d89ba 0x2a060bd84d294ff) (w 0x91c541c2c704f9 0x1642543c0d7150b 0x156a544c22507a6 0xfe45334a8b83e2))) (q (q (w 0x2a3e29e85ea951b 0xbea548c5450bd9 0xd542164a9382c2 0x11ec1ba8461152b) (w 0x10f43f24a9794c6 0x17542f547e58186 0x22762ed889c9533 0xa1a54dc1990a0d)) (q (w 0x6ac1464a9d85ba 0x2a86061826e953f 0x492551c16f0245 0x27ba552c0230056) (w 0x27be2f080410086 0x109a553c5d50df9 0x91413244278bc2 0x64405c826e9553)))) (q (q (q (w 0x2ab60aa81269557 0x20a22a7c1df0a9d 0x103427a4aaf8322 0x2ac62e58804881b) (w 0x26f2559c78f04fd 0x1774217843106a2 0xb040418820937b 0x2ad613d89cd04fe)) (q (w 0x2ade0c8825504d5 0x70a55cc22b0fa9 0xa2255dc1a7045e 0x175c2884abd8bbe) (w 0xe1422b8370957f 0x20ee2ef883a9583 0x2b0e2b985d70a31 0x2b1616582cd0fb1))) (q (q (w 0x140c2838203033d 0x2b2626e86ae958f 0x24da4fbc52713ed 0x2dc326493782ea) (w 0x2f404a4acb8146 0x22c0a5409587ee 0x14a4298875a8297 0x1e3e3c7827c959b)) (q (w 0x3ac1434acf81ae 0xa400f81ba95a3 0x1a9e3538264803f 0x275a569c5fb1305) (w 0x48a4ebc5d907f2 0x14dc5644ad5889a 0x294e52986769593 0x86610c83bd0b09)))))) (q (q (q (q (q (w 0x36c13f803d0845 0x2b5e0b78128877b 0x275256cc1e5003d 0x112c4f24adb85b2) (w 0x23b622488ec95bb 0x1f7a56fc0c51255 0x2fc49647df8202 0x2b8e0ac810c95c3)) (q (w 0x232a572c2d90fed 0x1f1421048cb835e 0x2b9e2e5826e8f8b 0x2ba62a286210bcd) (w 0x8c575c3930671 0x2bbe2e1843095db 0x179a578c43f13c9 0x2a82579c5cf0c46))) (q (q (w 0x179a57ac6fd0b7e 0x235c4de4af78c4a 0x29c257cc16f01da 0xae455b4a7182da) (w 0x2bee0ab8112956f 0x247c3d682d71199 0x20642b748cd93f6 0x144c1db83529033)) (q (w 0x3bc02e811e93f7 0x2bfe29d81c295fb 0x1aba580c55d0b19 0x9641444b0393f6) (w 0x25862378960960b 0x16da583c0af0809 0x177c4654b098bde 0x109446a87c49197)))) (q (q (q (w 0xa1c14480cd0b92 0x281a46ac4850bbe 0x59c17f46218c42 0x2c2e0308128940f) (w 0x29ea586c2a90631 0xfcc52d439b8736 0x29ee2e78af694b7 0x2422310c5d70c41)) (q (w 0x148446049098a42 0x2c3e290898695ef 0x287a1fec5d107f9 0x17843ef4a1f8b9e) (w 0x2aee29d8aba8fbf 0x25ca4aec51f12b9 0x2c4fa49738a42 0x233631488cc93eb))) (q (q (w 0xea24d5c3731355 0x175c4c843a98916 0x2c460ad88609323 0x145628a85bb0a31) (w 0x2aaa28cc5cf1419 0xfdc4d44a0d84ae 0x265e1be89969353 0xdc21d4c3c50751)) (q (w 0x256a555c46908de 0x3fc383495b814a 0x2c560c182669627 0x28e258bc3e51059) (w 0x35c3b94a398c4e 0x2c6e1a1881c9633 0xd0c1f680d10845 0x2c7e2a28924963b))))) (q (q (q (q (w 0x203a590c451099d 0x20cc2824b23817e 0x32419c1fd03f6 0xd0c2814b2580ba) (w 0x43a594c4d9164f 0x16c42024b2b81ae 0x1c5c48e876c965b 0x3248ec7030dee)) (q (w 0x32a597c0f101ce 0x123a598c00b000e 0x139a599c6790d52 0x16c459ac31f0a96) (w 0x364127827e966f 0x1ebc1d083689673 0x2e40914b3b867e 0x242c39c4b3d81ce))) (q (q (w 0x1f9421e8a96967f 0x69c3a38b3f0186 0x1eb455c81bb0332 0x9542df80610e8a) (w 0x172c061818f04e6 0x5ec0944a9795be 0x1845274b3f888e 0x2ae418b4b418186)) (q (w 0x1d7c24288de9687 0x162c29d89830e82 0x129c1bb4b458c6a 0x7145a2861f095e) (w 0x63c1798b430612 0x8540dd44af819a 0x12ba5a2c7ad1572 0x17142df802f0666)))) (q (q (q (w 0x2b7c16a8255168a 0x12be0c782730576 0x118c3d68213029d 0x10541cc847b08c2) (w 0xc240dd84af004e 0xb5412a85cb1686 0x63c13982bb15be 0xbc2a0839a8427)) (q (w 0xbe19b889b09ee 0x2a5c0b68213023d 0x2d0421e8449005e 0x1c030818f11e6) (w 0x11ec20a402f8186 0xc26071800c8427 0x200a1cdc02f0f39 0x30c506800d00ba))) (q (q (w 0x1eb2231c39b005e 0x47c18381bb034a 0x9bc12b800d00ba 0x200a23dc02f0186) (w 0x84a257c39b0186 0x15fc28a42138676 0x183430585cc952f 0xf3c1e886da8c17)) (q (w 0x1b7a5a0c4c10c1b 0x28da5a0cb4102be 0x12c631485a50962 0x119c1cb838b1682) (w 0x24f21cbc373062e 0x18d456987691262 0xc6c1c983890962 0x84c1b98397082a))))))) (q (q (q (q (q (q (w 0x25409882d5062e 0x18c02e800d07ee 0x12bc026811d0372 0x118c23d87ad1572) (w 0x30c15d82b90736 0x112421e802f05e6 0xe5e2bf861e823b 0x9cc0c4822b14e1)) (q (w 0x9540e880c3023a 0x474139818904da 0x2ae4538411d8186 0x9b413982550312) (w 0x6940dd439b8186 0x2a840da811e88c7 0x694006825701c6 0x12c43a4447b8186))) (q (q (w 0x13a41e083d30a92 0x1ce41a184d906d2 0x2a5c2bb8634895f 0xd4c25787470a2a) (w 0x6e4297821306e6 0x2a843a2813102fe 0x95c1fb8a0d012a 0x18c02e86d5001a)) (q (w 0x10f4061804d0232 0xb5418b84490e96 0x11ec15c8ab90576 0x4741cd87ad02da) (w 0x1e7408f4119805e 0xbc061816d0232 0x4760dc8a4e8233 0x4c60178a6f0019)))) (q (q (q (w 0x6de18381b70251 0x6dc0c889a90261 0x742098c0c30232 0x3402e8ab908c6) (w 0x9bc15d82b904ae 0x6de01780c304e6 0x46406181b5149d 0x5b44fe41b5836e)) (q (w 0x30c1368257001a 0x4c2017c119005e 0x6dc0da802f023a 0x146a017c0c30232) (w 0x139a08cc5d7116e 0x4762d884eb0a9e 0x4c622c845d0975 0x6d60fc82030b21))) (q (q (w 0x22fa0dbc5ad142d 0x6ac470421385c6 0x16440ec894a860f 0xe406f439b8b1a) (w 0x26a206fc27d04f6 0x10ba22ec0bd0d92 0x26f2231c03f0086 0x26004849d01ee)) (q (w 0x11ee2f784890c05 0x101a257c78d0c09 0x14bc1b244b18656 0x18d612487768a9f) (w 0x1dde25f837d0979 0x22de29e85430ea1 0x2386325866f0341 0xa324fec53d1531))))) (q (q (q (q (w 0x14dc2894a178f0a 0x1b7a51bc4dd0356 0x16242d24a4f87a2 0x19dc336819e8b13) (w 0x29c6245860894df 0x287254bc3cf0b21 0xcfc1b24a1d89b2 0x3e42184aa18786)) (q (w 0x6f2569c3fb0bc2 0x4d25a0c1c30042 0x109a049c09308ca 0xd54217442781e6) (w 0x5c3c04465937a 0x13b25a1c26304ca 0xc8c297840704c2 0x122c19f841e84c3))) (q (q (w 0xd14565869a968b 0x6041314b478686 0x6b41a885169693 0x1a725a6c5dd1697) (w 0x20f25a7c48308fe 0xa1c1458b518346 0xa1c5a886ca96a7 0x2d46173861e8d97)) (q (w 0x2a7a5aac31d103d 0x31420a4a9f8bbe 0x2d6606b827c96af 0x6ac28d4b5b848e) (w 0x2d7e2ef8a3696bb 0x144a5b0c04306a5 0xd445354b638a66 0x2d96079828c94d7)))) (q (q (q (w 0x2d9e093808b0251 0x2a525b4c0af021d 0x2dae2e98a6907e6 0x4a25b6c0c1167d) (w 0xd0c1b24b6f8182 0x185e2eb861696e3 0x2aca5b9c33d0a29 0x15c5954b7581ae)) (q (w 0xa4419e887c96ef 0x9fc2da864090fb 0x2dee06c842096f3 0x4925bec0451389) (w 0x49a5bfc0e70176 0x35c40d4b8181e6 0xe8440f481b890a 0x2e1619e88369707))) (q (q (w 0x19025c3c88904f5 0x2c9a5c4c0d712ae 0x2e363c48b8b8b56 0x6125c7c0cd11d1) (w 0x3b408f4b91802e 0x2e5607982869727 0xbf25cbc2ef15a1 0x3fc1434b9982ce)) (q (w 0xaac158867c9737 0x2e7e3ba876e973b 0x2e8615f80cd0521 0x2372464c3431191) (w 0x196a46ec34901b6 0x12c1aa465b857e 0x2e962b187d89747 0xd0c5d3c55f1151)))))) (q (q (q (q (q (w 0x1f225d5c5271753 0x174c3cd4bad8646 0x2ebe24288488f37 0x19be563864b0cdd) (w 0x25725d8c55f1651 0x16c45934bb38686 0xb6c5cd4bb58ede 0x22561e78894976f)) (q (w 0x1f62403c0af100d 0x10125dcc54d0a96 0x1141aa4bbb87c6 0x2efe04d89d0977b) (w 0x19da5e0c2db062d 0x33c0864bc392c6 0x13ac4ec84e6978b 0x121c2b4860293b3))) (q (q (w 0x127421c84cc978f 0x2f2e33281849793 0xd0c1f58489083d 0x2f3e1258948979b) (w 0xf241b583810981 0x2f4e161899897a3 0x2f563b981070f25 0xbe25ebc04906a5)) (q (w 0x7642c64bd98446 0xd925eec59117b7 0x11bc2604bdf863e 0x2f86339866a88df) (w 0x2f8e1d083a506c9 0x3fc4714be58636 0x2f865f081a097cf 0x19ea5f3c5e117cd)))) (q (q (q (w 0xa025f4c2c90586 0x16ac2824beb8332 0x2fbe2af88b117db 0x7140dd853b0365) (w 0x2fce06d864497e3 0x141246ec19d11b9 0x4925fac1ff040e 0x251c06f4bf78182)) (q (w 0x2fe60118338928f 0x1efa5fdc1e10b25 0x16d442147bf8646 0x2dc3224bfd948a) (w 0xeac1d0859097ff 0x300e22d85b69803 0x201251cc4a31471 0x246438b4c0584a6))) (q (q (w 0x30261638604980f 0x43a580cb010c3d 0x101c2118c0b86b6 0x263c2604c0d87ca) (w 0x8942c9498f9556 0x263e4c78370981f 0xa342ef85db0ec1 0x304e0a082689823)) (q (w 0x1302128c64b04a1 0x6041344c1582ce 0x189c5904c178562 0xc9419f881e9643) (w 0x306e16e828a9833 0x24065f789010fdd 0x7425f7c1b10a2d 0xa2c169c2d305b2))))) (q (q (q (q (w 0x11b423a881e85b3 0x30143b64c1d8166 0xc741b84c058e2e 0x30862f78370983f) (w 0xc7460c8b471611 0x2d1e05183e50646 0x2afa611c5670c11 0x3096299857309ba)) (q (w 0x16da60dc5db1835 0x176c148469f8d3e 0x116c14b85f2984f 0x116e60f8402852f) (w 0x306214cc2990b6d 0x164a60fc31d068a 0x30a61e383710706 0x222615c3831295))) (q (q (w 0x3642114c2d81b2 0x30c62b98616985f 0x175c26e857316c5 0x17f42af869e96c7) (w 0x1a7e077800c8bfb 0x23ec442880f1071 0x1d5c38b876d04a6 0x3072407c7030dee)) (q (w 0x3644a648398142 0x30ce008836a929b 0x30d60bd81e30625 0x30de0a1813d05f5) (w 0x48a61cc0830009 0x83c3d643098612 0x18ac0bd8c35062e 0x2cca0f1c1e30c36)))) (q (q (q (w 0xb1433d4c35874a 0x30f641c84069877 0x2f0261fc2ef1579 0xae455c4c418482) (w 0xb8c31583170626 0x311612383bc9887 0x247c4874c479596 0xb5a48fc6330482)) (q (w 0xc6618b83190576 0x8ac11a87ad13f1 0x15044ff43198632 0x2a437b49f98322) (w 0x31261f2840513ff 0x1b8e05480b50dc5 0x312e0c6855509e5 0x13c1b44c4d8a82))) (q (q (w 0x3146030800c989f 0x85456a81bb01d2 0x186430f862b0616 0x1eb42df85c505ae) (w 0x28ec55c826f0576 0x1d4c5068ab70322 0x2c0216bc47d0832 0xc042df85c50a92)) (q (w 0x28ec479826f09ee 0x12e418c87570322 0x100c18d884d02aa 0xc2e04b847d07ca) (w 0x78e315817b03c5 0x25c0f1830b0e99 0x292c16b41e388fa 0x25c2f183ff03c6))))))))) (q (q (q (q (q (q (q (q (w 0xb5e066812283c7 0x2c5c0f180b50e05 0x155427c41e39892 0x1c12185c541031a) (w 0x78c3b64319816a 0xbbc36541e38f26 0x1f042e286188a93 0x1b2e2ed80eb05de)) (q (w 0x1f0452e878302a1 0x176c57e80eb05de 0x78e0f187268f07 0xdb61b6836f091d) (w 0x2cea1b7c3e5188d 0x3340b7811f009a 0x2bf61f283a50846 0x13dc12a81f10579))) (q (q (w 0x64451d88f304de 0x25c0f182f30c3a 0x1e4c1f284030636 0x13de29b8a7c83c7) (w 0x98c5a181d505f1 0x2c5e27f81a09603 0x311e15582b10cf5 0xf940f188410e05)) (q (w 0x36c1a2842283c7 0x312626c84ea9083 0xe5e2eb82f1072d 0x300459d822500b1) (w 0x314e2ae861a9677 0x207262ac47103c5 0x11d438b86f7186a 0x207662a81e308ae)))) (q (q (q (w 0x13440e2859f09f1 0x1c9a2cfc6270a82 0x167c3b24c359886 0x64432186511676) (w 0x3402e861d064a 0x108c06c80db020a 0x2fc05c847d074a 0x2bf404b84070636)) (q (w 0x1d340b78c3507ca 0x119c38b84751666 0x207462a81e308ae 0x13de0c884f68b3f) (w 0x6640d585090e8d 0xbbc1d283ab0512 0x115c23a85db1666 0x31542cf825303c6))) (q (q (w 0x43406687c0903b 0x2cee129815515fb 0x310c393815915f9 0x94c37b80a91676) (w 0x2bf4082891c95fb 0x1c0c2cf8275103a 0x20760d582188b3f 0x7423f4c0ef0fd1)) (q (w 0x288a117c22f0472 0x35c6064a238aba 0x2cee62a874c95fb 0x30d639387eb0019) (w 0x8642c283751389 0x1fb440e861a9887 0x1c9c177862b1232 0x1e8e3d18b210e2e))))) (q (q (q (q (w 0x1a9c032821f0d99 0x1974096814503ba 0x9a400d86450ca6 0x1e8c15981590c6a) (w 0x108c06680d501a2 0x1bdc2038b33074a 0x178c1f2841907fe 0x12cc22b846708fa)) (q (w 0x11d42cf80b51676 0x18ac365406583c6 0x1f0404b8aa8843f 0x2cea329c0eb0f06) (w 0x1c9a32ec06502de 0x2cec23e8717043e 0x194c38b421f80ca 0x19432e821f0566))) (q (q (w 0x16da032c59f08fa 0x138c0c3421f962e 0x18fc2f986610b6e 0x4e415b8c2d0c9a) (w 0x994203801b055e 0x311412380b50fae 0x115c1f2859f00ca 0x644432406583c6)) (q (w 0xbac17281d08273 0xb9626c8ac683c7 0x1db22cfcac90ec1 0x2f54002406580ca) (w 0x107c25e80190076 0x1dcc3c980830806 0x17ce032847107ca 0x194e1f28b070ded)))) (q (q (q (w 0x1bda32ec0b71871 0x1942f986cd9632 0xb9633582e48be7 0x12f43c1c15515a9) (w 0x10641ff8793012e 0x1dcc06684b30bc6 0xa5c2db47ed88e2 0x17ca40ec64d09c6)) (q (w 0x20722f9c0650fda 0x101c1338265162a 0x1bfc5578744903b 0x3343e587168dff) (w 0x218a3e5c0650ee6 0x33420f87bd0356 0xf943e586fb0ee6 0x1b3603286cd00ca))) (q (q (w 0xc6c38989f910bd 0x1f2e29b84f48df7 0x1d7a431c6270ec9 0x6441a188f30f96) (w 0x25c3e5c31b0c3a 0xf942028403083e 0x2b1e38189f980ca 0x32583c69f0e2d)) (q (w 0x242c3af4b178352 0x203c60281990356 0x1dcc06681050e2e 0x3012407c6cd00ca) (w 0x2e405f8717162e 0x1b343b980cd101e 0xcfc41c46cd80ca 0x203e1f287cb080e)))))) (q (q (q (q (q (w 0x101c1c0846d1831 0x107c1f2880f012e 0x1b343b980d901b6 0x1b36563806507ca) (w 0xf9419f8c1f1879 0x1b34381480f88da 0x17ce2f9874c8d9b 0x1e8a563c2b11691)) (q (w 0x119c06684190946 0x178c1f283ff080a 0x17cc05a80650ee6 0x203c20247a38d9a) (w 0x1dcc06c841f0dc6 0x1941f287a3188a 0x19723d1c6cd04be 0x197620f803b015e))) (q (q (w 0x1b34032877307ca 0x107c01d880e9643 0x1dcc06883e5080a 0x2f56564875e9677) (w 0x2cec37b4c058c3a 0x1e8a590c0651642 0x1e8e59086cd148e 0xc5a590c0b50d99)) (q (w 0x1c9c31582dd046a 0x1c5c3b980cd0a92 0x20743c04b3b82de 0x1014203801b03b6) (w 0x1dcc06c87d704ca 0x2c8459d8247188a 0x17cc366806507ca 0x301438b45f38f46)))) (q (q (q (w 0x2cee19e83430f47 0x19420f83e5080e 0x1e02602c3e51642 0x99440e801b0562) (w 0x301412380d90fae 0xec5908405080e 0x1b342f98773083e 0x1d822f9c06507ca)) (q (w 0x1c141298a9f0686 0x107c58c8719019a 0x17cc032877307ca 0xd0c2cf89288d9b) (w 0x2bc203859f867a 0x2c6438c841f0d9a 0x17cc03283e50df2 0x20761298a9e8d9b))) (q (q (w 0x107c19f883913f1 0x1941f2877301b6 0x27e420084ea9633 0x5fc40e876109b2) (w 0x2b8413787591022 0x2c6438c8253155e 0x13ae2f986cd012e 0xd0c49484f70ec1)) (q (w 0xf94203841f0636 0x13ae27585f300ca 0x1b36162822105f9 0xc662f984eb0631) (w 0x204654f85c90d5d 0x13743eb817f09e9 0x24a43b087190a6e 0x101c18d83430b3e))))) (q (q (q (q (w 0x13ac382841f0632 0x1961f280650be6 0x253418cc1ff0341 0x6ac55e44eb9672) (w 0xb6407a8c348b3f 0x6240c7871704a6 0x30d22f9c2730fa6 0x94c60380f51256)) (q (w 0x17cc3d687170346 0x1c1637b8afd0be7 0xf943e9ca210ead 0x30d2495c1391253) (w 0x68c603801f0116 0x24ac15c87ad1572 0x2bf44ff87050e2e 0x53200fc9ff0dee))) (q (q (w 0x7c393408d811a 0xb3410f401f8e06 0x53613e827f0bfe 0x87e41c864d08b5) (w 0x17cc05980a11082 0x122c24483e5012e 0x30bc326445b80ca 0x101c42083250f96)) (q (w 0x17cc3c9847506e2 0x194245848907ca 0x30d438b45f388b6 0x3a422687b48e0b) (w 0x10641ff800d00ba 0x2e403284850bc6 0xe6a495c5f3017e 0x93c21185fd06ae)))) (q (q (q (w 0xc94191864d01b2 0x11d434c8371080e 0x247c01887650f26 0x122c24483e5001a) (w 0x2e422d806502da 0x1c1449585f3017e 0x7c2f980b9017e 0x116e02e8a788737)) (q (w 0x87e05980a1043d 0xe6e381839b0e4d 0x23c22f9c16d003d 0x1343b286df0f96) (w 0x47c48f8a5d083e 0x1d341f28773019a 0x7c1cd85f30fda 0xd0c06c87a2803f))) (q (q (w 0x107c19e846d183e 0xf943b98793080e 0x1c9c1cd801f012e 0x203c201401f8e06) (w 0x19ac33c86430656 0x1404101803d0342 0xf9421184af0502 0x101c00883668737)) (q (w 0xc945aa45f3864a 0x101c1e58c328bfb 0x190c363832b0ada 0x68433586710cf2) (w 0x17bc1d385010406 0x1f3406c8609170e 0xf9420f803b058e 0x1932195c0650ee6))))))) (q (q (q (q (q (q (w 0xbfa1d3c09d015a 0x27fc606470583aa 0x17f420347a38dee 0x34406a80a90f97) (w 0x12241f287a30dee 0xe6a3d1c0650916 0xb1c4a6848b0912 0xdf41b2439b80ca)) (q (w 0x1f362b3860486fb 0xd14211803306cd 0x122c1f284011072 0x2abc30e47ed80ca) (w 0x29741e986d09073 0xcc1b488390df6 0x87c60f8423019a 0x100c3d1848b0912))) (q (q (w 0x2841f280650fda 0x47c5c787108143 0x3427a80610a6e 0x116c0c88a0d11e6) (w 0x20e4386885f02de 0x284203831b07ca 0x1e8c032848507ca 0x6ec0f281e28143)) (q (w 0x4e402e87e90352 0x2fc3ab800d0322 0x101c19187170172 0x284368c3e5012e) (w 0x87c20340a18f46 0xb1c4a683e50bfa 0xe6c06d801f00ca 0x7c244848b0142)))) (q (q (q (w 0x2cc00240a180ca 0x1dcc041841f0076 0x2ce050810507ca 0x87e08f845b18a1) (w 0x87a1cdc6ff0e19 0x334002808102de 0x1601d839b020a 0x142598783097d)) (q (w 0x101c192832306ae 0x178c20c83ff0166 0x1dcc06683e5083e 0x1bc2002c6d10142) (w 0x3072040c6e5103a 0xec20384030106 0xf945a2841f0ee6 0x1a6c584408380ca))) (q (q (w 0x307c50d82510167 0x20c06883250646 0x3344c083430102 0x1dcc1f2841f0076) (w 0x14032801f0142 0x2060c88a7c800b 0x7c050832b0009 0x231451b40058e06)) (q (w 0x1b3a00fc5df1592 0x286002808387ca 0x1724392853b0d5d 0x1d7c0d58a9f1232) (w 0x202a10fc33d0686 0xf52128c2db0c66 0x57430083690b1e 0x108c0a282f90066))))) (q (q (q (q (w 0x4b40ef81d503ba 0x9240c385fd183e 0xacc52282690496 0x1004242800507ca) (w 0x1a1432f86790d4a 0x12241c083710cce 0xc8c19280650916 0x5163198726825b)) (q (w 0x47c59881e31401 0xf5c1ef8369009a 0xc2c0a284d10782 0x1d940b780eb120a) (w 0x776075821f0eae 0x87e19e834317a9 0xe40cf81ff0c09 0x157c59385090b56))) (q (q (w 0x87c211801f0ebe 0x7720cfc58b0bf6 0x4b430e819f08fa 0x97c1f283ff0646) (w 0x19ac233831b000a 0x122c24483810cf2 0x3ac48280a100ca 0x1e4a0cfc47d02de)) (q (w 0x67c00281dd816a 0x18404680ca833f 0x1ed4526816d05b6 0xffc096844d0e3e) (w 0x1412f85e30832 0x19424280eb08fa 0x284002819f03ba 0x159c2c7408d8e2e)))) (q (q (q (w 0x6c609889e825b 0x146068a1b002a 0x12241c083710802 0x28437b80650916) (w 0x2340028653011a 0x28629d8810811b 0xf943b9865d080d 0x107a0cfc08d000a)) (q (w 0x31020eec3e51676 0x12cc3b287a5028a 0x19cc34382ce843f 0x67c04681dc859f) (w 0x67e0ed8186811b 0x2d220eec26704ca 0x2b042db869b04c2 0x7fc2ff82cb0ce6))) (q (q (w 0x9fc13e866b0ce2 0xf9420e8343029a 0xdc20a6c48b048e 0x36432685fd06fa) (w 0x31140a684230be6 0x1224002808d07ca 0x2ca0a6c0650916 0xc9419185fd0c9a)) (q (w 0xf94622880e8167 0x143b980d90f5e 0x17f20a6c14d011a 0x100c03284890916) (w 0x53420280a3188a 0x986002808d07ca 0x10141308b470f5d 0x3114123814d0806)))))) (q (q (q (q (q (w 0x234002806507ca 0x1960758aa2800b 0x32046c2530d65 0x98607d814d81ea) (w 0xcae29e89fb0a2d 0x1bd21bec8c50a25 0x2a4376439b8152 0x1006461851687ab)) (q (w 0x3220ec54315e5 0x113626f85cd0122 0x1da22f9cadb0f59 0x22140f145ff800a) (w 0x208c226465384a6 0xa24226c1a30356 0x9b40c786531226 0x17541298aaf1052))) (q (q (w 0x2b640f146538bfe 0x23a43af465d850a 0x197414481ab0cbf 0x22c59180c9102a) (w 0x94c1f283ff0ca6 0x194e06685ff0baa 0x1d92333c62d163d 0x28d43a68667120e)) (q (w 0x207414681990ebe 0x17fc2ea82530ca6 0x199e50e87608ca7 0x175422685d50119) (w 0x63c129826d155e 0x14f4333408d9052 0xb9c3f987590386 0x244c0d4803f053a)))) (q (q (q (w 0x9b4442817f011a 0x2361298aaf1052 0x322226c08b0f31 0x1136045844d0cba) (w 0x113432ec8150019 0x22c2ea82530512 0x199e488875e889b 0x23422681ab019a)) (q (w 0xffc2ff865305e6 0x1c07780c8889b 0x23422680c98116 0x194c2ff82f307fe) (w 0x248c177876c811b 0x2362ff8653011a 0x22143d682d313a9 0x11362ea825304da))) (q (q (w 0x19742f9c2530be5 0x1c9c226808b0192 0x3262ff85d507fe 0x17cc16c818910c9) (w 0x17fc2ea80c90e4e 0x70a046c253011a 0x74411c80c996c2 0x1abc10b88c5076e)) (q (w 0x1724143853d0f0a 0x11362ea828d04b2 0x2112046c08d0e05 0x15dc28946538a7a) (w 0x197604b8bac8aef 0x20b2342c16910d9 0x25c214468788e2 0x17407487a68d4b))))) (q (q (q (q (w 0x151431685ec8d67 0x2fc359800c8da3 0x2ecc3af46fb8172 0x9bc2df85eb0a7a) (w 0x2b743b687650df6 0xc2237fc44b0da2 0x1bec184c16f08b6 0x17fc22586ff031e)) (q (w 0x14f42bf884688b7 0x1bfe0308b248df7 0xf9422d86870e99 0xaf4317855a88b7) (w 0x9540f883930bce 0x9bc27a84f30b7e 0x6442a18a3b11e6 0x1d6657584f28d0f))) (q (q (w 0x21dc2f685bb0b39 0x1d323c1c5430896 0x1a1c04b87830852 0x116c3ab8a0d0dfe) (w 0x2eba22dc5ff07ca 0x25743b2468782c2 0x18b43c1c75f0686 0x179c2a287828f27)) (q (w 0x19023c1c5ff0f26 0x1d4437787938686 0xf943c187998e1e 0x2d623c1c45b011a) (w 0x91437b87a1058e 0x23438b865d04de 0x14f442284b308b6 0x19763ab85ff0f06)))) (q (q (q (w 0x1d7a3c1c5451165 0x1c5c1f286f70f26 0x14f4579876c8f27 0x23a445b47938f26) (w 0x19743c947a381ae 0x197622d85ff011a 0x1d7c3b283cf16e1 0x1bba3c9c3230e9a)) (q (w 0x14f43c9870f0f46 0x197422785eb0a8a 0x2341f2841907fe 0x1e6232ec45b0bfe) (w 0x9bc04b8bad07ca 0x23432e85bf0ba2 0x1bc232ec45b0bfe 0x152c27646ef943a))) (q (q (w 0xe9c19f848906e2 0xf9442086410ee6 0x1db420380d70646 0x24443af853d15e6) (w 0x1c5c37b876501ae 0x17fc04683e50646 0x1d5c32e817f08b6 0x101a276c5ff0f06)) (q (w 0x5fc1f286ef0152 0x116c377c3230ba2 0x1e642ff84ed0cba 0x2341f284ed0ba2) (w 0x1e4a276c45b0bfe 0x1bbc2f585450a7a 0x13b4227865d0bfe 0x1d5c22d83ff0832)))))))) (q (q (q (q (q (q (q (w 0x19762e88a8e89db 0x194c2ce8aed09e5 0x6442a184dd0102 0xe4c3c1855a8103) (w 0x13d427985bf03e2 0x150c479826f04e6 0xac575459d8322 0x2c9a015c4f509e6)) (q (w 0x1bc437986ef8abe 0x1bbc38947938df2 0x1d7c1a186410e32 0x135c3c183e50f26) (w 0x10742ce802b0b76 0xffc04081910a86 0x16fc015826e8103 0x204227459d8b76))) (q (q (w 0x150c0c8859d0bd6 0x23420c83ff09da 0x1f42040c45b0bfe 0x236136827304aa) (w 0x113e2b1819b0a09 0x2382040c0810e05 0x58c3c5445b836a 0x158e4d7892089db)) (q (w 0x179a3c1c44b0da1 0x1e4e2a181910b3a 0xda23ccc5cf15d1 0x8bc06447a380ae) (w 0x28412c8785076e 0x43a064c1ab153e 0x19743af47af80a2 0x1d7a3e8c44b1222)))) (q (q (q (w 0x1db438b89fd1762 0x2c2c18447e98896 0x91c536830982de 0xacc040844b0fd2) (w 0x157428a47e98102 0x203e0d5844c8fdb 0x1fa437b80af1251 0x17fc311862d0eca)) (q (w 0x2a1c38b47e98102 0x1fa63f487569023 0x187a40ac57d06a5 0xcaa10cc1510432) (w 0x175426e832b8356 0x20745d4875e903b 0x3343b6841901f6 0x20745428716903b))) (q (q (w 0x20763b68081019a 0x2a64411ca470e2d 0x20a62a180810896 0x22c424584890f95) (w 0x34406a8b8b07ca 0x203c3af855f1222 0x20a437b80af0832 0x2044040876d103a)) (q (w 0x1db43b288290dee 0x2042ff86230c5a 0x16ec27a47cb8fd2 0xa1c30787848fd3) (w 0x14f4407c1ab153e 0xf3c1a188369023 0x2b2c5508aaa903b 0xf941918841080e))))) (q (q (q (q (w 0xf9441680810e2e 0x20b6286874c9053 0x17aa3e5c0810f96 0x138c20348398a86) (w 0x143d08768908b 0xaa44a147cb8f96 0x9fc0ff81ca908f 0x20428687ca90db)) (q (w 0x2ae41818b048f97 0x7c17582908607 0x5b45e042eb8356 0x13561ee84d49167) (w 0x3ee07d85d50655 0xc22195c5431249 0x17b42a1861d12a2 0x1f2c1f286f70896))) (q (q (w 0xcac3e943098bfe 0xbdc3c347d387ca 0x1f4c38b877916b6 0x20418480af0e4e) (w 0x179a17bc5ff0f96 0x2c7c2ff43098a86 0x20743b247d38f96 0x194c3ab875f0fa6)) (q (w 0x17fc17b874d0656 0x20a43a647d38f96 0x1db23e9c7d305ee 0x179c3af85cf10ea) (w 0x1f4c3ab85430ca6 0xbdc3a685ff0f96 0x1f4e3368b4e85ef 0x1d5a40ec2411165)))) (q (q (q (w 0x14f42a1875f1762 0x18c63c186310eca 0x20b2401c0cd1005 0xbdc04086f70c62) (w 0x5fc44342f78bfe 0x179c38b87e9048e 0xc6c30e85430656 0x17fc3e583e5080e)) (q (w 0xbde04082f7015e 0xf9420e861d0d9d 0xcac421874c8657 0x17fc17b876d07ca) (w 0x67441042f78102 0x107619e87ec8657 0xbaa2ffc16911b1 0xb0461d42eb8bbe))) (q (q (w 0x9642bb81d08c63 0x177c0f182910b92 0x1f2e00982688d9f 0xa32022c04506a5) (w 0x14ac3a247ed8116 0x15fc28948298e92 0xdf61be851690eb 0x67e435819f0ef1)) (q (w 0x175c0e8886910e9 0x22ce294872290eb 0x107245bc5df142d 0xba43d8441d8332) (w 0x1ec62998a0a85d3 0x311a461c6010b21 0x15845d248f18442 0x241601389588ac3)))))) (q (q (q (q (q (w 0x109a483c25315bd 0x14b459b4427887a 0x84e31582129227 0x28e2490c43d16fd) (w 0x177c4ce492382e6 0x240e29289029253 0x2daa495c5db16a1 0x17742e349438876)) (q (w 0x25461278c2c8b8f 0x87a4acc49d15f1 0x66c419421f85e6 0x13ae00184ea9067) (w 0x3224c0c2cb1331 0x148c59440c98a76 0x25461f68950933b 0x247a4acc44112b1))) (q (q (w 0x50420449af82ea 0x27e60b18a5493ab 0x16e62dc85c50521 0x2b2406483b717ad) (w 0x7842c740c996be 0x2e1c20e860883c3 0xa2a4fdc4851056 0x21d24fec5bb0b92)) (q (w 0x1d4243ac22f0aae 0x1f3c3a349ff8a52 0xa4415f86088f9f 0x145c28a85c90aba) (w 0x20ac210833d019a 0x44a500c4850bbe 0x1c021b1c7c906c6 0x14a438847018a52)))) (q (q (q (w 0x27fe29789fe9417 0x99a50bc5310e25 0x60c3534a1d8496 0x105a51bcc1704d2) (w 0xafc45140298052 0xbf2451c2fb04ca 0x2fa4478c2fb11e2 0x291603781509473)) (q (w 0x1bc0a883b300f9 0x77c0ea85928767 0x6ac408844c949b 0x83610681d0889b) (w 0x20460d585df1605 0xbea536c3cb0b19 0x29e60ac8ae31742 0x29e253ec22317d1))) (q (q (w 0x226a53cc2b31552 0x2a3e26e8a858326 0x157428a878510f9 0x16b43ba8603057e) (w 0x14562ef84851402 0x19ea43ecc47146d 0xbfa500c2ad056a 0xe1a51bc2fb14fa)) (q (w 0xe1e2a5831f0796 0x11ec1b8854b14d9 0xabc15b867a94db 0x2a86489869c94fb) (w 0x2aa6210892707d6 0x120c23f8473103d 0x212442680d101aa 0x28dc0e38c46903f))))) (q (q (q (q (w 0x172455e4a399472 0xcf42ae82bf0a36 0x108421287c50eea 0x234c20f4ac18bbe) (w 0x234e30487750aba 0x12bc2ae8b731711 0x2b2e06b8beb01ae 0x154470813712a1)) (q (w 0x43436181ff00a2 0x91c5ad827f1656 0xfb4470413781ae 0x2acc20e87c492a3) (w 0xb344a8441d90ae 0x35c5678ab30842 0xac4382826892a3 0x121406b841c8e0b))) (q (q (w 0x12143ba89fa883b 0x2b3e01e842493f7 0x163256cc0db04fe 0xcc41bb4adb8a62) (w 0x14560d5851495bb 0x1452570c16705f5 0xdec1b34ae98a76 0x2acc567895095d7)) (q (w 0x1134492495181ae 0x56c5d7444d8a7a 0x44402888e09567 0x20961238824959f) (w 0xcec013802300ed 0x2be61e98c4e95db 0x1224210c3eb0841 0x2c0e1f68b7a95fb)))) (q (q (q (w 0x1ddc25f895512f9 0x2c1623987d892fb 0x2c2605d80c10019 0x2b4258cc2b30d85) (w 0xb4c3454b1f8356 0x27c058864a9643 0xadc0e54b2394fa 0x28b60538a2c964f)) (q (w 0xf245ef4b2981ae 0x1e3e15f878e966f 0xa2259dc18904d5 0x125451e4a119422) (w 0x2d261708a40968f 0x2d225a8c1570f15 0xafc62945838b06 0x2d2606b8b891152))) (q (q (w 0x17b25aac08b018d 0x11f42124b598892 0x1dd25a4c0d71692 0x232446f876f04f2) (w 0x2dae0ad86f096c3 0xf245b8c4730981 0x1ec0f7801c96e7 0x22c42d6876e803b)) (q (w 0x2dee0ad884883df 0x18c25bfc1611091 0x2e1e17f82fb0446 0x15b25b8c3cd16e1) (w 0x1b0a2b6c603040e 0xf1a09ec141027a 0xf1e25f84bd08d6 0x28025c5c3c906e1))))))) (q (q (q (q (q (q (w 0x1a645c7cb870d9a 0x2aa619f8aa89743 0x274a5d2c0d917e5 0x267448586790406) (w 0x2ea65008b8693a7 0xda41b28015065d 0x2eb43468b4e975b 0x210401a88788d1b)) (q (w 0x190c1f68c2e90f3 0xda400a80590ca2 0x1661a188dd06ca 0x2c7a328c5c10a35) (w 0x2dc45d04b1f85de 0x2d261a18b489763 0x2d3c25f835d0849 0x106c2814bd596e6))) (q (q (w 0xcf4284441b8b62 0x2f7e297872097af 0x1d8253cc0a714f1 0x14a43784be98a52) (w 0x92c06a878097d7 0x994086870504d2 0x44a3c0c2b3014e 0x29c3c087cb8f96)) (q (w 0x286c34847818566 0x30164ad8a0097e7 0x273a4abc95711d1 0x18c433b864b174a) (w 0x75448149cf8582 0x243602a890c974b 0x301e06a83490849 0x564571895b1751)))) (q (q (q (w 0xd0c58e866e981b 0x1e060ac87808cdf 0x304e06a83491151 0x305e45482790a11) (w 0x22a25c6c2c71719 0x35c5c488df0c02 0xc8402a83669833 0x123c59986a90c86)) (q (w 0x22a421283eb0756 0xd0c06b88dd0c82 0x8fc4464321963a 0x22365548424891f) (w 0x192a554c2c71595 0x1ea445c95b1116 0x19ea20ac415120a 0x13bc1384b339116))) (q (q (w 0x1c8c0f7872489df 0xb1c5cf4c1d890a 0x17c41658606983f 0x19cc1558262985b) (w 0x684470866b0306 0x253413e80db158e 0x307a0d0c247106a 0xedc2c24c1f890a)) (q (w 0x16e421b82150a1e 0x176c30c861b0b86 0x14442ab81d0842b 0x17042fa85f71252) (w 0x18a42b982330c2e 0x2e8c143455785ba 0x30be06288fa8c2f 0x30ce1f984390859))))) (q (q (q (q (w 0x27161ba83b91389 0x245a4f5c3fb13d5 0xd5421b49178aea 0x30e61f18436986b) (w 0x191240bc8170809 0x18b43b24c3b8156 0x11dc2664c3d8e9a 0xe843dc44cd892e)) (q (w 0x12ac1aa47b98746 0x148c4bd44ab8866 0x26ec1b44c418646 0x91c5e749bb8222) (w 0x44c132803300aa 0x12c1484bcf821a 0x313e15b8186988b 0x1b0a628c3b106ed))) (q (q (w 0x15943044c53816a 0xd3455f4c55890e 0x440864c578afa 0xd2444b4c598222) (w 0x115c2854349833a 0x44c019897498b7 0x6fa4bac32d021a 0x31760c984f50046)) (q (w 0x2d8a3e1c2db0f85 0x226a62fcc250096 0xaf2630c19711e6 0x2560718095025e) (w 0x101401980151275 0x4be08681130812 0x44401a80370a0d 0x25ac17e42bd961e)))) (q (q (q (w 0x93401a882092d7 0x9f41408c590222 0x1c72631c94f12d6 0x1af42a84c65800a) (w 0xf344a246bd8cfa 0x7be24281ee879b 0x324a2c53509e9 0x5d41284c679682)) (q (w 0x31a621f86d084a3 0x16261b983890b11 0x232635c0a715c5 0xa9c2464c6d8f5a) (w 0x31be16384ae854f 0x178407984ab084d 0x2722255c43d07e6 0x298c19d43a38746))) (q (q (w 0x31c60b08a5e9393 0x91c05180b7128d 0x2ffe0518bfe816f 0x31ce0ce83470a11) (w 0x28c63ac3e90809 0x23660af88d88147 0x186c2e185791869 0x89a61ac5d90c32)) (q (w 0x1263bc6730d02 0x126c4714c798a62 0xe2e1c584ce98f7 0x201263ec477099d) (w 0x10fc216480581fe 0x3b43fe4c7f8ba6 0x2b432547fd8882 0xc8c440409d813a)))))) (q (q (q (q (q (w 0x320e312893e9903 0xc4a350c6a10d55 0x1aae30d8317122a 0x2afa48ac2e3091d) (w 0x17042fa85f710ea 0x189c51e85730a76 0x2afe0d481ba90eb 0x25c2642c09b0c85)) (q (w 0x2c0a4b8c4d917ea 0x100a3e9c4eb0fa6 0x6e409247bf8f7e 0x6e610284430bd6) (w 0x23b2102c4411545 0x2ea2476c4491392 0x19ba4e4c0cf1116 0x1a62337c05500a2))) (q (q (w 0xd3448b4aa38906 0xa60168028922f 0x1092016c55309e1 0x26c47044f18906) (w 0x3dc07e800c97eb 0xb6641e82d8990f 0x134c23b847918a1 0x26c61d4477899e)) (q (w 0x17741a688b889a7 0x22e64ef8028907b 0x2eda26ac47909a9 0x34c08849df8356) (w 0xafc3c84bb780a2 0x314626e86ac9877 0xcba436c86d04f9 0x13744a2432f86f6)))) (q (q (q (w 0x322612081bc928b 0x322e0eb81d504d1 0x1bfa4f2c9e50e99 0x49c0918c8d8176) (w 0x3246225816f191f 0x30405d800d01d2 0x5bc37f81289927 0x112c6498c9101c6)) (q (w 0x324e31385a69923 0x2942532c33114c9 0x59c4414c958aba 0x326607f8a9e992f) (w 0x31a643cc871379 0xf741bb40c7800e 0x289264ec3d71937 0x28962a6890303aa))) (q (q (w 0x7b264fc0ed086d 0x64c27984f50726 0x7b63178a908327 0xd5248bc5dd122d) (w 0x10da4ebc9d7151a 0x1912546c0ff0bc2 0x27b2548c05500a2 0x317c1a949ed8bc2)) (q (w 0x19ac18c4ca1984a 0x28f2651c27f04fa 0x1b400e4ca58c52 0x10da00ec23102e2) (w 0x142a141c5cb0506 0x29ba653c4bf08d2 0xc744474ca9807a 0x245e2998916911f))))) (q (q (q (q (w 0x1ea22b6c56d0c0d 0xdc1a54cab867a 0x12ea1a5c36506d6 0x2d32656c4870786) (w 0x100a5a6c4dd0a6e 0x100a657c0ad1276 0xd445244cb18bfa 0x297e0b38a5e9493)) (q (w 0x178412d80f90519 0x32d631d893e9967 0x29a452d808b0019 0x16962a085a494b7) (w 0x31a534c47906ed 0x27141aa40c78016 0x1f0c0d5825904b6 0x1fae48c82db0fd6))) (q (q (w 0x318c52f81d705f9 0x1e2a4e2c167058e 0x26cc4be478b82ca 0x32e6548897c996f) (w 0x318a4c2c6291309 0x296c4da4cbb83ae 0x32f61f9843b1456 0xd3a3edc7db1255)) (q (w 0x85c2c3434f81fa 0x24ae0b68ad48b0f 0xe5601383950671 0xa2256ac0ab1909) (w 0x32162ed861f0b8a 0x1ee265fc0ed05bd 0x79410647b9873e 0x4c3eb41e5853a)))) (q (q (q (w 0x26e2106c89f0156 0xa4244fc353076a 0x177c0d788cb042e 0x94c14e826c9197) (w 0xa7404888fc853b 0x22c47e408f811e 0x173415082a30fe2 0x94c26e85df011e)) (q (w 0x9c405e802a8117 0x7440ca84f303e2 0x22c12984dd035e 0x23c12987ec811f) (w 0x7c4138408f8bbe 0x232a048c19509e6 0x23c04881d101ea 0x22e12984dd0116))) (q (q (w 0x23e0cb802b11f5 0x13740ca802b0121 0x6c420040f584a6 0x3412984dd0bbe) (w 0x94c26e808f0116 0x2b740168376811f 0xa4415185cd07ea 0x94c28783530092)) (q (w 0x13744948a0503a2 0xb62ba85df011e 0x2b220f8c89b0019 0x65c0f8402d805a) (w 0x144c0d881f1801a 0x177c047808b09ba 0x24420584f4853b 0x184417385cd032a)))))))))) (q (q (q (q (q (q (w 0x1244658291118a 0x13740f881b10d5a 0x177c047808b04a6 0xb614e802d053a) (w 0x23e26e808b03e1 0xa462ef835117dd 0x7440d785770ab5 0x13cc19a83770bf2)) (q (w 0x3d4006819709ea 0x23c04582530bbe 0x2b241a684dd0522 0x17dc08c402d805a) (w 0xb629b802c8117 0x1332047c2590fe5 0x29c57d40f582de 0x64401586b4835f))) (q (q (w 0x9b214ec53b09ba 0x65e139819710ce 0x31ea151c10705f5 0xc6413f43358bb2) (w 0xfa4510431984fa 0x1984332863f013a 0x10221fac05100aa 0xf2c1534401995e)) (q (w 0x1af42c645759802 0x160e31585828d5b 0x2cea3f6c49d17cd 0x31463047f18576) (w 0x1f0e07f87c28fe7 0x155a433c52f13d1 0x149c37745578bb6 0x22e2e0808a8ddf)))) (q (q (q (w 0x162244dc2b3164d 0x30c47645898726 0xcfe19f84f09197 0x2872278c3230f7d) (w 0xb144b547bf8136 0x23ee2ef8b5c91db 0x29b215ec5210579 0x5845d848fd8a5a)) (q (w 0x25ae294875e9253 0x64455b88691911 0x167a434c4dd140a 0x17d45a349b985a6) (w 0xb9c48d49e98c4e 0x128c43a4a1d8bb6 0x2154105851294db 0x2142105c5d70b82))) (q (q (w 0x14742b989e9193a 0x8c0e24ac98c4e 0x6342d483dd0672 0x27fc11c85550616) (w 0xc2e313851d1592 0xc2c31384a31439 0x186a564c3ff000a 0xc2c251862705d2)) (q (w 0xba257dc00507fe 0x2c9e00283ff0616 0x64438080b50fad 0x282c4ff870182fe) (w 0x1425188751592 0x165c00389ca9677 0x1fa427983390046 0x2c9c48d85bb1676))))) (q (q (q (q (w 0x27fc56486270a3a 0xffc18584a310ea 0xc2e57d857b000a 0x1344265816f08a1) (w 0x189c1ee84190bc6 0x11461ff84a30616 0x11441c8870109f1 0x27fc505830b0aa6)) (q (w 0x147456484a310ea 0x14c43b2430b800a 0xc2e002830b0723 0x1d62228c3910009) (w 0x134626e84f70322 0x114420c80c90e2d 0x13ac05987c88193 0x2d14123867106de))) (q (q (w 0xc7404140b387ca 0x28cc2f783710107 0xf945a280b30d36 0x32427d84e10062) (w 0x1344381830b0eda 0x1c002851d07fe 0x3264998004800f 0x12242b64007800e)) (q (w 0xa721b7c6c706e2 0x30841b7429d90d2 0xa7438180b30106 0x13ec228858b07fe) (w 0x2104185876d168a 0x137420c88110e2e 0x1c002851d0192 0x25ac002400787ca)))) (q (q (q (w 0xbb2003c0070107 0x18bc2f340b3839a 0xe9a176c5450193 0xc2e089811101a6) (w 0x2f121b7c3c908dd 0x154028864d074e 0x754274430b8616 0x13a6169828888df)) (q (w 0x299a27bc0f10019 0x17922b6c5d90936 0xe2c46745978a7e 0x1784388438b893a) (w 0x19c651382a68bcb 0x27f43fb8c4d03a1 0x142234dc28b04b2 0xd9a363c1ff040e))) (q (q (w 0x1d02197c369065e 0x1d6639a8701800e 0x31f23e4c4470882 0x1fbc3af4497892e) (w 0xb1c368865d0eca 0xbda3f4c47d088a 0x1cd43af87f78a4e 0x1e0c648865d0eca)) (q (w 0x1cd23c1c7410896 0x1d7c61e84450fee 0x1c5c22689251532 0x12cc3c186f701ae) (w 0x2ecc3b647838e82 0xbdc39a844513ca 0x1d7c3b287570966 0x147429e85430a8a)))))) (q (q (q (q (w 0x1d023c1c7410f06 0x1c0a3e8c7830fa2 0x64c26887f7950e 0x1db4296875709ba) (w 0x2bcc38b87a105ee 0x1d7c29e844d0ca6 0x1bdc259858b1222 0x1d043c187350fa2)) (q (w 0x1d9445a865e8fa3 0x1d0439a83e50fa2 0x149c454465f8f06 0x1db42af87410686) (w 0x1d9432e875f13ca 0x12cc32f84450da2 0x244439a465f8f06 0x194c3af865f019a))) (q (q (w 0x14745d347838e82 0x27942f687650eda 0xd0c3c184450da2 0x1d0425986530ebe) (w 0x1d7a2f6c65f019a 0x334222865d1756 0x1db42598c3d0cbe 0x11163a085ed0c46)) (q (w 0x3ec26887f70e2d 0x14b43ab84dd0326 0x244417b875f0a3a 0x197c06684450e6a) (w 0x18b42598c3d0f42 0x1d042f686230eda 0x1974333873485ef 0xbdc37b844b1922)))) (w 0xbde32f80cd0e82 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,123703179010133),(4,1040455223477985427),(14,7674764375102714142865),(15,9372026980363983577262),(20,990910679572848773),(21,8560320698774942154901),(22,127008962437301),(23,1008923427472842905),(34,117661570228367),(44,31435871731116694447521808),(50,1013428675696337044),(64,57180443811892),(65,126451958079573),(69,9408970008105223291046),(70,103366241140884),(71,860288146155643045),(72,70126147164347284642439316),(73,14161494171),(74,64382384295483154940240019),(78,1824004580007124998),(80,1085494517078352022),(81,50583239565331),(89,12886450351),(91,212951378718396210410770571270),(99,98966248267911),(100,1121531563320606913),(110,53332622876737),(111,84023517582450822507331602),(122,8302021240249244057753),(125,9187519004480456024215),(140,77077544414117043620905126),(142,110016382124033657992216644),(150,4685981960860726591535),(151,27808430148951556166459412),(152,53332421533776),(155,3763527634444456501268),(156,125906699346101),(158,51130982113313),(162,141303419248704),(165,999887088206897294),(166,100615448477828),(201,1080991469287522437),(203,1031427680908771462),(207,88255274563518880117104644),(208,252570296601189082355875618862),(215,29138735996936),(218,508963937866604583),(219,572019281391935567),(220,616559125415038340758349267030),(229,4648867771589669011500),(238,10773348928149528936452),(240,4169459613796068098093),(241,12819292332),(242,12819341489),(245,864796143963750548),(246,136905372664001),(247,572019281996030039),(248,70126147164364877029589126),(256,30239925592079),(258,1013428123927232660),(261,77078282337941882249027756),(262,247727118711201797),(264,1107986125795016852),(265,1148555360443572417),(266,633902377990552206066352316566),(268,5172633493308612027649046307143830),(271,123708011634800),(279,16174760113),(281,1148550411634352305),(285,869299194305134737),(296,132506252222647),(304,12282159236),(321,74357129229051205103542439),(323,104465886920854),(327,382835107532316694),(328,8560329705974398378119),(331,1837537925454864445),(332,441397847687389234),(334,8892375605650516508853),(335,119859452272786),(337,2398355985746165424149),(338,1108009767241474203),(339,3542202753600629358668),(350,36573806527539157284364295),(359,2361467000100808409132),(360,9408965508355497582782),(361,106115691372716),(362,12953575596),(363,972865490711117847),(364,9076667379610174193814),(367,972883632652992648),(370,118478567708927282362368006),(371,140200551833772),(372,17114325164),(373,76775645023141753464963222),(374,136905708413121),(379,16711950550),(385,9482734445510197125286),(387,1148544911525994674),(388,140754200477925),(389,1842018980529963033),(396,10847144912743133528070),(400,38085000704551694606196761),(405,255033179546521786635035754500),(406,454914145603756037),(407,97926828761958441661038596),(410,1148541614467752086),(415,53332153065494),(420,463918594066161671),(421,98531291680774055686422596),(423,9076798001593970188423),(432,3579082728196762968084),(433,3874208115377978941460),(438,1576329145255452749),(439,53332018831392),(440,224306412503116),(446,628947897750361596845895303334),(451,508962289404715020),(453,9445746394417134674080),(454,9445818464106941358256),(456,16107118697),(458,14228693133),(459,1148555359436914863),(461,1116976278525354005),(465,468430992672677956),(467,1842018978516606982),(468,69826572378191),(470,1107986125593690175),(471,161084493905996),(473,62568921720526574835605640),(478,391858251249369095),(483,1837530776884461600),(486,4169459613798752854093),(490,1008889885857849365),(496,594278926303732231058777817224),(504,14351972260597132320786),(506,1319610221861216265),(510,9187550532977523703905),(512,27808430148951558582378502),(518,70126147164367078200475797),(522,36558090557328451447163292149483708558),(525,4058752127208572772435),(526,70126220505421030774726681),(528,51683154124822),(531,999917329071923353),(532,53332018872340),(535,999917878962077846),(538,32988906012697),(550,1121523315171057814),(551,4169432591651031146543),(552,131949516218453),(557,279805884713302022934367354884),(558,118761551470739),(561,999917878961578119),(562,67103352950438941372235908),(567,3984965149814423953453),(571,77379554490087315307290784),(573,69826371084375),(583,106115624304785),(584,12913288357382778961998),(585,9076811514592278274246),(587,9445746396066469290144),(597,8486470664936548933766),(599,572017629976780822),(600,382851053470777349),(614,8302021240249244057760),(616,8560329707623464476804),(617,1787958190802116614),(618,77380144799408472895103136),(621,213861857525859),(628,9076667379610442629286),(629,1324114371378864147),(630,35735805804561),(631,71637304308265030409142420),(632,468429892758446116),(635,968358042658816132),(645,4649007398023202455628),(646,53332153114677),(650,8560329682328992096343),(652,140204444623077),(676,140200014872726),(679,544991085618315332),(683,9408924972660920164535),(684,8560320698774472466596),(688,34156250045217882449068076),(689,9445881518900375175340),(694,9408852906269715611783),(698,279805884492008676086373818416),(699,74357830281905344559308966),(705,1148541613930717359),(707,1144046262788145343),(708,628946386297930151885222052014),(715,1121528813736173783),(718,9113736533434378395812),(719,127006345191602),(720,77380144857964065217847501),(721,77380661380308378211303600),(722,8892402629997059768496),(723,77380661380308928101482672),(732,1130507972356915350),(739,70126220933327874010955926),(754,1112515566226948150),(756,140754200223897),(761,1107991623890297013),(764,9076816018191838306482),(766,3320796782121629925382),(767,53332622712849),(773,9482775003198496850098),(774,131951059804241),(779,8486430124843791212694),(781,1153061708313116862),(782,15301517381),(784,140204444623079),(792,1819489987813892140),(794,382838957635182617),(799,213856219611140),(800,391858252256043033),(801,216055242866692),(802,218254266122244),(803,414377898519330836),(804,213858904293420),(805,222652312633348),(806,224851335888900),(807,3984965149814021595204),(808,9261373541367915528358),(809,17181909223),(810,3186967),(812,3252503),(813,100616454529047),(814,16711999704),(817,3252517),(820,3186983),(822,3252519),(823,31435871780660138572193801),(824,29017724939481407440912404),(825,216057927548972),(826,4132561614353581309996),(827,217707194990636),(828,216060075294796),(829,222105241501740),(830,224854020571180),(833,167681563672652),(834,53332488495121),(835,572019281593294913),(836,69827176046639),(837,1040435979809554582),(838,2109618216107587199033608698953798),(839,3318085),(841,3187015),(843,3318087),(844,222657145061452),(845,9076883577682129248406),(846,217709342736460),(847,824242854582960260),(848,3006815),(849,3318111),(850,81920126525522),(851,18135842856281024290144260),(853,77380661425339424266764448),(854,2292184663457042560691373179519020),(855,1044962122311188663),(857,123709554892935),(858,1085493417164054676),(859,1148555906575147156),(862,4021840609816753848364),(865,32989040254996),(866,99516809379987),(867,468430990793498671),(868,125906229297299),(869,1153061707239055513),(870,508942495712141344),(871,72846340961463739788607638),(881,98966247743509),(887,572019281996038231),(893,1148554809681133743),(894,1121531562716471449),(895,10268852361),(896,123709420413013),(898,292763115857379348),(918,8855464092651978825812),(940,123709421158521),(951,56631157776466),(952,968378385771700374),(953,51682885672982),(954,69825297276990),(955,53332622811168),(956,382838957366747161),(957,9408879927867479834831),(958,3837386676579804168214),(959,1747451633954234372),(960,450407795855368217),(962,1071984270166614182),(963,391843406298685460),(964,572024230469492798),(965,53327991848977),(966,67624126308374),(967,860239211713191958),(968,34088551882774),(969,1153058409174171829),(970,9408839395470833500310),(971,1148536666665402521),(972,17114800369),(973,136904768675993),(974,10268893316),(975,35737819324441),(976,141303955062848),(977,468418346409467921),(978,10805313600),(979,1013428673683046536),(980,495453140528439366),(981,1148553160883421371),(982,106115557138606),(983,13745371906055),(984,1085497268072390820),(985,4464621033075656753200),(986,7969682573058013659200),(987,9445859000900493254782),(988,468430991934496847),(989,106115690905654),(990,140200014823574),(991,29139474259987),(992,140200014921878),(993,118210453495986),(994,572017632124526614),(995,1153061705292841113),(996,123709622001785),(997,2213847997219260760069),(998,572024230469156911),(999,8486529217774857560160),(1001,3763572688034460000275),(1002,106115355779246),(1003,30240126828564),(1004,3320765255823988736044),(1005,77078245457959033134047404),(1006,140754200305879),(1007,118209782366343),(1008,117110606307475),(1009,117110136283270),(1010,990910129817165977),(1011,1148522370866495638),(1012,75263934310263658839023671),(1013,8191322752061286047894),(1014,123709488275639),(1015,572019281996005438),(1016,106115020243117),(1017,1044961021927006341),(1018,1071984270166769847),(1020,118210453495989),(1021,571992890495336480),(1022,123709488152729),(1023,69825498669118),(1024,116010759012502),(1025,869278850655256599),(1026,1148536114761842854),(1027,382843355748802585),(1028,140204444418241),(1029,1153054008711561376),(1030,968374537145335958),(1031,9482774999350541475990),(1033,571992890495352870),(1034,9408915964910768808070),(1035,414377898989232148),(1036,38085295888482371839295534),(1037,4685909891719199383577),(1038,1153054008711504025),(1039,34155733464294335283650564),(1040,2140029502323630850052),(1041,100061262913589),(1042,91812912341014),(1043,32989040255012),(1044,8855464099249048592480),(1045,572010484829143110),(1046,123151141478453),(1047,53332018855968),(1048,47834460635158),(1049,468430989786751023),(1050,34088551882790),(1051,508962288934977606),(1052,136905708314840),(1053,9224412492627606724791),(1054,8523409190731657134287),(1055,571992890495377446),(1057,53332018872373),(1058,3726688205987186515988),(1059,869291495843684413),(1060,62128917299232),(1061,1026926273861558336),(1062,62128917282848),(1063,508960090381361177),(1064,9445818464106941382829),(1065,9408961006405808742613),(1066,140204578291884),(1067,4685909891719534927897),(1068,55531511914516),(1069,62128917225537),(1070,62128917282841),(1071,1026920776303419446),(1072,53332622876704),(1073,141304358772848),(1074,103366375415972),(1075,544991085953859592),(1077,382836208453320729),(1078,38083524775852071021019158),(1079,1044961022798503973),(1080,53332018757652),(1081,508963939007643716),(1082,1148550411634614494),(1083,1121531562716569753),(1084,391843405627465735),(1085,141303955308656),(1086,122105234316143551899140102),(1087,50583239688217),(1088,53332018757657),(1089,62128917225504),(1090,99517749108884),(1091,382835108740366361),(1092,69825297104947),(1093,1823975442948964358),(1094,4169419075903608242180),(1095,53332018872397),(1096,30240126844950),(1097,972894631594008597),(1098,572019281593335895),(1099,391851654179504153),(1100,117112149426308),(1101,567488191759032366),(1102,1148555359906676919),(1103,77078245480472634096861318),(1104,136904768676053),(1105,609121813218970453612662358036),(1106,972895731307806868),(1107,9224480046622218576019),(1108,4058752127208035762198),(1109,140750441848977),(1110,508963937195335697),(1111,636364051456599911014700556424),(1112,572024230469492830),(1113,1035933475532513344),(1115,8781695141205171814550),(1116,8302007727800624390277),(1117,972895730301067411),(1118,9408965501208202059959),(1119,9445881521099733999806),(1120,495453140528439334),(1121,38387564205351728073662512),(1122,1144046262788087982),(1123,38387490413869084560539692),(1124,468430992404308006),(1125,75264044945690459179786372),(1126,1148550409084117152),(1128,77380144799408473029337248),(1129,609136323133165828765366542398),(1130,69822476669742844266422359),(1131,972865490711134341),(1132,6510329873),(1133,138000857333908),(1134,468430991934283783),(1135,56631157776406),(1136,3763342978061292322820),(1137,9076811516241478590614),(1138,103366240837765),(1139,1080981565830127687),(1140,56630687973398),(1141,9076843046387410083975),(1142,292764215503224854),(1143,124807187701924),(1144,14905478154053499658272),(1145,124806717800596),(1146,968391031027835033),(1147,495453140528324646),(1148,8191210148874247389329),(1149,1071983720075411639),(1150,123315119582654135857242190),(1151,9408852906269715611798),(1152,55313890842610679671480414),(1153,4686017992406793510960),(1154,13221855373),(1155,117110270763141),(1156,544992186539229222),(1157,56631627538470),(1158,468429891281559557),(1159,1153045212618424492),(1161,62129185644621),(1162,140200686092433),(1163,1085494519158989007),(1164,106115154362518),(1166,69272856854552),(1167,1085491218207908000),(1168,968391028141875336),(1169,1148550411231920273),(1170,140754200363191),(1171,1787980734951243780),(1172,4169401059305471877175),(1173,614085967227608368365580763284),(1174,100617461858437),(1175,1026920778719633462),(1176,131956697145449),(1177,15301812329),(1178,77380661425339424065429681),(1179,1153061707440644289),(1180,103366241173637),(1181,3136320334185749331972),(1182,508963939007627272),(1183,140754200223957),(1184,14646962506250328260612),(1185,9187514498681872752846),(1186,1121523316177797284),(1187,212944427136656475319624056836),(1188,3173083187703512612868),(1189,4021840617514677665836),(1190,47832917008403),(1191,34088551653395),(1192,38387158331941710465277956),(1193,53332421550148),(1194,69825498669088),(1195,463918594536169494),(1196,127008694263961),(1197,222652782518278),(1198,572019281996062790),(1199,69822679752751),(1200,508960089911697440),(1201,1787959290313760772),(1202,69825296998447),(1203,1639371844329504817),(1204,118209782145156),(1205,15436030057),(1206,1004420927289540672),(1207,468430992672219143),(1208,3837386693622905561120),(1209,544994935452770340),(1210,30528771529027800646492180),(1211,468430992672809039),(1212,14967038078),(1213,486445941273698372),(1214,1783495277937410080),(1215,27203708975691972105781252),(1216,69826370822199),(1217,141295700803648),(1218,9408924972110560370878),(1219,468430992873545735),(1220,990910129817288852),(1221,105016044560416),(1222,468427692124086289),(1223,123314012674413176684134432),(1224,631424987049895369756034728126),(1225,959366236432646278),(1226,74357129229057801099329671),(1227,468429892288651341),(1228,69826370846779),(1229,8265123248502197600404),(1230,60480052568151),(1231,9408947493957323702462),(1232,9076798001594171441302),(1233,50583642480708),(1234,9408947495606255362220),(1235,8412688192243149996164),(1236,1026939476591943827),(1237,15034196175),(1238,53332488609824),(1239,132506252222645),(1240,1824027674583752780),(1241,1783495277937418316),(1242,1121517267924459668),(1243,140202162446514),(1244,1040437629077045420),(1245,4990022472863264538348699038982152),(1246,8523395679932774531204),(1247,140202162446517),(1248,468427692862636064),(1249,4649007398023202480204),(1250,4685909879623900143638),(1251,3837386691975785865248),(1252,279794095952413711136064724998),(1254,463906499438460975),(1255,17115575176317557277088818839498670084),(1256,2089231806845254059076751080964100),(1257,311994743623349231121865490508),(1258,382843355815747604),(1259,631423777459952433327488295118),(1260,88255422209552704338296836),(1261,131407076188294),(1262,1013431426489106636),(1263,127008022995127),(1264,8302007727800893161668),(1265,62128917299292),(1267,122601385640006),(1268,1148550411634614491),(1269,609136020865042665324292497545),(1270,8191327264458147291289),(1271,7969961814377993674887),(1272,609136020532996765652402487430),(1273,74357424381469327717720198),(1274,9187514495383337353363),(1275,62129319985231),(1276,35735805788177),(1277,70126220505421030774784055),(1279,126459139006569),(1280,222105711386670),(1281,55312193634059060834254911),(1282,8892375604550803300525),(1283,436884902009765913),(1284,140754200436967),(1286,125906229338259),(1287,9076770979996407218326),(1288,74355948493304299130757207),(1289,55531511914521),(1290,1121527164602982497),(1291,1080963974248079414),(1292,4132561614353581309989),(1293,1842020078028251140),(1294,9445881516150320717996),(1295,9408965514402811355326),(1296,55531042127892),(1297,8818052631171032424465),(1298,4686017992406457950253),(1299,52232909922324),(1300,9224480049372071608498),(1301,990910679573217413),(1302,53329870921750),(1303,436884899660742676),(1304,62128917282881),(1305,549493036112338997),(1306,572010484829167681),(1307,14905541230836763295776),(1308,14905541230836763238432),(1309,125906699329684),(1310,9445881521099398504670),(1311,140202162692249),(1312,9445881514501254799550),(1313,35737685082132),(1314,8191286718314249896081),(1315,46733606707253),(1316,8523368657784918950023),(1317,140203907358873),(1318,508963937866588197),(1319,9664471121),(1320,1153061708313141438),(1321,3689610048812018343940),(1322,17593863929873),(1323,9076770979996205965462),(1324,8302007716801951219860),(1325,9187478466036428349572),(1326,84122707067025),(1327,4685909879624235933721),(1328,436896996301938708),(1329,972894631594926228),(1330,8449622214436684669076),(1332,1013431426824708302),(1333,9076838537839242788999),(1334,140203907670241),(1335,2140065532221906542598),(1336,572017631654699070),(1337,986407079945396372),(1338,1130525566757953671),(1339,35738289143833),(1340,9076622334260735811609),(1341,140204444549313),(1342,222105442885678),(1343,9445746397715736690841),(1344,77379554490087314971697305),(1345,571992890495352854),(1346,1044961022799683717),(1347,4685864843627626668057),(1348,508967238012248081),(1349,131957301805245),(1350,999917328870719671),(1351,1044962122512638085),(1352,218254735982601),(1353,53330676531260),(1354,609136020754362200886062203014),(1355,508967238012510256),(1356,136904768684215),(1357,752158319288533062),(1358,1148524020133838998),(1359,127005875388566),(1360,14610330268667235426382),(1361,14942299601101434576972),(1362,972885831676248197),(1363,1121523864859762841),(1364,70126220505415531740192793),(1365,1837521980522930254),(1366,972861642218995745),(1367,125906363785364),(1368,1148533915738488982),(1369,572019281593294873),(1370,2089249138005804045390101610545156),(1371,125907034923189),(1372,12953534641),(1373,132506654728328),(1374,1040435979809603750),(1375,824255499839012999),(1376,69822218338743175975985174),(1377,9408924972660920205478),(1378,38386715538020300621275180),(1379,454899300049502253),(1381,70126220505415531538866201),(1382,131956831363177),(1383,252553672100133310997723234308),(1384,104465886920857),(1385,999917878961954963),(1386,1769943792292634630),(1387,1013428673683030152),(1388,423386197420032007),(1389,544997684701659216),(1390,1031444175731146949),(1391,117110136520837),(1392,436884902144081945),(1393,35735805804564),(1394,106115154436246),(1395,116010624778388),(1396,8892371075655764025431),(1397,468418896635412488),(1398,68916446482411162749247630),(1399,9261373532570816012438),(1400,140204444491991),(1401,140204444549345),(1402,9187523500931043066009),(1403,544996034964398118),(1404,508963937195270151),(1406,69825095983126),(1407,1085494515601817736),(1408,247607655189311302961954177030),(1409,51682885427219),(1410,29319882625419318772744236),(1411,689133765914558518),(1412,117108257235078),(1413,972865490711117957),(1414,1153027619291398205),(1415,544992186538844167),(1416,53332622876697),(1417,968379483134885942),(1418,454892702778163205),(1419,100616522317956),(1420,35737819324436),(1421,463918596079673369),(1422,56630687506451),(1423,140203236188313),(1424,1040437629076996246),(1425,274748717414916102),(1426,84122438541444),(1428,436896996302168089),(1429,391843405828882440),(1430,54432000286740),(1431,118207768879236),(1432,116560313360519),(1433,17531121683042881780203526),(1434,508963939276308557),(1435,468429893093924934),(1436,47832447107091),(1438,7969961813278951940243),(1439,8301994206003069091976),(1440,127555161342085),(1441,30225359338372845508116486),(1444,77380660763244850986803225),(1445,9076843046387410722951),(1446,127008962699399),(1447,1783478785128718412),(1448,1677901841),(1449,1107989974220112022),(1450,810731505945059460),(1451,8117526774614708363397),(1452,1153058409375506585),(1453,391847256133115929),(1455,130857387729079),(1456,4685941425714630418487),(1457,1148550411634647206),(1458,9076766458802244731033),(1459,972865490711109768),(1460,382835107062530056),(1461,1035911484024823841),(1462,8301994206003068993669),(1463,7969952794534355206277),(1464,62128917159968),(1465,6510190624),(1466,423386197419933721),(1467,391843405828882449),(1468,3210048751038498021398),(1469,62128917299225),(1470,549711271242537766875483488391),(1471,62128917299265),(1472,7969961814378463568008),(1473,28715308994614063085436932),(1474,896278455032389712),(1475,14905478154053365456928),(1476,391851654649405465),(1477,1837521980321570894),(1478,314470926191642830306598723639),(1479,1819516376227176480),(1480,1315079681447600149),(1481,968361891083747464),(1482,968378385771577497),(1483,140200014823577),(1484,436884902143983641),(1485,118210252169382),(1486,1842007985816510510),(1487,572013783833829438),(1488,34155475169369098644021280),(1489,126457663250599),(1490,38387859393796452441759781),(1492,14905478154053029838880),(1494,97926828761958442332684358),(1495,572019281593294880),(1497,572019281996062807),(1498,495453140528382039),(1499,30238717452295),(1500,34156176249234388490338350),(1501,116004651442196),(1502,126457663250575),(1503,17114986961677228093904426061900455940),(1504,1153027619761291424),(1505,17531453733450004876681220),(1506,247715573369307155),(1507,572024229798355023),(1508,8302025743299115614368),(1509,1819482839713095684),(1510,69825901322327),(1511,3173110225794890932244),(1512,468427692728123400),(1513,69826370871355),(1514,14610258203372723290121),(1515,896276805966422054),(1516,508942496182009901),(1517,4169459613797343174701),(1518,508967238012370989),(1519,1026926276277772352),(1520,3763397025106856566790),(1521,57180980633668),(1522,108308875436111),(1524,1144040757646008425),(1525,1035911485299957784),(1526,554003234286264358),(1528,72844496039353440988627078),(1529,1463717709329129476),(1530,252555787978603578828037079044),(1531,7969952790685863182469),(1532,116561924366473),(1533,4169432579004164341805),(1534,53332018733109),(1535,1787975784867209222),(1536,508963938873499696),(1537,441403896880578610),(1538,2398351474449956642822),(1539,463922444504342535),(1540,572024230267854903),(1541,319793508372365332),(1542,34154552728566126377877510),(1543,4169450606598088564753),(1544,6752310062980900307046),(1545,4058752127208035393543),(1546,436899746759057433),(1547,33249297426088228964261943),(1548,38387232159450402956697625),(1549,1148524020133937302),(1550,72544035543912610829885504),(1551,4685936918815998222391),(1553,572019281391763503),(1554,1148550411634647238),(1555,9408695262138332397718),(1556,1010193228048634083570570797104),(1557,4021840617514677608492),(1558,69825297080375),(1559,1031441424804364421),(1560,9445881521099398504638),(1561,9076811516241478590662),(1562,5192928280801130306443336580513926),(1563,51131653275669),(1564,9076798001593164415059),(1565,105007051874326),(1567,1148544910854865062),(1568,59380540940373),(1569,4868370109736605151514842136494226),(1570,74356280566225577106915463),(1571,1819489987679658030),(1572,468430992873914404),(1573,1085495068914892973),(1574,132506520928429),(1575,10773348932547776913412),(1576,8560329707622524969126),(1577,46733271162933),(1578,572019281593229374),(1579,9408884439714182652111),(1580,17593863946245),(1581,4649007399672469897292),(1582,8560320698772526252165),(1583,1148550411634647175),(1585,19647332212725034982252566),(1586,7896071221203576725568),(1587,1044931881714466950),(1588,136905372737751),(1589,35737684877334),(1590,106115020210324),(1591,572017630178107414),(1592,572010483352567863),(1593,495453140528062471),(1594,50583239294995),(1595,2361444477154332344336),(1596,66528037494869),(1599,9187491980683735875782),(1600,55531847458841),(1601,1148554808607285441),(1602,9408911456361728368806),(1603,1040453574210543748),(1605,29140346839060),(1606,117108257235081),(1607,972894628239057046),(1609,77077913376038260135559344),(1610,1153061707440439407),(1611,508960089911599129),(1612,127008022913202),(1613,1085491219885859022),(1615,9076798001593970114713),(1616,9408924972111030304974),(1617,14462706751190205644806),(1618,9408965510005369061569),(1619,2555823798538430366061444473651232),(1620,2619698896935045136423),(1621,896276805966422117),(1622,69825498677327),(1624,27808614647920792275402758),(1625,118209782268051),(1626,76775977105064730251927744),(1627,1783495277937262624),(1628,38386973864470734786674697),(1629,160950945708053964401347338262),(1630,1121518367771648213),(1631,972895729965277320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722804,get4 s2722804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157c3f48cab18fd 0x31a43b28af10eda 0x1fb438b444587e6 0x1f743d084450897) (w 0x19743af851d0966 0x174c2f585430eae 0x10ca222c2f7087e 0x10fc2e9833d01fe)) (q (w 0x25c49686e28867 0xf8c3ef800d1442 0x1c5c21988bb0b96 0x1cd43d4833d020a) (w 0x2bc43b6855f088a 0x17ac28e85430eae 0x19743af8c690eca 0x10ce17b85d3087e))) (q (q (w 0x28822f6c5ad1811 0x1cd421985ed0152 0x12cc3ee87a1088a 0x1d94578876d0abe) (w 0x17ac2a1875718d2 0x10fc32e875f0ba6 0x157c544443385ee 0x18c0768126888b)) (q (w 0x1bdc22286df02f2 0x1e8428e875f0866 0x17ac32e876d0eca 0x10fc5788c690fba) (w 0x5e625982f70ba6 0xdaa17bc0570dbd 0x118c23244338c3a 0x21414c894e888b)))) (q (q (q (w 0x1984324863f049a 0x25ec00b81df13b2 0x6f2042c4d91892 0xa660c88ab71572) (w 0x1d62231c5010f89 0x45437f845d167a 0x227c08c41158f92 0x11963e48ad68233)) (q (w 0x1da2291c5230ead 0x122f6c179000e 0x25fa1b1c76906c6 0x12f401d839f08d2) (w 0x107c3bb84bf0ee6 0x2b42f6874d07ca 0x4441af8830873f 0x11fc4c780051436))) (q (q (w 0xd8c056839f0906 0x1da42f6874d07ca 0xd8e2f6874d02b6 0x1d321cfc4510ed1) (w 0x1db420fc5ed146a 0x20e041876888a3 0x27ec15f816d1015 0xd8c37b80050a3a)) (q (w 0x20c2f6874d0ed2 0x1144393881d0e2e 0x1db41b186f7073e 0x334352892a8107) (w 0xf941ff84190ee6 0x20c31c876d090a 0x17b43a683630dee 0x13f444787d28107))))) (q (q (q (q (w 0xf9406c8b391062 0x3743a6439f800a 0x32c2228c7270bda 0x11fc1f280db08e2) (w 0x1d342418769073e 0x100a1cfc4510bda 0x141f2847106b2 0x17b43a6839f1062)) (q (w 0x1a6c4ff43598ed2 0x3ac58f82ef159a 0x141ac87170bb6 0x20c1b186f70ed2) (w 0x18a417185a286b3 0xd644b583910482 0x24cc3b480050106 0x273a041c769000a))) (q (q (w 0x129c30c4359939a 0x17b441643638bea 0x1d7c3c98522873f 0xffc176862f0ba2) (w 0xe7c04080830e06 0x13740c984d087cb 0x149c296875f0eae 0xf94228c7650a3a)) (q (w 0xe7c040870307fe 0x2041ff845087cb 0x2c1a040c39f0e06 0x1c9a1cfc92d01ca) (w 0x1e643b683e5083e 0x232a040c0830102 0x1bf457a85bd031e 0x5e401785450d6a)))) (q (q (q (w 0x1b7c511861e8107 0x237c23e816b028e 0x4a42e786b7019a 0x2ebc37f876d024a) (w 0x1d9422e83cf0a4e 0x1c9c3af81610106 0x11243a6802f0cba 0x20e040873502f2)) (q (w 0xf9623f84731741 0xcfc48e88490982 0xf9220fc161079e 0xf3c42484c10906) (w 0x176c10843e582c2 0x107c06683e50e2e 0x1cd43a6802f0e4e 0x1d94082808104be))) (q (q (w 0x1bfc232441f8bf6 0x1cd43e4845188ba 0x1db222ec7690102 0xbc20f87270d0e) (w 0x20439a845d0e9a 0xe7c38b441f8eca 0xbc08a8b3e873f 0x2cc1178bf0822b)) (q (w 0x63c56f827304aa 0x4543ce80e900c2 0x20439a839f04ea 0x3a6041841f0ed2) (w 0x2aec4c8898b0119 0x1db44e986b70ebe 0x12fc23e84850906 0x293c260846b08e6)))))) (q (q (q (q (q (w 0x1d5c2c584650e9a 0x20c3b4841f0d6a 0x3a452e86df02ba 0x221404a41158e4e) (w 0x45437f82570fc2 0x296204ac0810e6a 0x3a404a802f0f92 0x20439a80830ed2)) (q (w 0x1ee1cc807a805f 0x1f5a041c03310f1 0xdda04ac8271646 0x54403e84a7071e) (w 0x169a074c3b300ea 0x1eb443241158c52 0xe3e5a783c682bb 0x11421ccc6450c9a))) (q (q (w 0x5e43b484470186 0xafc549439f8e9a 0x3b401787408767 0x30c01743c78186) (w 0x4945528444805f 0x11844d588f5078e 0xe7c25983f31336 0xbc3a087e50186)) (q (w 0x10f40178740873f 0x280c5cf402f873e 0x25ac1cfc343090a 0x107e4938676878f) (w 0xe44499829d12d5 0x265214ec02f0a3a 0x2fc352800d07c6 0x1d9411286df14ba)))) (q (q (q (w 0x8740e281bb0a82 0x1cd4040874101da 0x283437f8191005e 0x2dcc4e184c0844b) (w 0xf9c238816101ba 0xbc39a80810d4a 0xaa40aa82fe888b 0x1bfc1128273023e)) (q (w 0x1d040768a0d0322 0x89601787350102 0x12fc4a989c10a15 0x8940b4861d06de) (w 0x111452e86df149e 0x1d0414e897901da 0x176401787350102 0x1cd404087410bf6))) (q (q (w 0x2cba0b4c727005e 0x1b1437f4225831e 0x2043a080ed024a 0x10ca222c02f0e6a) (w 0x18c37f8a4f141a 0xbc39a829d009a 0x1cd404087411726 0x293c417429d805e)) (q (w 0xbc39a815514ba 0xa7408b8433853a 0x1d0422284410e9a 0x45e01787350102) (w 0x2043a08b2f0865 0x45c0c7802f0e6a 0xa74102874c853b 0x1d0408b818f165e))))) (q (q (q (q (w 0x45e01787350102 0x110c3b68ae70f2d 0xbc39a80810e82 0x6e2102c1170ed2) (w 0x1cd40408741044a 0x81408b8769005e 0x48c5858b2e8373 0x17ec31d820582da)) (q (w 0x17a422185450372 0x45c3b481790f36 0xbc39a80810e82 0x6e630e8408822f) (w 0x293a112c84d0ec9 0x11c40aa84c102d6 0x1d3214ec02f0e6a 0x3408d829d0d66))) (q (q (w 0x46e08b80bf0172 0x8fc03582e301d1 0x2334112815f0dbe 0x1d34238800d02d2) (w 0x49c22187690882 0x1bfc05f8b2f0236 0x2043a081170172 0x17f2074c02f0e6a)) (q (w 0x32b40b4c3e707d2 0x3a43b686a50812 0x49c220874d08e2 0x1bfc00680310236) (w 0x25c05f80b9165e 0x1cd40408741022e 0x5a4202402f805e 0x94c40640318812)))) (q (q (q (w 0x1eb418088f8817f 0x39c1fd88fe81d3 0xfc55f41178882 0x2f1208dcae5001a) (w 0x3154494416992b6 0x19fc08980530452 0x2804324864b12b6 0x33c3fd87ff12be)) (q (w 0x271415682b501a6 0x896163816714be 0xda214ec52112f5 0x1b0433c8a9115d6) (w 0x105a180c56f0d7e 0x2a4408844338666 0x161442a861e888b 0x96c62e800c88a3))) (q (q (w 0x14dc5a682eb041e 0x6ac26e8b5f003e 0xd44050420f81fe 0x32cc5a0800d0202) (w 0x28629d81ab0482 0x187a175c03f0299 0x16c44ec445d8b72 0x44c510805507ea)) (q (w 0xf8c4f3861e88c3 0x215441d44658b86 0x143c30f446983a2 0xf0c25f44a7886e) (w 0x13f652b86168787 0xbf40fc81fd0a11 0x66422e41fd8d8e 0x176c28185070aba))))))) (q (q (q (q (q (q (w 0x143e162864888bb 0x20dc510833d1871 0x11860ac84608a47 0x612296c0d30f5d) (w 0x222c500418587ea 0x16440ec8c7687eb 0xee45de456f8b1a 0x168e45787ac8b0b)) (q (w 0x46a2d3c7ad0e05 0x2abc483815d017a 0x187a08dcab71572 0x236c2ae876d0b7e) (w 0x11f420d8c1904de 0x237c1a18097057e 0x1d7c595895711d2 0xa640dd8537009a))) (q (q (w 0x2adc55c819101ae 0x320aec02f0dee 0x2b7c3d680bd034a 0x9fc122826b04de) (w 0x1bdc06b815d0332 0x1b220aec191005e 0x714020800d017a 0x57428e87f30532)) (q (w 0x5760c88ab71572 0x1eb463687e11325 0x131c2618414834b 0x1b7c0be806d121e) (w 0x10644d48b5108a6 0x1bdc0ae80d70bc6 0x31b411581cd005e 0x984143429987ee)))) (q (q (q (w 0x94c48387f105a6 0x57408d871687ef 0x2a84180411b8322 0x243430083eb0c8a) (w 0x10942118b1d0756 0x225c0cd8b891152 0xfdc38b80d70692 0x25ac1a1811b0eae)) (q (w 0x57601786f70ebe 0xfde36f809716ed 0x1bdc115823f18da 0x4ac0a74415805e) (w 0x55c36f806d0112 0x1e1c0aa830f0f5a 0xfb415f847d01ae 0xbc37b8099049e))) (q (q (w 0x269c26484528113 0x9b451d818f0b96 0x554086809704e6 0x4ae2f18311061e) (w 0x1db41d4860111f9 0x1d340a2862b0eca 0x2edc548864d17aa 0x93e06b82f30222)) (q (w 0xa7c2d184c714e5 0x3a40a78103007e 0x93c0ad874d00da 0x9d404b80a50532) (w 0x1d5c3d6808908fa 0x2d4436f8171062e 0x1bdc06b84190256 0x22615f8415005e))))) (q (q (q (q (w 0x13144828093081d 0x168c03a814f098e 0x2cac3a6804d00da 0x5c418b808914c2) (w 0xaec23e8b510dbe 0xafc09587ad0572 0xbc37b80d7082a 0xc9c27340758832)) (q (w 0x1f34044cbb911c2 0x1e341a285b3049a 0x25345c4828104fa 0x46c3ab80751766) (w 0x122401786f701ae 0x26bc3b285310916 0x1d63b684850e9a 0x1eb4636891507ed))) (q (q (w 0x692049c02f0dee 0x26e2074c1ad034e 0x1e3a081c2530fe2 0x1b7c049848f00ea) (w 0x31b404b810d02ae 0x40c38b80d70f5a 0x2caa049c02f0dee 0xf447080a500aa)) (q (w 0x13ec2128b751606 0x46e01786f701ae 0x86c04583b90089 0x175c170857f0c3e) (w 0x8ac08d847d00ea 0x1c5c04981cd03ee 0x11620c80e90206 0x6643af8343112d)))) (q (q (q (w 0x1140ae802f0dee 0x68c0d481a480eb 0x1140ae80750e2e 0x1d606789d0808b) (w 0x22e26e85331409 0x24e2eb85f50c31 0x17c412682cb0535 0x23bc206827281d3)) (q (w 0x46e23887348207 0x2b12095c2a103a1 0x320a7c775036e 0x11e4219415d9492) (w 0x3c60788a48834b 0x1cd20dbc6b70e05 0xa663a0824f8102 0x82214dc2e30621))) (q (q (w 0x8042b5819b1066 0x257c104429f859a 0xae6328861e8543 0x1e4413f81ff0655) (w 0x34c5c141ff848e 0xfa41f3801506f6 0x218408684c10226 0x11c405484291102)) (q (w 0xe84260401582b6 0xc464d6897485c3 0x1c0a193c0af0c8d 0x3fc3f5432b8ff2) (w 0xfde5dd84308773 0x1163a080450531 0x1342206c02f0ded 0xaac31a440f8a6a)))))) (q (q (q (q (q (w 0x2a9c2218298882b 0x26c5a1441b9532 0x106c37b442384ca 0x3ee07d844c8837) (w 0x24a214c1790e99 0x10ac07d4433892a 0xa2407dc5c90d5e 0x6ac2e8880f0c1e)) (q (w 0x10ae29e89251532 0x174414480fb050d 0x3ee29e8a990356 0xc0c226c1790c75) (w 0x24940d585d10607 0x70a244c53d0856 0x6ac2448b4105d6 0x231435785c9153e))) (q (q (w 0x14f421580fb042e 0x24940d58302842f 0x532175c5d10a7a 0x14f40d582eb1682) (w 0x1fd445b82ef0092 0x14f40d580fb042e 0x536312865281f7 0x28e207dc0fb0e2d)) (q (w 0x25a40ae42179362 0x340d8880082bb 0x282407d415d82ba 0xa442cd8c668363) (w 0x10a407d853907fa 0xbae38b8cb30362 0xbaa181c62f0e4d 0x1d040d58c990b92)))) (q (q (q (w 0x3ec38b8ae90e2e 0x23ac00642eb8852 0x6c4175887a87fb 0xc6207dc0fb0b16) (w 0x14e406441b1819a 0x2f413840c98ba2 0x11fc21040bd84ae 0x108621d865c85d7)) (q (w 0x40a215c59509e5 0x13cc4a283311516 0x2b3c13f410389ba 0x59c06b8b5b058a) (w 0x13ec055809b048e 0x35c517872701f6 0x9b2198c72701f6 0x2ce37d80b30b92))) (q (q (w 0x256c04682a9170d 0x44404b80510166 0x1d940b380fb145e 0x1c9c19887030c42) (w 0x5343b680fb01ae 0x64c207408d8eda 0x682059c53d09ba 0x12b4643414d83f2)) (q (w 0x36c00b864a8327 0x98c1328ac70c62 0x91c41a827f1672 0x174437e86f68663) (w 0x2da207c7350a7a 0xffc14c40b78072 0x1e6c37b440f881e 0x9ea207c40f0a7a))))) (q (q (q (q (w 0x2de123827d016e 0x26f2244c57d1481 0x39c4de448b89ee 0x2ec006448b8916) (w 0x1c0a05dc8d70246 0x102c277426d84da 0x79c034440b8b96 0xa9a034c07d00ee)) (q (w 0x320420740778bde 0x2cc39a87570852 0x1d020f3c7030192 0x79e32e81e70876) (w 0x3240468ab30ec9 0x326214840f03ce 0x13740c8842b1429 0x174438185e70852))) (q (q (w 0x32043ab41e78a7a 0x10ec20e87408857 0x18843b6842b0e6a 0x103c32e80fb03ce) (w 0x11320f3c53d0852 0x14f42e885e70192 0x40c05940c983ce 0x14f4381865d0322)) (q (w 0x40e21587348167 0x23405987410876 0x79c064840f0bf6 0x103a059c65d0852) (w 0x56c39a847106c2 0x10a4059840f014e 0x2cc21087408167 0x32618e8ac48167)))) (q (q (q (w 0x328a0f3c1991585 0x26c086436195aa 0x14f420e808c8843 0x2cc214840f01f6) (w 0x2ce160850e811b 0x3ee2db83ef0c89 0x2a5a1f7c6890b21 0x24e4381440f843a)) (q (w 0x16c44228886883b 0x1642215c0af0b66 0x158a226c56712ca 0x12944eb4495895a) (w 0x95c381437586ea 0xfbe2b383ee84af 0x3062261c8c305f9 0x240a262c3430a52))) (q (q (w 0x29c38244d183be 0x62438144ef82b2 0x9ae13587028313 0x1c0a137c26f0e05) (w 0x30c38142bb8576 0x9c613887028187 0x32a139c2730e05 0x2e438140cb84be)) (q (w 0x31606287028173 0x1c0a0c7c18f0e05 0x954381425384a6 0x6460c8870284ab) (w 0x1c0a0cac1950e05 0x84438144f790ca 0x143e47287028423 0x1c0a29ac8f50e05)))))))) (q (q (q (q (q (q (q (w 0x7ac3814539910a 0x14f6479870283d7 0x1c0a2b1c92d0e05 0x22ac381456b8ee2) (w 0x168e4df87028b37 0x1c0a2e8caaf0e05 0x97c59845e78fc6 0x17b65ab87028bd3)) (q (w 0x1c0a2f9c5f30e05 0x167438141398272 0x17f63f987028b3b 0x2d52300c91f0e05) (w 0x1f84381460f84be 0x188612f86e28c2f 0x1c0a0f8c1f10e05 0x97c06340918122))) (q (q (w 0x65e0cb8702818f 0x1c0a12fcc2f0e05 0x2fc381402d805a 0xbe0178702817f) (w 0x1c0a206c40d0e05 0x2f43814045808a 0x22e0458702817b 0x29da205c40b0e05)) (q (w 0xb1c3fd895f1402 0xeac153462382b2 0x6be02b81ae8c5b 0x18be2fb82550b99) (w 0x13d200ec01d0b4d 0x17644d0453d8a7a 0x19462af8c6e8c73 0x187a0ecc1d908dd)))) (q (q (q (w 0x1852182c615060a 0x11be2ec85f5094a 0x41c32287770d39 0x112c3a041078156) (w 0x129639a874d0897 0x91421ac4350ded 0xaa40d5859f15a2 0x1b7c5d9848f0ebe)) (q (w 0x16441bf83d31296 0x1064022847b0b1e 0x129438b87270752 0x1c5c393874d043e) (w 0x2b3400f8930843f 0x1c9c38b821f04a2 0xa0a00fc5fb0e9a 0x178448c87c30772))) (q (q (w 0x1c9c38b849d01fe 0x7c1ff82990e9a 0xb2416681fb040e 0x7e15f81f7038e) (w 0x20d2059c0b30efd 0x1a20e3c203040e 0x1802034c37307b2 0x11ac58241f782ea)) (q (w 0x87e0248c44840f 0x6562aa819509f1 0x2dd442b846312a1 0x946055848501ae) (w 0x9ca1bfc5bb133d 0x1b403d43b99516 0x5c42d3801d0462 0x1ee4b4856a803b))))) (q (q (q (q (w 0x1341b3831b1149 0x163a118c121067a 0xac4111826303be 0x118e1e989ba87b3) (w 0x308a23dc0af13f1 0xf3c56d42c98592 0x15ae22089ec891f 0x167e0ac888b0c45)) (q (w 0xd2a2ddc0af016d 0x6d45f646018d2a 0x300230ac55f07de 0x5421d0c3a117b6) (w 0x3e421b46238b0a 0xeba07cc5e107f6 0x6c0c383e7063a 0x2bc19384050812))) (q (q (w 0x20d401c8790864f 0xfee5ff8030875f 0xdee204837b025d 0x1802329c33d10cd) (w 0x2745e546018cf2 0x13b44fc8b0f015a 0x2b60548460813b 0x118605380b50dd1)) (q (w 0x5645db894f0b3d 0x33c445459f858e 0x197e1d78be08cbb 0xd6413c83ed11d1) (w 0xfb62ec849486b3 0x12562af8bed0f11 0x21d2333c4dd1899 0xb145e146798936)))) (q (q (q (w 0x244122827b04fe 0x34c31f409183a6 0xd418c4689819e 0x19a4344889116d2) (w 0x1c2218cc19f0cc2 0x205428b466988e2 0x1c38545178a26 0xc6234dc70d0e12)) (q (w 0x258c65b4319848e 0x44c0868b7300aa 0x1ace1e98c0e8d4b 0x9ba35ac16b1489) (w 0x235c59246b784ae 0x1b062e982ec8d7f 0x287a136c5c504d9 0x1afa355c6250d56))) (q (q (w 0x5b40768cbf13ea 0x27d235fc443011a 0x39e221808d01ce 0x1db40f781ed0ec9) (w 0x1d7c21484491012 0x1afc3a0808d0532 0x315c2e08ca483db 0x6645bc44a98952)) (q (w 0x35c2888513067a 0x79e19e81e68a23 0xdfc15f8b890502 0x175c2b980d70a22) (w 0x5360a688348d7f 0x7d214ac2951331 0x7c3e641f5847a 0x13bc0fd86a6847b)))))) (q (q (q (q (q (w 0x43417f803305f6 0x13be05382b30226 0x1bb2362c1590819 0x1f7a364c16102b2) (w 0x25bc08746d184a6 0xc7434e80311522 0x102451389f707d2 0xc762988b2d080a)) (q (w 0xc234ec66910b9 0x250a05bc0b7075e 0x16fc14146e3811a 0xdd62ec83748507) (w 0x2642274c25309d1 0x175c28b45bf811a 0x129e2eb84a68a2f 0x572232c5bd08c9))) (q (q (w 0x136415e415d92d2 0x14e4095826c857b 0x33c210412b8b8a 0xbf465d82fa84db) (w 0x14e60c884f48843 0x151445045bd8a82 0x1bee0d582868dd3 0x1bf617189851869)) (q (w 0x1c0e4998c5112d5 0x1d6611c818d037d 0x12402187718d9e 0x6a4499896b0e06) (w 0x3fc3b847738722 0x1dfe659800c8eef 0x1843bf40218042 0x1b3c2aa87b08eff)))) (q (q (q (w 0xd4c3bb80ff0042 0x177c26e8513076e 0xe44499896b0e06 0x1c0e2f08b648d9f) (w 0x18fc086814118e9 0x1fa31fc52d0d12 0x19e033823700be 0x29c15987cb09dd)) (q (w 0x13be3b986ce846f 0x56411b46898356 0x54403380708d9f 0xedc2638351001a) (w 0x11a42188a8d0992 0xe5c2df88bf0c3e 0x16e42e485cb04b6 0x6ac17785df184e))) (q (q (w 0x1bc40f6872280e3 0x161464f44c7811a 0x12b410c81510b86 0xd4c024868a82a3) (w 0x224210cc6af05a6 0x16c406b864109fe 0x9c6122827085a7 0xd4e26e853709e5)) (q (w 0x49a264c06116d9 0x234a27fcb670d3e 0xa1c14682bf0b92 0x177c0d58ac1019a) (w 0x1a7e00b81868d17 0xa1a357c18b0375 0x283a080c1a90202 0x13f62f083f309fa))))) (q (q (q (q (w 0x43a3b9c2b117b1 0x228201bc0370076 0x3cc27e47778a86 0x150c2e785ea89fb) (w 0x1e360308bf68f07 0x2a723c7c2430389 0x283a077c0ef0352 0x14dc547479393e2)) (q (w 0x1e6e65f871e8f2f 0x1ed203dc2dd00f5 0x27bc65f47a180ba 0x188e311842e8f5b) (w 0x2e8a27fcb6f09fd 0xfcc3c947af876a 0x1ec60d5877e8f27 0xa1c146808f0385))) (q (q (w 0x1ef412d8b16811f 0x53458047c58f82 0xebc17c894d139a 0x2bfa0a6c2c5048e) (w 0x96c60d42f98356 0x8d403086ae8f93 0x172c12d8469001a 0xc1c07781ab0b92)) (q (w 0x6c00c87d688d3 0x17142e481188033 0x3bc0d581cd039e 0xb742eb8469060e) (w 0x39607287c88233 0x14ec2b981ab116d 0x9de13b835888d3 0x6f2047c08f0381)))) (q (q (q (w 0x1e3a1acc28903ca 0x26c353405f80be 0x121460340038006 0x18e422a842e8d4f) (w 0xe8c50c46af86aa 0xe8e26c8c411892 0x3f42fb8b7d0c71 0x1edc4bc82e306c6)) (q (w 0x1bf231cc5d90016 0x1ec237ec0cd12f2 0x2b4a02ec2f900ba 0x22423c7c8bb0f5e) (w 0x340cc878d019a 0x1ebe21e89210376 0x15de29d81a70aed 0x15042aa82390b51))) (q (q (w 0x15c0b189ba8b53 0xf7c1bb86df07f2 0x58e1eb83c107ba 0xe8c4cb818506d5) (w 0x193c19689a303be 0x6163ab861d09e2 0xcb62a0819109f1 0x176424d856d1529)) (q (w 0x2b742a9832c86d7 0xf7e29985a087bb 0x15cc64988510415 0x17dc2bf87d48417) (w 0x14ce30c861b062a 0x15fc0e8818d0ab1 0x24c30d85f706ee 0xc122a9c4dd0c32))))))) (q (q (q (q (q (q (w 0x179c23b85830256 0x30cc1b5856d076e 0x126c2ec83f30872 0x186c1db836a8257) (w 0x126c1f984391866 0xc5e11f8316860b 0x104423bca6313b9 0x10cc1bb44118bce)) (q (w 0xf5c1bb44338912 0x14ec1208115071a 0x2a0208ac57313d2 0xf5c4ee4489888e) (w 0x5ec24484d5099e 0x23441bb4489888e 0x5d41c5c38b092e 0x5f45e044cf8872))) (q (q (w 0xe2e21c838a8ab3 0x135424b84a106ed 0x12260bd84470912 0x1bfa24bc6691461) (w 0x1a7437244a184b6 0xbea26ac70d0e26 0x192c4784583875a 0xedc10f86ae8b43)) (q (w 0x10c444e842f0b96 0xede2ed84ad05de 0x1b2a217c5e30c79 0x17de2178717095a) (w 0xa6234ecc650e35 0x3fc10a45f78bee 0x85621784ad05de 0x17de14c85f709aa)))) (q (q (q (w 0x1cd23dbc1d717f5 0x1c7a3e4c72717fa 0x17dc3e4872b148e 0x70c0c885468f93) (w 0x1f2401745478376 0x1c144a086768f93 0x2edc106828f139a 0x253c2d0428f882a)) (q (w 0x67c31f8660882b 0x1f243648882833f 0x168400a86f28b43 0x168639a85f70f92) (w 0x168438d80150dcd 0x2b8a2d0c7c90bee 0x18fe37683d51392 0x170c53a89db0859))) (q (q (w 0x170e2ec86190c36 0x1d245db86cd0c7d 0x1c7c364871f0dda 0x17dc3e485a10e56) (w 0xe8e4a983a28b43 0xeda2fbcbfd005d 0x176407f84ad15de 0x1c1403a46198bc6)) (q (w 0x1d7c310828e80eb 0x1bda147c2470dee 0xa62147c28f02ce 0x115414787170c32) (w 0x1c5a147c5f70bc6 0x135c29c46198b46 0x18fe4e089c70636 0x100404b831b0a79))))) (q (q (q (q (w 0x64431f8aab025e 0xdbc5db830b0a82 0x1d5c30e83a2825f 0x1d7c0b3836f025e) (w 0xb42097c58b0dee 0x17041f682e90b2a 0x12b429c832d032a 0x4bc30c41958a82)) (q (w 0x17dc2d0828f0532 0x1164601412f92d6 0xb0461b887c851f 0x2b1c14787d90d32) (w 0x4bc39a428f848e 0xbea097c74d0e4e 0x1f9c0aa82bf0566 0x15ac07985cb024e))) (q (q (w 0x1bfc220849b0e2e 0x291c0978299022e 0x1b3c37b41178e4e 0x1c9c08bc117024f) (w 0x2ea45db865c865b 0xb140ac80a915c6 0x1d9437b861914ee 0x1d5c30e80ac8747)) (q (w 0x2cca200c7170272 0xab43668bb7019e 0x5640548ae3056a 0xe8c15486f70802) (w 0xa643b28acd005e 0x33e39a8727065a 0x3124491809d0dbd 0x6143ab861d08ce)))) (q (q (q (w 0x126c2c581630b52 0xfb40e9840d0bb2 0x4bc4b5875f0c4e 0x1cd414c8117019e) (w 0xafc64a8c16813b 0x27604e8726819f 0x5b417180ed02a1 0xeda08bc09d0bb2)) (q (w 0x13543e180ff0b8a 0x178c08b8455013a 0x54600a874c825f 0x45e08b812f0dee) (w 0x170a097c09d1496 0x4bc22a82e3095a 0x27408b86290bc6 0x4be0cf8778822f))) (q (q (w 0x24da0b1c13d0811 0x27408b81858c56 0x45e15d829a813b 0x2a5c42a855d05a1) (w 0xc3c10e82350456 0x4c00887d6833f 0x1cd2008c019127a 0x2efa009c299013a)) (q (w 0x281c36182c10446 0x834366824715c2 0x5438b409d82ce 0x6ea14dc74d0447) (w 0x2dc20f2c28503ca 0x2ff4386428582b6 0x291c39342bb8e0e 0xf8c51942bb8576)))))) (q (q (q (q (q (w 0x34c32682970f2a 0x28bc1368311019a 0x9b605785fb02ce 0x1a720c9c00f0325) (w 0x23a14bc7250a62 0xa440d580f30f62 0x1ef2148c53709ba 0x184c47d42d181e6)) (q (w 0xb443764311886e 0xb4600981ab17fa 0x1c845c285d70621 0xa4414388010b92) (w 0x1b9c1e780f30e06 0x175c16887250e3e 0xb4600982bb0356 0x4c2eb81ab14f1))) (q (q (w 0x2c4c55884308623 0x41422a831112da 0x175c2fd85e305a2 0x4c15d81ab04ea) (w 0x23ac024808e85a3 0x137429b8c510a2e 0x1baa024c1ab0bae 0x1244988005172e)) (q (w 0x325c39e40498356 0x31e43a443118102 0xa5c02483110e72 0x12600982bb05a2) (w 0x1c214bc8230e4d 0xa5c009849b01fe 0x1c0a024c2990092 0x15cc41181ab0f0a)))) (q (q (q (w 0x12437b80130a76 0x6ac3c2880480e3 0x14ec2b98717052f 0x1d344bc826c8577) (w 0x1de40c983190856 0x115427d85fb0576 0x1242f18071020a 0x1c614c87270026)) (q (w 0x17041058c571935 0x27a4313849b147a 0x14ec03887010327 0x2e6a024c0130092) (w 0x4c38b82dd0356 0xf3c22d40718092 0x25e4216426d8022 0x153c203833d07c6))) (q (q (w 0xf3c3ab861d0c42 0xb461548c528577 0x12b416882e3033d 0x124038853102da) (w 0x1384097419f8eca 0x4437b86210576 0x4c2eb85fb0a62 0x178c0cf845500e2)) (q (w 0x1c614c874d0eca 0x1bca071c0e30dfd 0x12a41bb419f8a62 0xaee2b9862908de) (w 0x15cc29d838d0532 0x4c03882410c52 0x171445e40718092 0x1c414c8717060e))))) (q (q (q (q (w 0x148a168c0130092 0x190c1e2866b0362 0x2c541f489131276 0x91c30e8757080e) (w 0x6c0b1820c8363 0x14b40d884e1025e 0x1bdc31087d70eca 0x45424d82d1025f)) (q (w 0x256427d85d70c56 0x4c02480710532 0x1d3408d884e8093 0x1243b2840d0e4e) (w 0xac1c983b880e3 0x14dc0c884f309ea 0x17c36f411589ba 0x18744b4898d031e))) (q (q (w 0x6ac016846909de 0x14ec206874d0e2e 0x17e024801300e2 0x11c406e82e11741) (w 0xa6c206407192c2 0x17041cb416384ea 0x58a0d8c5d70aee 0x17e14c805f0092)) (q (w 0xc1a0b1c1ab187d 0x1034009829b04a6 0xaea02fc04900be 0x18a42b9853b071a) (w 0xb04048429b8482 0x7a40df819904f6 0x1c9c20687170ab6 0x17d41fc85cd048a)))) (q (q (q (w 0xce41bb800f0046 0x13d40158c570726 0xb429b819109e6 0x4c02485d709ba) (w 0x103405687568047 0x8c49887270c3a 0xa62011c2990092 0x4c011853b0326)) (q (w 0x61414c401380be 0x462009c05f0026 0x8e16e81ab172a 0x1912015c34515f1) (w 0xa5a024c66d09d6 0x14ca02fc53b0ae6 0xb8c10987c7126a 0x24631585d70946))) (q (q (w 0xeac2b886a10921 0x1b4116821a830b 0x64e2bf81a705e2 0x1ab2009c0130e69) (w 0x1edc0e542138ac2 0x1ef42e584a68437 0x8b64db80ff0b8a 0x17e214bc62f03a1)) (q (w 0xbbc38b425584aa 0x1c5c16e87268577 0x27a41ef837685a3 0x30ea170c5730c4e) (w 0x17642e18431019a 0x4a178c01307e6 0x1d45174307947e 0x1d60b38247139a))))))))) (q (q (q (q (q (q (q (q (w 0x192a188c3070ded 0xf6417a86310006 0xafc30d855d152e 0x11f412384150d9a) (w 0x2eb2001c1671092 0x1a3c4fb834109b2 0x2f741c286310a16 0xafc30d855d0b1a)) (q (w 0xbd623e84570bf6 0x2e6432582211751 0x1540288167129e 0xcb417a875e865b) (w 0x212423e89bb0e2e 0x10641ff884f079e 0x10bc00983f30bb2 0x1d941888167159a))) (q (q (w 0x13f217ac7270e9a 0x85417a432d887a 0x262418d887285eb 0x1b0c15580748673) (w 0x18c203ac167041a 0x2b8417f882703aa 0x1d404d864b188e 0x2edc123820d139a)) (q (w 0xd060b3875f0e2e 0xc441a0879f0e19 0x7443ac87568683 0x15ec2cc81330f52) (w 0x187c0a983630aba 0xfd457041338bea 0x137a1a2c167129e 0x4d41bb82a507ba)))) (q (q (q (w 0xd1415f81530266 0x1614021804b03fa 0x2c07e8437067a 0x59c5db83f30bb2) (w 0x4c4b5875f0e2e 0x1d5c19b81948017 0x281c4b381d512e6 0x256c60286bb0c62)) (q (w 0x4344768421001a 0x2c35780cd01ee 0x2edc082858b0bc6 0x59c3af871716e6) (w 0x169419d400b8026 0x1e4482802703e6 0xefc19e8367009a 0x263436f83db00de))) (q (q (w 0x179c4c4822f0636 0x15e41a789ab0f56 0xfcc2ec800b06e6 0xbd41a0801312d6) (w 0x11c21b400b8622 0x2c3a640279746 0x11e2b189688017 0x8d411582e308a1)) (q (w 0x2e8c02185468097 0xfc2a3407986aa 0x9e03c8437004e 0x1ea03cc62b0255) (w 0x1ee12985f3083a 0x4ae393879f0e2d 0x4c3f681338622 0x66c606413585ea))))) (q (q (q (q (w 0x1c9c38b875f0efa 0x1b5c0b98aec82a7 0x5ce07b800d066e 0x3341b3805102a5) (w 0x11c21c88a50636 0x2140b94153959a 0x13b4571819b033a 0x1d6c39287130efa)) (q (w 0x2294023831b02a6 0x16141d881350bce 0x30cc0668373067a 0xcd421c836b0ada) (w 0x4c1f985d905ea 0xf82042c311159a 0x10c02b86df02e2 0xcf42c2835506d2))) (q (q (w 0x10e566874d079e 0x10c21b80cd1459 0xc4400983f30e9a 0x1d942ec80850096) (w 0x212462d884c8087 0x10643a6815b16e2 0x10c1ce83110bf6 0xbc43dd40438eca)) (q (w 0x10c21c862b0b86 0x10e04280130bf6 0xf842a3806d0365 0xe7411f8171004e) (w 0x13402b850b0dbe 0x13044dd845708e6 0x1d341e7815b1092 0x17642fd84190bc6)))) (q (q (q (w 0x1e41888acd07e6 0x9e04280430026 0x12e19e85e70671 0x1d92036c5d900f5) (w 0x214021806d004e 0x10e51686f6804f 0x440b38bb70005 0x20d41d7826c8007)) (q (w 0xc393406d929e 0x1c5c3b285e30c7a 0xe3a683070dee 0x63427981e90379) (w 0x34514825d03a2 0x144c1a8857f0c22 0x20d40668199086e 0x1e5c1f985d90f22))) (q (q (w 0x154c15f84dd0026 0x24c426e8c570c7a 0x178c001851d142e 0xdda001c0270bb2) (w 0xccc15f830d0126 0xa420b87910f5e 0x183438b84c108ce 0x10c4066877b01e2)) (q (w 0x5dc0aa85d907e6 0x122c06080610252 0x1d34009843d004e 0x66415c40298006) (w 0x3343c88891057e 0x17642be834d086e 0x1b0a030c01307e6 0x7ec10d8079814e)))))) (q (q (q (q (q (w 0x17ec30f855d0b22 0x1ee17182f30bb2 0x142c44d81fb1801 0x213442486c308d6) (w 0xddc1bc815b014e 0xf3c036807b0bea 0x13ec03085fb0832 0x1c5c37b8765004e)) (q (w 0xe443a680290006 0xa63cf87268007 0x11e44f083890995 0xafc099862b0866) (w 0x10e441e87170f22 0xcd4066802707e6 0x854001c0130006 0x1ee02681ba80c3))) (q (q (w 0x9c03082dd0459 0x4c00187ed0006 0x612030c40d0007 0xf3c2c9858d0442) (w 0x2160b3884f1092 0x3dc18d85ed0019 0x12c285843717c6 0x2142338457070a)) (q (w 0x17ec20c884f1092 0xfcc535800309f6 0x59c00980270bb2 0x2164e48c0c8097) (w 0x12c3868bb70d9a 0x1d9403081050d92 0x2f94285404b8e4e 0x115c23384731312)))) (q (q (q (w 0x179c0ad88490982 0xf3c00985fb0832 0xfcc0138a6b0006 0xc3a049c5d90026) (w 0x8fc0b881930b4e 0x55c23140c185c6 0x176404986d500ae 0x304009806107e6)) (q (w 0x1d9401380030096 0x3406280468097 0x6ac3688cb3017e 0x15b441e8410808f) (w 0x32030c3f30872 0x17d451482571696 0x137462b84f515ba 0x147449887970322))) (q (q (w 0xc02380610096 0x4c1f985d9004e 0x2e00587268007 0x17ec31c86fd0085) (w 0x4c51f86290026 0x9e005874d0006 0x9c001829b0265 0x10e4b18890804f)) (q (w 0x90431481171349 0x9c00185d90016 0xdfc2bb88548017 0x9ea023c5730b7e) (w 0x5a4445404b84e2 0xaa40fc804a80c3 0x18c417d82fd068a 0x179c0b38bb700c2))))) (q (q (q (q (w 0xa6c20687170e4e 0x74c1f98a6b0026 0x17643d581d10312 0x9c00581b10ae6) (w 0x182005c0130006 0x2c3a64027976e 0x22c0d382968017 0x25a2025cb6309ba)) (q (w 0x1f6c1bf85b9150a 0x15040e7857b0346 0x182c26b85028127 0x74430f82590aba) (w 0xb9c50e809310aa 0x4c00183f30bb2 0x13643ab85411896 0xc3af845d09ae))) (q (q (w 0x3fc546833d05de 0x17c005801307e6 0x25ac02fc00b0006 0x2c02f851d0d12) (w 0x9bc0c789688017 0x1b4412985e70422 0x19e40a3830480bf 0x2c31383350716)) (q (w 0x12b400985d90006 0x2e0d58ac28007 0x1cda049c9b11091 0x1cda060c72917fa) (w 0xb6c5ca40f188e2 0x46c26040f78356 0xda419e80f8822f 0x146a07cc04d0dfe)))) (q (q (q (w 0x20042e484370776 0x177407981ab0e06 0xb6c0804133869a 0x51e079811e826b) (w 0x205a0a9c0030ed9 0x2d442c8647189e 0x45c25a83fb0002 0xdbc34c89b30cca)) (q (w 0x21840a98481090e 0x71c30440018e6a 0x3e40a34117859a 0x102400c864281f3) (w 0xebc06f85bb0cae 0x2f8200cc0a3048e 0x21c13640a38ee6 0x17c415580e90f12))) (q (q (w 0x2a0c41f8039058e 0x6340e24039848e 0xb2c2af806c810f 0xa4439140e99302) (w 0xd520b4c5e11096 0x3dc16d86d90d6a 0x13c01a850702d2 0xf8c546833d06d2)) (q (w 0x2cb420284090062 0x3fc07c80970bd2 0x115405a83f68063 0x12cc2f180ff0062) (w 0x1784243847d02aa 0x58425b84b90e2e 0xeb2018c00102a6 0x1014065877504b6))))))) (q (q (q (q (q (q (w 0x51c03f8097004a 0x90c2f080f300c6 0x293a027c6d30e4a 0x68c00681d100ce) (w 0x4d45ca825b04b2 0xf0402782db0f86 0x46c25d83cf07a2 0x584018871702aa)) (q (w 0x56c37b800102a6 0x8fc18740318002 0x6437082a9057e 0x3c4060815f18a6) (w 0x13e0aa80030832 0x19e000813d0061 0x10241f382b70191 0x2d44218c53016e))) (q (q (w 0xc40278067195a 0x40ad84190002 0xa4445940018e6a 0x13e2018c5e117be) (w 0x15540c681f5072a 0xbe401081bc809f 0x2fac08082410356 0x1c92010c2db033e)) (q (w 0x22cc29881ab0ee2 0x21a033c51d17be 0x27fc56682d90482 0x19c04781ab0346) (w 0x43408980cd009a 0x1b9a033c0af0a3a 0xa4449840318062 0x25aa043c5e1159a)))) (q (q (q (w 0x84043824100ba 0x2ff428e87170062 0x56c03340218002 0x2ff401087170bc2) (w 0x21bc3eb40218002 0x137423880b50812 0xc628e8acd1262 0x314c120816d108d)) (q (w 0x1bdc08d87270032 0x8420c8a470062 0x1cd401080150002 0x665ee82128003) (w 0x8624385690c11 0xc630780c70f25 0x32d202ec9630889 0x32f417984b3095a))) (q (q (w 0x19e3b4811b08ce 0x1da403386e90235 0x26d4515803080cf 0x174c04683f30876) (w 0x1da403384288063 0xc6233803080cf 0x20e2043c11b0851 0xc404340b58ba6)) (q (w 0x1e5c00640318ed2 0x21e1f985dd14d6 0x2d205bc5dd14d5 0x7b439340b5887e) (w 0x19c01887690183 0x8040da82a08063 0xf41b44067859a 0x3263198558818f))))) (q (q (q (q (w 0x3b416f8c8d0409 0x3c61598c708197 0x251a07bc7ad0955 0x2c6123809f0162) (w 0x1d94018885d0ded 0x406312830881f3 0x6e209ac08d0ebd 0x26ac371413d815e)) (q (w 0x10a43b44147997a 0x2ab207cc0f902d3 0x1bfc22184c101da 0x10a43b283cf01ce) (w 0x39e07c87690062 0x2fe207cc4611631 0x6340e284f90b12 0x5ce0e682390aaa))) (q (q (w 0x1da407386c10e4d 0x61629f88a082ef 0x1ffc010830b1715 0x1cd43b682c7182a) (w 0x2d4a010c13502ce 0x5ce0b981e301fe 0x14fc2e9808d0e2e 0x8621481850042)) (q (w 0x61407c81730dc9 0x14fc2e9808d0042 0x3e609e87348043 0xc437b80210dd2) (w 0x860bb80e70ed2 0x3e209ec54510a5 0x39c010813d0a32 0x8637b80310ed2)))) (q (q (q (w 0x110c2e985450bd5 0x863b480e70042 0x144c0e685810431 0x14dc2ef81ab06fa) (w 0x286c1c7403189ba 0x34408980551522 0x59c0538c6b08e6 0x121465c811281cf)) (q (w 0x31ac06880a702ce 0x4f6029864a81f3 0x5ce0c08183083d 0x164c2b3807318ed) (w 0x1ce0c084e50b1a 0x6ac14684a1011d 0x2e82047c5df0a76 0x5de241847f02c2))) (q (q (w 0x310c11c85990389 0x17142a486cb113a 0xbbc145825b04b2 0x1ef40d181ab0bb6) (w 0x1e8405d418381d6 0x19464684fe8177 0x1db2032c44702de 0x1d943af818583de)) (q (w 0x156a0c9c08d0e82 0x6560e284f3046a 0x64e3b480210325 0x10a20cec0d718d5) (w 0x213a0c9c7690326 0x843a040e781ce 0x69e59486f68347 0x1d5c0bb84d91669)))))) (q (q (q (q (q (w 0x11243c141778a4e 0x845bf829902ee 0x69c3b481350182 0x1c5c3b281a30326) (w 0x5c417b836882ef 0xd0c25f847d0d56 0x5c629383cf05ba 0x1bdc0b880e70e4d)) (q (w 0x56c37b40e7826a 0x1da40c9876501ce 0x1f12073c1a302ee 0x1da422480eb0f1a) (w 0x68c28687350326 0xc5a073c17701ce 0x39c3a6417185c6 0x30606086f681cf))) (q (q (w 0x39e3b4817901cd 0x4020bbc4b302d1 0x4d43b441018b9e 0x1da442b8428826b) (w 0x1c5c0d181350686 0x1da40738545124a 0x4d63b480e70606 0x1da407387990ed9)) (q (w 0x6740d14135826a 0x15144928717026a 0x10a20c9c76901ce 0x1da40d1813501f2) (w 0x162c3b4819310f6 0x80c28340f981ce 0x2a9c0788710826b 0x131c37887610e5e)))) (q (q (q (w 0x39c2a280f9011a 0x3043b441938ed2 0x307c37240c181f2 0x15145ac86f9124a) (w 0x3040c9876901ce 0x64e01080f90e82 0x21ec20d80f10e2d 0x1da42a280f90b16)) (q (w 0x1cd4060819301ce 0x3e625a868c8183 0x1da407387990181 0x11fc24189d28183) (w 0x204060816881cf 0x10d2010c0210e82 0xb3452940c1848e 0x1914063827e8327))) (q (q (w 0xb3433b89631522 0x91c07483cf00da 0x440748192818f 0x56c35240e980da) (w 0xf3c3db80c68327 0x99a063c09b0156 0xf3c06387b701d2 0x8412383910eca)) (q (w 0x3a61288136818f 0x31e3a680c70ed9 0x64a021cbe10085 0x7ec54b419d814e) (w 0xf3c036821b038e 0x31c297819d0ece 0x10c33b406d8042 0x4b42a582a68087))))) (q (q (q (q (w 0x45c4af845f1802 0x841578043047a 0x14b41338b1503b6 0x842978247026e) (w 0x1d243a780a7025b 0x1302036c0c700da 0x24a063c1430276 0xe1c4d8409396e6)) (q (w 0x24c0a0813f13c6 0x91c0e380668277 0x4ee09d8a7c80cf 0x1b6060806d0ded) (w 0x7ec1608bb70085 0xbfc41382fb03aa 0x257c32f40c1841a 0x59c163883f0ff6))) (q (q (w 0x2edc3668042827f 0xac4155813f0ece 0x10e0b3820d0182 0x15d2060c2a304c9) (w 0x257c08b81b508be 0x3041558be1047a 0x2a1c41f83af0ee6 0x1d3c29882c71506)) (q (w 0x8412380430e92 0x19c1d780a28087 0xf3c1638039107e 0x67c37986ed0df2) (w 0xe6010806d0086 0x14a40e38833152d 0x192c53e40438042 0x1edc0e583af129e)))) (q (q (q (w 0xf3c008804300f2 0x84294819d0ece 0x27452f876680db 0x26c5db864b188e) (w 0x1d44e681670156 0x2e92036c24700da 0x5c04d89d103be 0x84123882704ca)) (q (w 0x13642f780fa80eb 0x163c35e87d9162a 0x15bc11383c50796 0x19fc33b8c73035e) (w 0x91c294829f0c92 0x134c010855f1302 0x31cc123829f0cee 0x842af89810a52))) (q (q (w 0x2760eb81e080f3 0x1d404e879f00f1 0x1d3c2af829f1302 0x14a4123806d0e92) (w 0x992036c0210072 0x61a051c247013e 0x4412382670276 0x28c06386770cc6)) (q (w 0x19144c083cf17ba 0x2f7463989810cee 0xf3c008855f0086 0x1b437986ed0df2) (w 0xe601080390a52 0x43c1b4803701c1 0x92c4448a91090a 0xde32c83cf04ca)))))))) (q (q (q (q (q (q (w 0x24f40b282271851 0xdc04d8a9117a2 0x19fc3ff8c550d32 0x19ec33e8649059e) (w 0x89c2c940378cee 0xd2c4a484e50f16 0x190c34a8681079e 0x1b6345875e8087)) (q (w 0x108a051c4850e2e 0x26c13180170086 0x4c41f8404384ca 0x61c33084db0b6e) (w 0x89c09886828183 0x139427185930b6e 0xda401d878b063e 0x3040218051127a))) (q (q (w 0x98c13280170136 0xdc2f882490c6a 0x121c301403b879e 0x28c01d40438aca) (w 0xee01b85f10086 0x193421183cd06e1 0x99404d8263002e 0x24f42728c2a8087)) (q (w 0x16bc131804300a2 0xfbc2478481090e 0x8401d8567089a 0x29c134403b879e) (w 0xee1e7803b149a 0x26e33d815b0125 0x6e02a801b1279 0xec3db82af0135)))) (q (q (q (w 0xd2a060c567079e 0x61c1c186610d26 0x139430040c79296 0x99c00d80c7079a) (w 0xfbc24084870b5e 0x1edc051809b089a 0x8414a848f079e 0x6e053803b0182)) (q (w 0x99c0bf807b0225 0x28c4ef873c8077 0x6c3ad87250e26 0x83c018401b8072) (w 0x24c450b87250063 0xe400d8531159a 0xe041a5401b8042 0x1ee10b84870d2e))) (q (q (w 0x6c051c167046d 0x1441b4401b8eda 0x120402140c1868e 0x17c412488b1178e) (w 0x157c5ee8615006e 0x8429483cf0182 0xdc14a809a806f 0xf3c2af861517ba)) (q (w 0x28c3b280210a52 0x1d3401c801b0eda 0x6645eb82828037 0x3fc480828708fa) (w 0xde2af82db0f86 0x1bec46a80ff0dd5 0x1be437686e705b6 0xe400d86e50356))))) (q (q (q (q (w 0x1304242807a8087 0x5841e788491472 0x1bb437986f10086 0x8400d86f9033e) (w 0x1b9401b86e68087 0x19ec0b08092806f 0x1bac5ee803717a6 0x10c0f7855f0c2a)) (q (w 0x1bcc37686f9079e 0x8401c801b033e 0x29c4ea88068037 0x44c02a881e806f) (w 0x1d040ad80a7145a 0x1d94010801b0006 0x35c5db83608037 0x1d3201cc247026e))) (q (q (w 0x224200dc6f70036 0x238c066810d17ea 0x1d7c03385dd093a 0x14c45db820d0eda) (w 0x17742f240438042 0x6944b4871680cf 0x3341bb810d012e 0x124c6198a0f0932)) (q (w 0x22e40dd407b8872 0x6ac11f8cb302ba 0x1d7c38b86df107a 0xcf44568369009a) (w 0x14c4021806700f6 0x10e1f984390042 0x5f45e484cd14d1 0x10e43af86df107a)))) (q (q (q (w 0x19e1e083d307e6 0xa425240438086 0xa602183ff0966 0xb2c08580730fad) (w 0xcf42a7827d06d2 0x238c6198757019a 0x1774004849d010e 0x14c4123876d0ebe)) (q (w 0x112c03384390042 0x1e7c25240098e4e 0x2400d83ff0966 0x2600d80290036) (w 0x2bc18c812d0ef1 0x12cc106876d0e6a 0x16d411f803a8053 0x187452a84070dbe))) (q (q (w 0x1cd40d58031015e 0xa4393875f0e2e 0xa611b80090036 0x1cd42ee849d025d) (w 0x1c5a018c01b0ebe 0xc4393875f13be 0x1d04004802902b2 0x8dc03c84a48013)) (q (w 0x1292014c3ff0966 0xa40e4809d00ea 0x157c01085310966 0x1dc3f7402987fe) (w 0x7c11e83c50796 0x142200fc5310c2a 0x1842b78a6f06ba 0x157c1578a7d046e)))))) (q (q (q (q (q (w 0x1442988bcf14aa 0x2f3c04e80210226 0x7c0148735015e 0x157c01085310966) (w 0x322c26882688053 0x27405380318042 0x24014801a8077 0x18d452982688053)) (q (w 0xc9c1e2856e8087 0xc8c0218141052a 0x112c39a8037064a 0x14c40d7815900f2) (w 0x84259801f0abe 0x140c6548504806f 0xec05380368087 0x6c2af80210a62))) (q (q (w 0xc2004c0290012 0x243b64029813a 0xa62af80288013 0x2401080030e81) (w 0xaa411d86de8013 0x964087826500ae 0x1bec55e80cd048a 0x1c9a018c1ab05b6)) (q (w 0x1c5c0188037824e 0xc6004875f026e 0x29ba01dc4c50ed9 0x16ac132823d052a) (w 0xa447b8c130b66 0xec3b6855f0dde 0x14c400d84b30062 0xa605380210012)))) (q (q (q (w 0x5c202bcbf3065d 0x1e043d287270c56 0xb8c52840678966 0x1b3c39340738c56) (w 0x19c4ce855d00e6 0x14c41a188ad0dbe 0xa400d80310042 0x15a004c0a70012)) (q (w 0x243b2401b8212 0x6743a640098dee 0x1d02018c7170053 0x4ac02bc633099e) (w 0x194a033c0090062 0x1d5c0df85c7009a 0x20d402780cd0332 0xc5415f82d504fa))) (q (q (w 0x21ac24e82a902fe 0x90439a87a50ef2 0x12cc01082f30c66 0x6f2027c53b048e) (w 0x204c36f81990486 0x5fc39a872708f6 0x13c29d82470fae 0x1d04033875f08c2)) (q (w 0xc638b80310012 0x13e3a081530041 0x19e38580030e31 0x13a039c1530e81) (w 0x28401b40318062 0x1d0401880090ebe 0x3a428a87168063 0x29c09b40758ebe))))) (q (q (q (q (w 0x6bc36f40778e2e 0xdc03cc2410192 0x14ec03a874d00ee 0xde01880090ebe) (w 0xafc2e089831861 0xe45ad851102ce 0x15cc2eb853b0b16 0x87c44f40398ebe)) (q (w 0x144c3c285c10576 0xe438b81ab0016 0x14ec3b685d70ae6 0x1d32005c4190ebe) (w 0xdc3b6800b14da 0x2e00480310ebe 0xc60e58be104f5 0xde39480030e39))) (q (q (w 0x14ec2ab80a10e85 0x1ce4001874e8073 0xd6c33a829c80eb 0x14a426c87a9138e) (w 0x198c4d8897c80ef 0x1efc03b81870cca 0xadc1578949118e 0x44c5e7805100aa)) (q (w 0x29c5168b7312aa 0x2c004858b02b6 0xa63a680290042 0x1e9439a8b0d0ef1) (w 0x9040a284b300ae 0x15e03c871680a3 0x1c9c014800900a2 0xa6367802100e6)))) (q (q (q (w 0x16c4337815b0225 0xd0c26285291056 0x15c39340518042 0x131402880578e9a) (w 0x15a408340518042 0x12143538bb511be 0x845e68b1d0a52 0x84262805100ae)) (q (w 0x19940ee40518d9e 0x19bc32585b309b2 0x43408980d500aa 0x8458e85290f0e) (w 0x2d2401d405582b6 0x14a42c5898300ae 0x14402a86cf0042 0xfac4bb83008077))) (w 0x190446f88a90d8e 0x14a406b8b5b05a6 0x1560108b1d0686 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,968390476238168117),(1,17114521721),(2,66527433515093),(3,123703179010133),(4,16107372597),(5,83569729249305),(8,4169432588349610565637),(9,17114497145),(10,53332018651161),(12,18777576763041000089481265498307379246),(13,2109618213084866745033781068079108),(14,8154397735417671721012),(15,38387859393793703193264175),(16,983093),(17,1148544911525994649),(19,222654795874329),(20,83568655507481),(21,508963938336120839),(22,127008962437172),(23,1253428),(24,20937409897866760755966040121740197894),(27,864760405808562240),(28,8892371081157080498262),(29,8891794562121935822868),(33,272378244514564304673461092396),(34,117660697174068),(35,5172623588276808401673636244078764),(36,14647174209519822618628),(37,77078097884011394145861684),(39,8456421429),(40,8891902657311367667737),(42,38085295852451924009197593),(44,31435871731116694447521808),(46,14646962510098753273860),(47,1108003720128815156),(48,1823988087802503174),(50,123709353812121),(51,819724409534857270),(52,68009715026025071334457476),(54,824228557643038807),(56,34155733477834273908514848),(57,8456708182),(58,1008875593884500054),(64,712789),(65,47832446869511),(66,34154552728566126847664134),(68,1260133678131325030188666453306855336739749894),(69,1085494519158644788),(70,2040039),(71,1085494516071473302),(72,9408879932813805355161),(74,247727119650816006),(86,31435797935126603956125721),(88,25994192765706785414881286),(89,30225543850852327656562692),(90,136904567431383),(91,1040453574143393927),(92,84122639949876),(93,65289853292825438789042240),(94,959370085729984564),(95,968374536339898420),(97,117108257234996),(98,117107988668468),(101,972895731307782297),(103,5192928275960777912479512619638839),(110,53332622876737),(111,84023517582450822507331602),(113,10268893321),(114,1148524020133732499),(115,311994743623349234970693132364),(119,1148524020133732487),(120,572010483352526901),(122,8302021240249244057753),(123,69521204589672050898428057),(124,2109618216107587226056855999053894),(128,140204444524737),(129,125358553440281),(138,1080990919531593780),(139,572008833413980207),(140,9408879926766491590809),(141,14227873885),(142,110016382124033657992216644),(153,1040449725315604633),(154,4095645615356193062959),(156,125906699345972),(158,14941975299592166645766),(163,1121519467417493717),(165,999887088206897294),(166,3210026235790281318447),(167,314470925601283958557255327788),(168,123151007014937),(177,140203236188338),(180,983136),(185,250092300902402466059223605270),(187,1843320),(188,2040033),(193,9408839377325468622984),(194,1143976434672083031),(196,11611185204),(199,11074052148),(200,15369281588),(201,572010482681192468),(202,594281345004146891881612345480),(203,1031427678694064180),(208,252570296601189082355875618862),(218,508963937866604583),(219,1148555906574876724),(227,61026586763311),(236,468429893160804397),(241,12819292332),(242,7047507517102942773384),(243,9408924972660919164967),(245,864796143762178100),(247,572019281996030039),(248,70126147164364874680680500),(251,132506252222516),(255,255033179546553311831286497284),(256,30239925592079),(258,972895729965277332),(259,3579087227949844643884),(261,633902378396466153429483135184),(264,1107986123714625588),(265,18777455066106591037543330622424334380),(273,100062068383769),(274,572010483352526873),(280,4381532852988295944371215942189160),(281,1148550411634352305),(295,1736791),(297,12282388532),(298,9076816018191838306356),(303,1031441424602669108),(304,12282159236),(309,103366039732276),(311,97867541938228),(313,103365100077108),(315,255041944627725441412058374148),(322,62128917159961),(323,104465886920854),(327,16783491353206144923873190786567094278),(332,1753300),(339,3542202753600629358668),(350,4464575992126815543303),(356,572019281391788079),(360,140200550858806),(362,12953575596),(363,972865490711117847),(368,9408924972111030395086),(370,118478567708927282362368006),(371,140200551833772),(372,17114325164),(373,53332421566486),(374,136905708413121),(380,1085494516071661704),(384,20937612838342158098752097202355773458),(398,299615645461923311531780677652),(400,38085000704551694606196761),(405,118210453495860),(406,8486470664937018941593),(408,30528586971505176942649382),(415,53332153065494),(420,463918594066161671),(425,129757876101284),(428,74357498046830842310082724),(438,1576329145255452749),(439,53332018831392),(440,224306412503116),(442,1148544363515281623),(445,27808430162463454560198676),(456,16107118697),(460,279803768539697356875224891396),(461,1116976278525354005),(463,6752080345311889596503),(464,4169459613798350053421),(467,1842018978516606982),(468,69826572378191),(471,34088551882759),(473,105009870544956),(478,391858251249369095),(481,53332622827552),(483,69519986708195835284037719),(490,1008889885857849365),(498,508960090045816887),(510,74357498236005664011919492),(517,71637304380335269904613428),(518,426008),(519,797199263834374241),(526,103366039478324),(531,999917329071923353),(532,2039904),(551,4169432591651031146543),(562,9408911450314413629510),(571,68010231787098102293971092),(580,9445818456958840610969),(586,4685981958661636341798),(587,7822239204513948377142),(594,52782330183734),(599,572017629976780822),(600,382851053470777349),(609,314470925970241356379577516064),(610,4686017986907825692697),(612,1013427027099984005),(628,9076667379610039926836),(631,1044935730004959337),(632,468429892758446116),(635,103366375276596),(647,103363288014900),(652,140204444623077),(666,968391031027605556),(668,1044961022799544372),(676,140200014872726),(695,279807698175818434919547650064),(699,1108018014988288175),(705,74355690216353873346920480),(706,15436669071),(707,1144046262788145343),(715,1121528813736173783),(717,140750441553972),(718,9113736533434378256436),(719,69823350890521),(721,140202162446388),(734,1085493419445878836),(744,125906363514932),(755,117107988676660),(761,1107991623890296884),(766,1044961021926613044),(767,53332622712849),(774,131951059804241),(778,4685981958661636489263),(779,117110606028852),(782,15301517381),(785,69521425955105634350530710),(790,4095609582160590848076),(792,1819489987813892140),(800,391858252256043033),(801,216055242866692),(802,218254266122244),(804,213858904293420),(805,222652312633348),(806,224851335888900),(807,3984965149814021595204),(808,4685981958109330333718),(810,3186967),(813,100616454529047),(817,3252517),(819,132506655170733),(820,954863183070994486),(823,31435871780660138572193801),(824,29017724939481407440912404),(825,216057927548972),(827,217707194990636),(829,222105241501740),(834,53332488495121),(835,572019281593294913),(837,1040432127760121943),(844,222657145061452),(845,7896161326732369723446),(847,1315106069726666773),(849,3318111),(853,9408960995957830828192),(857,508966138500620305),(859,90169886793780),(863,631422266376505425373113540633),(865,32989040254996),(866,4362502177),(867,468430990793498671),(868,123155503390753),(872,118209782014004),(895,10268852361),(897,968374537145335961),(918,8855464092651978825812),(951,56631157776466),(954,69825297276990),(955,136904567349461),(959,7932924201696649879686),(967,8486475169635688046739),(968,34088551882774),(971,127008962683013),(972,17114800369),(973,67707815860217117961617472),(974,10268893316),(977,468418346409467921),(978,10805313600),(979,1013428673683046536),(985,4464621033075656753200),(986,7969682573058013659200),(987,508963937866719277),(988,468430991934496847),(992,140200014921878),(995,1153061705292841113),(999,8486529217774857560160),(1003,30240126828564),(1004,3320765255823988736044),(1015,572019281996005438),(1021,571992890495336480),(1022,123709488152729),(1023,69825498669118),(1025,869278850655256599),(1036,38085295888482371839295534),(1037,4685909891719199383577),(1040,2140029502323630850052),(1042,91812912341014),(1043,32989040255012),(1044,8855464099249048592480),(1049,468430989786751023),(1054,8523409190731657134287),(1055,571992890495377446),(1060,62128917299232),(1063,508960090381361177),(1069,62128917225537),(1071,1026920776303419446),(1073,141304358772848),(1078,38083524775852071021019158),(1080,53332018757652),(1083,1121531562716569753),(1087,50583239688217),(1094,4169419075903608242180),(1096,30240126844950),(1097,972894631594008597),(1098,572019281593335895),(1099,391851654179504153),(1100,117112149426308),(1104,136904768676053),(1105,609121813218970453612662358036),(1107,9224480046622218576019),(1108,4058752127208035762198),(1110,508963937195335697),(1112,572024230469492830),(1120,495453140528439334),(1124,468430992404308006),(1132,6510329873),(1134,468430991934283783),(1135,56631157776406),(1136,3763342978061292322820),(1139,1080981565830127687),(1140,56630687973398),(1141,9076843046387410083975),(1142,292764215503224854),(1149,1071983720075411639),(1153,4686017992406793510960),(1156,544992186539229222),(1157,56631627538470),(1158,468429891281559557),(1163,1085494519158989007),(1175,1026920778719633462),(1176,131956697145449),(1183,140754200223957),(1190,47832917008403),(1191,34088551653395),(1194,69825498669088),(1196,127008694263961),(1197,222652782518278),(1198,572019281996062790),(1199,69822679752751),(1201,1787959290313760772),(1204,118209782145156),(1205,15436030057),(1208,3837386693622905561120),(1212,14967038078),(1216,69826370822199),(1217,141295700803648),(1218,9408924972110560370878),(1219,468430992873545735),(1227,468429892288651341),(1229,8265123248502197600404),(1235,8412688192243149996164),(1240,1824027674583752780),(1254,463906499438460975),(1260,88255422209552704338296836),(1269,609136020865042665324292497545),(1271,7969961814377993674887),(1273,74357424381469327717720198),(1275,62129319985231),(1277,70126220505421030774784055),(1279,126459139006569),(1280,222105711386670),(1288,74355948493304299130757207),(1289,55531511914521),(1296,55531042127892),(1298,4686017992406457950253),(1299,52232909922324),(1301,990910679573217413),(1307,14905541230836763295776),(1310,9445881521099398504670),(1313,35737685082132),(1315,46733606707253),(1318,508963937866588197),(1319,9664471121),(1325,9187478466036428349572),(1328,436896996301938708),(1330,8449622214436684669076),(1334,140203907670241),(1336,572017631654699070),(1341,140204444549313),(1343,9445746397715736690841),(1345,571992890495352854),(1349,131957301805245),(1353,53330676531260),(1357,752158319288533062),(1361,14942299601101434576972),(1362,972885831676248197),(1364,70126220505415531740192793),(1370,2089249138005804045390101610545156),(1374,1040435979809603750),(1379,454899300049502253),(1381,70126220505415531538866201),(1382,131956831363177),(1386,1769943792292634630),(1388,423386197420032007),(1390,1031444175731146949),(1393,35735805804564),(1401,140204444549345),(1403,544996034964398118),(1406,69825095983126),(1412,117108257235078),(1416,53332622876697),(1420,35737819324436),(1421,463918596079673369),(1422,56630687506451),(1424,1040437629076996246),(1435,468429893093924934),(1441,30225359338372845508116486),(1444,77380660763244850986803225),(1447,1783478785128718412),(1456,4685941425714630418487),(1461,1035911484024823841),(1465,6510190624),(1466,423386197419933721),(1469,62128917299225),(1472,7969961814378463568008),(1476,391851654649405465),(1478,314470926191642830306598723639),(1479,1819516376227176480),(1480,1315079681447600149),(1482,968378385771577497),(1486,1842007985816510510),(1487,572013783833829438),(1494,97926828761958442332684358),(1498,495453140528382039),(1508,8302025743299115614368),(1513,69826370871355),(1518,508967238012370989),(1520,3763397025106856566790),(1521,57180980633668),(1524,1144040757646008425),(1526,554003234286264358),(1538,2398351474449956642822),(1540,572024230267854903),(1541,319793508372365332),(1544,6752310062980900307046),(1547,33249297426088228964261943),(1550,72544035543912610829885504),(1554,1148550411634647238),(1558,69825297080375),(1563,51131653275669),(1572,468430992873914404),(1580,17593863946245),(1583,1148550411634647175),(1585,19647332212725034982252566),(1591,572017630178107414),(1592,572010483352567863),(1593,495453140528062471),(1600,55531847458841),(1601,1148554808607285441),(1602,9408911456361728368806),(1603,1040453574210543748),(1607,972894628239057046),(1616,9408924972111030304974),(1619,2555823798538430366061444473651232),(1625,118209782268051),(1627,1783495277937262624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfac1d581350601 0x237c47488a90b62 0x8458e83430a52 0x6c56a82e480af) (w 0x2ac02a805701aa 0xd0c2c580510076 0xa40108529000a 0x1232002c00b0012)) (q (w 0xf0c34c40098bde 0x2e5b989551362 0x6e36181db0fad 0x1bda005c1610015) (w 0x1a7c3614005800a 0xcc0894029904e 0x34409e4033821a 0xce08681130066))) (q (q (w 0x8201dc0130e6d 0x82c51e40518a62 0x1d344ac800480ab 0x23a02bc75f0e82) (w 0x18cc244407781d6 0x4140588a4280f3 0xb1c1d78247000a 0xd440c5800c80f7)) (q (w 0x1bfc11a88fb0376 0x32cc59085c90b0e 0x3cc0998703172a 0x1401080030356) (w 0xf5c24f8054810f 0x23e22380f480ab 0x143a680650e2d 0x1cc403b869a8127)))) (q (q (q (w 0x1d3400384190126 0x1de0108057000a 0x1d5c0d082b30299 0x1204dc057058e) (w 0x1d3404d872700f2 0x38c091407780ee 0x1de03b876480f3 0x1dc04dc24f00ad)) (q (w 0xf0423e8a7e80ef 0x68441f81b50592 0x24c16389310eae 0x17ec2f182f30c6e) (w 0x1d3422380210b16 0x2ea049c00500ae 0x5bc39384c90f3a 0x24c002874d088e))) (q (q (w 0x1db203bc09b00ee 0x1d943a6807714da 0x1c032803a8127 0x2c6204dc021000a) (w 0x1e4002409d812e 0xfac1e2869880f3 0xf401a83bd06d2 0x22345f086a306da)) (q (w 0x3c16082c50c62 0x3343ce87911122 0x1d5c56380790242 0x14404e824702de) (w 0x111c049809b0e2e 0x1d3400380770076 0x1e0108057000a 0x1db4393817b0121))))) (q (q (q (q (w 0x143a68077000e 0x189c02a82e0800f 0xd66478004801f 0xd2028c16f0009) (w 0x111c02880558f3a 0x1c002874d0f2e 0x1d7c02b84190532 0x1462648054800f)) (q (w 0x3ac14382b30765 0x1c5c0d58055800a 0x1c5a02bc4fb000e 0xf943b240778d16) (w 0xed4174804680f3 0x175c6128ca10cce 0x1064259876d00f2 0xbcc27d800700ae))) (q (q (w 0x5845b98aa2808f 0x18c416082eb02e6 0x98c19881a104f2 0x1c1238ac7029a) (w 0x13ec02387570566 0x11e010807300ae 0x15c27d80f1000d 0x8fc0e24047808e)) (q (w 0x334412405780c6 0x18c11f811f0376 0xac3b24079800a 0x2d3c4c280490722) (w 0x57c46c8b7308fa 0x5b417180790dbe 0x9940bf8017012e 0x1c123800504c6)))) (q (q (q (w 0x103a015c02109f6 0xb8c018830f038e 0x14c443680db02da 0x1db40108007048e) (w 0xc615480050e4e 0x1d944c182330f8d 0xac15b82af0062 0x14393876d09f6)) (q (w 0x1c9a015c04f008e 0x10643b687170232 0xc60158047000a 0x8c01c80870e85) (w 0xac0188067006e 0x8e02380050042 0x27ec0bf82cd0129 0x91c56c800500ae))) (q (q (w 0xae27d8007090a 0xea444a8181040d 0x45c3ab8765012a 0x1b7c01585370a76) (w 0x30b41238ad911b2 0x1c9c27d8007090a 0x121403b8023008e 0x8e01184fb000e)) (q (w 0x1c9a015c43d0195 0xac0024031808e 0x8e01180310e82 0x13ec00380010532) (w 0xa2011c0210046 0x2e7441382ff03aa 0x39c5a783710cc6 0x27341e784b90792)))))) (q (q (q (q (q (w 0xa623f8483048e 0xe0407c84d9051d 0xa402c83650d0a 0x237400281050906) (w 0xa61a18247139a 0x1ee41e783c91031 0x2ed42ff83eb00b2 0x1c9c4e680290ede)) (q (w 0x14082896b0ebe 0x8412383ff0046 0x71c36382088053 0x91c0cd82011066) (w 0x1416b827c8063 0x9dc55a4039848e 0x1bc19b8068808f 0x23c209837700c6))) (q (q (w 0x1acc1e08a650dbe 0x6040ef8a4d0eae 0x218c2ae8465008e 0xe415f80cf182e) (w 0xacc1328827002e 0x27446e834302de 0x8c4b587270eda 0x111c0038021048e)) (q (w 0x1e014874d000a 0x2082014c0230ebd 0x260c0e880110526 0xc4c06c822b046a) (w 0x91c154886d061e 0x2d3c46c401185e6 0x19145a186df166e 0x5fc00b809f00f2)))) (q (q (q (w 0x441328827012e 0x5b401888dd048e 0x1db41a182e3000a 0x260c52787b68023) (w 0xaa41878313047e 0x2dcc5d6403185e6 0x293c36f869102be 0x60404f80790c9a)) (q (w 0xc4413817f002e 0xb8c008801b012e 0x1db446e834302da 0xffc011802912d6) (w 0x4600280070042 0x5ec00dc44700a1 0x1400380110e9a 0x66402a40078e82))) (q (q (w 0x11f40c140119216 0x96c0c688c90dfe 0x1543e085490332 0x443ab800501d6) (w 0x1943a640118eda 0x1c5c39380110053 0x8c002896b0ebe 0x3212008c021000e)) (q (w 0x11f42d8855d1536 0xd0c46f88e91152 0x2c2437f88028063 0x3bc16880e50062) (w 0x25ac3af87170eda 0xbcc01080070046 0x1e3a080050022 0x1d34223816f0071))))) (q (q (q (q (w 0x2741638b9f090a 0x143af87170e4e 0x2d82008c0070046 0x6c3a64031890a) (w 0x1d7c38b816d0062 0x8c002801112d6 0xa2008c021000e 0x140088007073e)) (q (w 0x84011896b0ebe 0xe7a003c2990e82 0x261c32540118a52 0x75433d81ff0166) (w 0x2a4c04f82ff0582 0x1d8412389cd02c2 0xacc41386c3002e 0x19c0118003006e))) (q (q (w 0x5e01080070832 0x1ff4076816f0461 0x1b0c04b801700ea 0x1421e80370566) (w 0x84003841900ce 0x1c20c807a802f 0x5c00dc7270e2e 0x19c5238036802f)) (q (w 0x84001801b0e6e 0x5e0038419002e 0x8c00b801b17d1 0x5e01080070006) (w 0x5c003802b0001 0x1bfa00dc021000a 0x12743d385850296 0x1d343fe820501da)))) (q (q (q (w 0x140b680070046 0xae220874c8053 0x6c00380050052 0x5242134017802e) (w 0x421e8035065a 0x5c07980210046 0x1bfa00dc007000a 0x3cc2f0802313d6)) (q (w 0xa60038005002e 0x4940aa80971145 0x5c07985e11702 0x1bfa018c007000a) (w 0xacc01889ef13e6 0x3cc2f080230e3e 0x6c0038005002e 0x1ed41598030806b))) (q (q (w 0x5c07980350052 0xac00d8007000a 0x6e00380050036 0x1401080f70001) (w 0x6c00b80070046 0x14179879a8057 0x1dfa018c01b000e 0xc44f786ff0f1e)) (q (w 0x1400b80230056 0xa45c04023800e 0x5c003800502f6 0x1d3200bc0230036) (w 0x1421e84410002 0x60108007002e 0x412a4005805e 0x15dc2de8add03a2))))))) (q (q (q (q (q (q (w 0x177426e808b122e 0x89437b40078002 0x6e0398017800a 0x8638b85e100bd) (w 0x6e00087410036 0x1d7c40d83c70e2d 0x1bdc40d8717005a 0x8e000801b000a)) (q (w 0x305c58e82eb0601 0x14a41a18b89058a 0x12a014c0d7067e 0x317c2eb87971132) (w 0x1bdc014875f0002 0x8c3b6801b000a 0x97c130402b8b16 0x1c5c00082530f82))) (q (q (w 0x8c3b6802b005b 0x1db42928b488057 0xac31e87650046 0x6c25982f30bc6) (w 0x224a017c0050dee 0x2a2c427810d0816 0xd4c29c839308a6 0xbc3af84dd0a6e)) (q (w 0x59c25985e30322 0x35c01587650832 0x400286f70036 0x6e011876d005a) (w 0x1e1c8800712d5 0x1d04039859f0041 0x8600080050dee 0x15042628acb0ebd)))) (q (q (q (w 0x1437b8021058e 0x1d7c29b8aa88047 0x35c01187650ca2 0x8e00286f70042) (w 0x3c3af896b1691 0x6c3a685410c4e 0x1db400286f70042 0x1494190400f8046)) (q (w 0x6b447581be8057 0x2a2c0f480bd03e2 0x175c29c83930ab6 0x1d7c26e853706a6) (w 0x1db400787650056 0x1437b81910046 0x3e00080210036 0xbec08681a90cb5))) (q (q (w 0x174415480970bce 0x3c38b86c50272 0x3e00080050dee 0x1042f386b70019) (w 0x9042fe81bd038a 0x6e00081910a82 0x255414286150031 0x662af815b079e)) (q (w 0x3f400e85e7032d 0xf4c3118bc90dbe 0x74c5ee82d50782 0x76000849d0872) (w 0x15bc48183cb0aa1 0x1a0435c8157044e 0x19ec339864900c2 0x1d343d2801f003a))))) (q (q (q (q (w 0x157c63989810032 0x1cc37b84e109f6 0x6c3b28741000e 0x1e002800f0e4e) (w 0x2a2c0ca861707f9 0xd4c3cb85390726 0x6442ee84dd0a6e 0x17cc09c40198002)) (q (w 0x1d7c00387170bc2 0x3c393801b0032 0x112003c0010e82 0x3c39380070832) (w 0x280451b40078002 0x12fc26182210016 0x438983cf0d8a 0x1c3bb8768801f))) (q (q (w 0x1e00387688033 0x17441ac81a90bcd 0x6442ea82530272 0x70200ec0010a86) (w 0x225c1b48199009a 0x1d941e785270686 0x1d7c40d876d0a32 0x150c0c88429011a)) (q (w 0x6143b2401f8002 0x7c393801b0202 0x643a0801d0e2e 0x1d7c21480050dee) (w 0x1c7a003c007011a 0x40fb4019983a 0x7629483208037 0x1c200fc0010819)))) (q (q (q (w 0x8616387ff02c2 0x1cd2011c0070531 0xae00f8223000e 0xb6000859b0dbd) (w 0x9ba017c00104d5 0x413940318002 0xde00080b8806b 0x94a01cc0010189)) (q (w 0x427b40418002 0x1260008210808f 0x14d2025c0010a1d 0x40f5404f8002) (w 0x15600081b680a3 0x168a02bc0010839 0x42ce40598002 0x186000861680bf))) (q (q (w 0x13a2032c00113b1 0x405f40678002 0x116000804480d3 0xcaa037c0010bcd) (w 0x42cd40718002 0x1de00080c280eb 0x63a03cc0010321 0x4362407b8002)) (q (w 0x22e0008188810f 0x4e2047c0010159 0x42e840918002 0x2560008b908127) (w 0x17ca04dc0010da1 0x408a409d8002 0x150c02f88768003 0x202fc079000e)))))) (q (q (q (q (q (w 0xac3a64001800e 0x17bc22b860680f3 0x10642cf8072813f 0x1e42cb8769003e) (w 0x6c39340a18046 0x28603c80a10037 0x1d92051c59f003d 0x84a050c7170142)) (q (w 0xe9c25840a78742 0x123435486b10c86 0x17bc28183a5054e 0x1fbc06985ab0b5a) (w 0x157c2578605129e 0x2a460584068157 0x19c41e280a6815b 0x2a4513831d08ea))) (q (q (w 0x140c13c80ac814f 0x157c2d585ad17da 0x2b405388b0815b 0x2ac166855f1302) (w 0x1c01584e10e6a 0x7c050858b159a 0x2d43b4875f0832 0x162c00040a780f2)) (q (w 0x601180a70142 0x1d0a011c03b0e65 0x1ca01dc73f0026 0xac0b440a18002) (w 0x1c01180810142 0x17c37c40a18002 0x150c015874d15e6 0x1cdc58d87608057)))) (q (q (q (w 0x1e405a8af30e86 0x28404685430056 0x32000c001000e 0x5d4355402b806e) (w 0x1c5a01bc4a305c6 0x3342c140018002 0x2441548041021a 0x40438093012e)) (q (w 0xa6400f80010bc2 0x274393405f800e 0x17e02f80010122 0x1c02f85e10531) (w 0x2a944d340018002 0x1dc027843d01da 0x1b94003c00107e6 0x5c384404f802e))) (q (q (w 0x1bd2027c04f00bf 0x5c3854079800e 0x1b9a027c04f0123 0x1c6c38e8093800e) (w 0x14c089404f809e 0x258c33f8c050452 0x318c33b864901a6 0xbec4af81d7055a)) (q (w 0x1c5a029c2c70ff6 0x17465b40a1844a 0x1760c98b73014a 0x172050c0a1009d) (w 0x1760ad81930132 0x13e02780a10e0e 0x1cac00380530dd9 0x1ce438f80070d92))))) (q (q (q (q (w 0x13e027870d0e56 0x15e03080570019 0x178404d806f0091 0x28639a806181fe) (w 0x1ee01c807b0061 0x13e3a080a1009d 0x7c2988225001d 0x2e3a007c04f0b16)) (q (w 0x1c5403c81670016 0x24402f804f001e 0x167c00386ec8017 0x2c386872b0e72) (w 0x1c7402e8092800f 0x1c383871b0e3e 0x1cba005c061000f 0xafc0cc81ab092a))) (q (q (w 0x1cb407f828b051a 0x162c2f0800b0e66 0x40038041009e 0x47420140078e82) (w 0x265c34c86bb10be 0x255406e84c1090e 0x5c387866902c2 0x2e000800707fe)) (q (w 0x40058017125d 0x1dd43168c088017 0x27c61b8a210b5a 0x1982007c2c708ea) (w 0x77c04a80df0caa 0x193c27885b507d2 0x3c19184030812 0xb1c3a2852f001f)))) (q (q (q (w 0x1c005870d0002 0x125c00380210017 0x5e003800b07fe 0x162c414800f0e89) (w 0x5c3868001058e 0x1c32005c00b000e 0x1c00582230b3e 0x1ac012802a8017)) (q (w 0x18c03e807f023e 0xf0436e824302d6 0x3b423884c10d0a 0x216c3b181610dea) (w 0x3e005874b000e 0x257c3ec832910e1 0x31c415682b505fa 0x1ffc1cd8b11090e))) (q (q (w 0xb1c007810502ce 0x2c38a87550e96 0x7a005c001000e 0x2c383871f002a) (w 0x121c1bd400b800e 0x46c04b84bd0982 0xbec04582a9006a 0x3fc14582bf03c6)) (q (w 0x178402083ff003e 0x3e0058087000e 0x1d1c484835b011d 0x1a40cc81ab0f9e) (w 0xf540868113019a 0x40828745010e 0x1c005800f003e 0x7a005c7690e4e)))))))) (q (q (q (q (q (q (w 0x2c39d87391902 0x6ea003c001000e 0x15a005c2350116 0x1042f0809b013a) (w 0x1c5c02e801e801f 0x1d3439a8007001e 0x3c0a8801e801f 0x3c0388716801f)) (q (w 0x7a003c741000e 0x2284007c0010206 0x1ba00ac0070a8a 0x5e024828d0352) (w 0x3a00ac0150e81 0x5431d8741127e 0x1c21480070bf6 0x174c1768764802b))) (q (q (w 0x51c23e8b7a8043 0x1c00a8021003e 0x1d040038429001e 0x7c40d8726800f) (w 0x440364015800e 0x543b484850e2e 0x16c0e14011800e 0x90c028806f0352)) (q (w 0x175450884bf149e 0x1c5c3af81670082 0x23424287270eae 0x1d9400380010a8a) (w 0xa640088015003e 0x1da200ac0070832 0x9620c8021808a 0x1d7a015c007002a)))) (q (q (q (w 0x35c242808d11be 0xd60158007003e 0x1d9417685d50e2d 0x5601a80150056) (w 0x1a015c0010ead 0x1c00c80150d0e 0x4404680150b16 0x4401280068023)) (q (w 0x7bc5b588488023 0x440468005090a 0x1e3a68015000e 0x14a008c041002d) (w 0x38c094401582b2 0x5400f40178246 0x129430e808e802b 0x1c25980198002))) (q (q (w 0x96015801f002a 0x1c5c27781ab13fd 0x5401280010a3a 0x5400d8006802b) (w 0x13410e82f8802b 0x334043811105fa 0x6ac14482bf051a 0x1d9200dc0410bbe)) (q (w 0x11dc5154015802a 0x2dc643883d00de 0x9621c83f3093a 0x5401ac177000d) (w 0x111c03b8016802b 0x1c20c829902de 0x2aa200bc6f7002a 0x2e24280875f0a76))))) (q (q (q (q (w 0x35c16384af0502 0xcc11440458e2e 0x19cc33d868112b6 0xbec17f82c303b2) (w 0x44a019c02b002a 0x9d40198c050cde 0x21c4b882bd09b2 0x1d7c01580150a42)) (q (w 0x6e00a80450036 0xce20c80210e4d 0xd400b80150036 0x563b2800702f2) (w 0x10a00bc0a30e2d 0x13644b88a2517a6 0x6200dc0150abe 0x1c25987571262))) (q (q (w 0x9d400f80150b16 0x12cc0b480170002 0xe940044017800e 0x1c25987ef0c0a) (w 0x9a004c0150abe 0x1a0433d822702ae 0x25408740198ce6 0x1ecc1ab835d1892)) (q (w 0x25742af801f0032 0x136422786490cc2 0xac00a8a250a3e 0x1a8c0048279002e) (w 0x136422789810cf6 0x147c460895d144a 0x1c5c00a855f0056 0x53c5f186708013)))) (q (q (q (w 0x28842d884e70a9a 0x284c054846d08ea 0x1d7c01287350c3a 0x14ac0048741003e) (w 0x1c259802b002a 0x263b487170002 0x274033804b0015 0x178403489690e4e)) (q (w 0x542af8af68017 0x2c0cc81ab0ebe 0x1d0401587690012 0x1e0038179002e) (w 0x542af852b171a 0x178c003802b0066 0x14ac043801a8013 0xcc00480150056))) (q (q (w 0x29c2004c5e3000e 0x2e00380150aca 0x159c2d9824d0111 0x31bc5418281007a) (w 0x7c06b8b8915fa 0x14ac005894d0012 0xb1c003802b002a 0x2e2f180070066)) (q (w 0xaa4017808b03c5 0x2af404382bf05f6 0x1042f181ab0066 0x243af800b0e2e) (w 0x1cc003c035000e 0x59c1cc80288013 0x7458e890d166e 0x2438b83490686)))))) (q (q (q (q (q (w 0x1c00f802b0a42 0x213c1b78ca68017 0x27dc00383cf02ce 0x256c530401589b2) (w 0x1da200bc167171e 0x154453400b8016 0x176c008400d801a 0x1ec13080070eda)) (q (w 0x32008c00b0082 0x1db2006c5db00de 0x4600380110026 0xb9c04581e5008d) (w 0x6a41468289007e 0x176c020807b001a 0x3402c803a801b 0x13ec26f800b0ed6))) (q (q (w 0x4003801105e6 0x1dac00680230102 0x13ec26f800b0022 0x2e000800705e6) (w 0x1092008c0070ed9 0x1afc23e8b7503ce 0x2143a980d70a76 0xd7c1ad80650ea2)) (q (w 0x9fc2d985b50c82 0x20c4ad88e10cca 0x4444768c590132 0x2c06b815915c6) (w 0x400f80110012 0x4a004c7690e2e 0x1c26f8761001a 0xfc03740198002)))) (q (q (q (w 0x22c017803103ca 0x2af4008801305ce 0xbcc00c81ab1822 0x1c00480410016) (w 0x1dac0b1875c8027 0x2c00480410026 0xfcc4cd4009800e 0x2e046843b06ea)) (q (w 0x2c01c897914b5 0x5a003c0070966 0x1d04046875f0692 0x1e643b28717000e) (w 0x10a4008801f0012 0x1d92003c7350012 0x2e00480110f32 0x2043af80150ead))) (q (q (w 0x7c046800b0002 0x22003c009000e 0x1e003800b8852 0xbcc008800d0e69) (w 0x1c004808d09be 0xffc00740018002 0x6393800b0002 0x4400080030041)) (q (w 0x18343d140038ed2 0x320c47380750db6 0x1cc4379875b0e92 0x18943cc8005011a) (w 0xc0088a7b0a3a 0xf3c3d140078002 0x1d043af802d0686 0x29ec28e8625011a))))) (q (q (w 0x7c00180011906 0x1d436a40098022 0x29ec28e8625115a 0x1ce41a180050dda) (w 0x2343a380011906 0x1cd400480110006 0xffc08d4005800e 0xc8c00f887f000a)) (w 0x178c0b480050056 0xdc00840058006 0x8003000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h100 h122 h126 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3959 u62 62) u78 78) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u84 := (R (R (R Z4032 u20 20) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722804 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2135,Z3231⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2385,Z3546⟩,⟨Z558,Z1636,Z2613,Z4043⟩,⟨Z901,(R u37 Z1910 37),Z2851,Z901⟩⟩,⟨⟨(R u65 Z64 65),Z1191,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3295⟩,⟨(R u14 Z466 14),(R u85 Z1482 85),(R u79 Z2417 79),Z3668⟩,⟨Z613,(R u36 Z1725 36),Z2649,Z4071⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1960 37),Z2906,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z117 65),(R u84 Z1226 84),Z2256,Z3318⟩,⟨Z500,Z1554,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u14 Z687 14),(R u36 Z1771 36),(R u84 Z2686 84),(R (R Z4131 u62 62) u126 126)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2011,(R u121 Z2939 121),(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1305,(R u101 Z2304 101),Z3488⟩,⟨(R Z538 u15 15),Z1588,Z2541,Z3917⟩,⟨(R u14 Z793 14),(R u36 Z1831 36),Z2812,Z4153⟩,⟨(R u21 Z1085 21),(R Z2058 u100 100),(R u121 Z3041 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R Z1389 u92 92),Z2394,Z3610⟩,⟨Z567,Z1647,(R (R Z2619 u59 59) u179 179),Z4054⟩,⟨(R u84 Z920 84),(R u101 Z1932 101),(R Z2858 u117 117),(R u84 Z920 84)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1205 u20 20),Z2201,Z3299⟩,⟨(R u14 Z472 14),Z1500,Z2425,Z3752⟩,⟨(R Z617 u92 92),Z1729,(R u36 Z2655 36),Z4078⟩,⟨(R u84 Z970 84),(R u37 Z1971 37),Z2911,(R u84 Z970 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2265,Z3323⟩,⟨(R Z507 u78 78),Z1562,Z2480,Z3854⟩,⟨(R u79 Z760 79),Z1785,Z2753,Z4137⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),(R u121 Z2943 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3498⟩,⟨(R u79 Z543 79),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3929⟩,⟨Z797,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2823,(R (R Z4165 u62 62) u126 126)⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),(R (R Z3101 u92 92) u122 122),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R Z2166 u122 122),Z3252⟩,⟨(R u65 Z447 65),Z1393,(R Z2408 u15 15),Z3641⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1654 u92 92),Z2641,Z4058⟩,⟨(R u84 Z924 84),(R u101 Z1936 101),(R (R Z2884 u64 64) u184 184),(R u84 Z924 84)⟩⟩,⟨⟨Z88,Z1216,Z2219,Z3309⟩,⟨(R u14 Z476 14),Z1511,Z2429,Z3757⟩,⟨(R u79 Z657 79),Z1755,(R u36 Z2664 36),Z4120⟩,⟨Z982,(R u101 Z1985 101),(R u57 Z2926 57),Z982⟩⟩,⟨⟨(R u36 Z150 36),(R Z1256 u17 17),(R Z2273 u100 100),Z3352⟩,⟨Z516,(R Z1577 u15 15),Z2485,Z3902⟩,⟨(R u79 Z775 79),Z1811,(R (R Z2778 u53 53) u62 62),Z4141⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2029 36),(R u121 Z3027 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1339 u122 122),(R u14 Z2342 14),Z3506⟩,⟨Z547,(R u79 Z1599 79),(R Z2588 u122 122),Z3933⟩,⟨(R u79 Z811 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2832 u53 53),(R u79 Z811 79)⟩,⟨(R u85 Z1111 85),(R Z2086 u33 33),(R u57 Z3118 57),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2170,Z3260⟩,⟨(R u14 Z460 14),(R u21 Z1462 21),Z2413,Z3661⟩,⟨Z600,(R Z1658 u92 92),Z2645,Z4064⟩,⟨Z936,(R u101 Z1940 101),Z2890,Z936⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1221 84),Z2250,(R Z3313 u126 126)⟩,⟨Z488,Z1527,Z2444,Z3810⟩,⟨(R u14 Z681 14),(R (R Z1760 u97 97) u100 100),Z2678,Z4124⟩,⟨(R u84 Z1031 84),(R u101 Z1997 101),(R u121 Z2935 121),(R u84 Z1031 84)⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1274 121),(R u37 Z2281 37),Z3425⟩,⟨Z528,Z1584,(R u57 Z2490 57),Z3911⟩,⟨(R u14 Z789 14),(R u36 Z1821 36),Z2798,Z4147⟩,⟨(R u21 Z1080 21),Z2046,(R u121 Z3037 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z402,Z1358,Z2366,Z3522⟩,⟨Z554,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3939⟩,⟨Z821,Z1905,Z2840,Z821⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z3150 121),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1381,Z2387,Z3551⟩,⟨Z562,Z1641,(R (R Z2615 u59 59) u179 179),(R (R Z4048 u62 62) u126 126)⟩,⟨Z903,(R u37 Z1911 37),Z2852,Z903⟩⟩,⟨⟨(R u65 Z65 65),Z1197,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3296⟩,⟨Z469,(R u85 Z1488 85),(R u79 Z2418 79),Z3670⟩,⟨(R Z614 u92 92),(R u36 Z1726 36),(R u36 Z2650 36),Z4072⟩,⟨(R u84 Z967 84),(R u37 Z1961 37),Z2907,(R u84 Z967 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z1227 84),Z2259,Z3319⟩,⟨Z501,Z1557,Z2473,Z3822⟩,⟨(R u14 Z690 14),(R u36 Z1773 36),(R u84 Z2688 84),Z4132⟩,⟨(R (R u84 Z1040 84) u92 92),(R u36 Z2016 36),(R u121 Z2940 121),(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3491⟩,⟨(R u79 Z539 79),(R u79 Z1589 79),Z2551,Z3923⟩,⟨Z794,(R u36 Z1834 36),Z2813,Z4162⟩,⟨(R u85 Z1103 85),Z2064,Z3052,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),Z2152,Z3239⟩,⟨(R u65 Z434 65),(R Z1390 u92 92),Z2399,Z3613⟩,⟨Z576,Z1648,Z2630,Z4055⟩,⟨(R u84 Z921 84),(R u101 Z1933 101),Z2859,(R u84 Z921 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u84 Z1213 84),Z2205,Z3300⟩,⟨Z473,Z1501,(R u79 Z2426 79),Z3754⟩,⟨Z618,Z1730,Z2658,Z4115⟩,⟨(R u84 Z971 84),(R u37 Z1972 37),(R u57 Z2923 57),(R u84 Z971 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2268,Z3325⟩,⟨(R Z510 u78 78),Z1566,Z2482,Z3866⟩,⟨(R u79 Z772 79),(R Z1791 u33 33),Z2765,Z4138⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2023 36),(R u121 Z2944 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1336 u92 92) u122 122),(R u14 Z2333 14),Z3500⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),(R (R Z2565 u58 58) u178 178),Z3930⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2824,Z4166⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),(R (R Z3102 u92 92) u122 122),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R Z2167 u122 122),Z3257⟩,⟨(R u65 Z450 65),Z1447,Z2409,Z3642⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1655 u92 92),Z2642,Z4061⟩,⟨(R u84 Z925 84),(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184),(R u84 Z925 84)⟩⟩,⟨⟨(R u1 Z90 1),Z1217,Z2220,Z3310⟩,⟨(R u14 Z477 14),(R u14 Z1512 14),Z2435,Z3765⟩,⟨(R u79 Z660 79),Z1756,Z2674,Z4121⟩,⟨(R Z988 u81 81),(R u101 Z1986 101),(R u57 Z2927 57),(R Z988 u81 81)⟩⟩,⟨⟨Z152,(R u121 Z1265 121),(R Z2274 u100 100),Z3375⟩,⟨Z520,Z1580,Z2486,Z3903⟩,⟨(R u79 Z776 79),(R (R Z1813 u97 97) u100 100),Z2791,Z4144⟩,⟨Z1076,(R u36 Z2030 36),(R u121 Z3028 121),Z1076⟩⟩,⟨⟨Z370,(R (R Z1340 u92 92) u122 122),(R u14 Z2344 14),Z3517⟩,⟨Z548,Z1606,(R Z2589 u122 122),Z3936⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),Z2837,(R u79 Z812 79)⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R (R Z3129 u53 53) u62 62),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1180,Z2181,Z3261⟩,⟨Z462,(R Z1470 u157 157),Z2414,Z3663⟩,⟨Z604,Z1712,Z2646,Z4068⟩,⟨Z954,(R u101 Z1941 101),Z2894,Z954⟩⟩,⟨⟨(R u1 Z103 1),Z1222,Z2252,(R Z3314 u126 126)⟩,⟨Z489,Z1537,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u14 Z683 14),(R (R Z1761 u97 97) u100 100),(R u84 Z2680 84),Z4125⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1998 101),(R u121 Z2936 121),(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z173 84),(R u121 Z1277 121),(R u37 Z2284 37),Z3427⟩,⟨Z532,(R u79 Z1585 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3914⟩,⟨(R u14 Z790 14),(R u36 Z1822 36),(R (R Z2803 u117 117) u126 126),Z4150⟩,⟨(R u21 Z1081 21),Z2047,(R u121 Z3038 121),(R u21 Z1081 21)⟩⟩,⟨⟨Z403,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2379 u78 78) u126 126),Z3524⟩,⟨(R u79 Z555 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z4034⟩,⟨Z822,(R u37 Z1906 37),Z2841,Z822⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3211,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1143 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),Z1384,Z2388,Z3560⟩,⟨Z565,Z1642,(R (R Z2616 u59 59) u179 179),Z4049⟩,⟨(R (R Z904 u17 17) u20 20),(R u37 Z1913 37),(R Z2855 u117 117),(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z66 65),Z1202,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3297⟩,⟨(R u14 Z470 14),(R u85 Z1490 85),Z2420,Z3690⟩,⟨(R Z615 u92 92),(R u36 Z1727 36),Z2652,Z4075⟩,⟨(R u84 Z968 84),(R u37 Z1969 37),Z2908,(R u84 Z968 84)⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2261,Z3321⟩,⟨Z505,Z1558,Z2475,Z3823⟩,⟨(R (R u14 Z692 14) u142 142),(R u36 Z1774 36),(R u84 Z2691 84),Z4133⟩,⟨(R (R u84 Z1041 84) u92 92),(R u36 Z2017 36),(R u121 Z2941 121),(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3495⟩,⟨Z541,(R u79 Z1591 79),Z2560,Z3924⟩,⟨Z795,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2814,(R (R Z4163 u62 62) u126 126)⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R Z3099 u122 122),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1157 85),Z2158,Z3242⟩,⟨(R u65 Z437 65),(R Z1391 u92 92),(R Z2404 u15 15),Z3635⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1652,Z2636,Z4056⟩,⟨(R u84 Z922 84),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z71 65),(R u84 Z1214 84),Z2217,Z3307⟩,⟨Z474,(R u14 Z1503 14),(R u79 Z2427 79),Z3755⟩,⟨(R (R Z644 u5 5) u15 15),Z1732,(R u36 Z2659 36),Z4116⟩,⟨(R u84 Z972 84),(R u37 Z1974 37),(R u57 Z2924 57),(R u84 Z972 84)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R Z2270 u100 100),Z3327⟩,⟨Z512,Z1571,Z2483,Z3868⟩,⟨(R u79 Z773 79),Z1808,Z2766,(R (R Z4139 u62 62) u126 126)⟩,⟨(R u85 Z1060 85),Z2025,(R (R u121 Z2945 121) u122 122),(R u85 Z1060 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1337 u92 92) u122 122),(R u14 Z2336 14),Z3501⟩,⟨(R u79 Z545 79),Z1597,(R (R Z2567 u58 58) u178 178),Z3931⟩,⟨(R u79 Z809 79),(R u37 Z1873 37),(R Z2829 u53 53),(R (R Z4167 u62 62) u126 126)⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),(R (R Z3104 u92 92) u122 122),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),(R Z2168 u122 122),Z3258⟩,⟨Z455,(R u21 Z1449 21),Z2411,Z3644⟩,⟨Z596,Z1656,Z2643,Z4062⟩,⟨Z927,(R u101 Z1938 101),Z2887,Z927⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1219 84),Z2221,(R Z3311 u126 126)⟩,⟨(R u14 Z478 14),(R u14 Z1514 14),Z2437,Z3773⟩,⟨(R (R Z669 u69 69) u78 78),Z1757,Z2675,(R (R Z4122 u62 62) u126 126)⟩,⟨(R u84 Z1018 84),(R u101 Z1995 101),(R u57 Z2928 57),(R u84 Z1018 84)⟩⟩,⟨⟨(R u36 Z156 36),(R u121 Z1268 121),(R Z2275 u100 100),Z3422⟩,⟨Z521,(R u79 Z1582 79),Z2487,Z3909⟩,⟨Z777,(R (R Z1814 u97 97) u100 100),Z2792,Z4145⟩,⟨(R u21 Z1077 21),Z2035,(R u121 Z3029 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z400,Z1341,(R u14 Z2347 14),Z3519⟩,⟨(R u79 Z550 79),Z1608,(R Z2591 u122 122),Z3937⟩,⟨(R u79 Z813 79),(R u101 Z1895 101),Z2838,(R u79 Z813 79)⟩,⟨Z1128,(R u121 Z2096 121),(R u121 Z3143 121),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1182,Z2188,Z3262⟩,⟨Z463,(R u85 Z1475 85),(R u79 Z2415 79),Z3665⟩,⟨Z609,(R u36 Z1723 36),Z2647,Z4069⟩,⟨Z956,Z1958,Z2900,Z956⟩⟩,⟨⟨(R u1 Z104 1),Z1223,Z2253,(R Z3316 u126 126)⟩,⟨Z495,(R (R Z1550 u78 78) u126 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u14 Z684 14),Z1765,(R u84 Z2682 84),Z4129⟩,⟨(R (R u84 Z1037 84) u92 92),(R u101 Z2000 101),(R u121 Z2937 121),(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u84 Z175 84),(R u121 Z1280 121),(R u37 Z2287 37),Z3445⟩,⟨(R Z533 u15 15),Z1586,(R u121 Z2516 121),Z3915⟩,⟨(R u14 Z791 14),(R u36 Z1825 36),Z2806,Z4151⟩,⟨(R u21 Z1082 21),Z2051,(R u121 Z3039 121),(R u21 Z1082 21)⟩⟩,⟨⟨Z404,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3525⟩,⟨(R u79 Z556 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2604,Z4040⟩,⟨Z823,(R u37 Z1907 37),Z2849,Z823⟩,⟨(R u21 Z1133 21),(R Z2112 u97 97),Z3225,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R Z1388 u92 92),Z2390,Z3608⟩,⟨Z566,Z1646,(R (R Z2618 u59 59) u179 179),Z4050⟩,⟨(R (R Z906 u17 17) u20 20),(R Z1931 u166 166),(R Z2856 u117 117),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1203 u20 20),Z2198,Z3298⟩,⟨(R u14 Z471 14),(R u85 Z1493 85),(R u79 Z2424 79),Z3697⟩,⟨(R Z616 u92 92),(R u36 Z1728 36),(R u36 Z2653 36),(R (R Z4077 u62 62) u126 126)⟩,⟨(R u84 Z969 84),(R u37 Z1970 37),Z2910,(R u84 Z969 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),Z2262,Z3322⟩,⟨(R Z506 u78 78),Z1560,Z2478,Z3825⟩,⟨(R u79 Z756 79),(R u36 Z1775 36),(R Z2694 u100 100),Z4134⟩,⟨(R u21 Z1044 21),Z2019,(R u121 Z2942 121),(R u21 Z1044 21)⟩⟩,⟨⟨Z285,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3496⟩,⟨Z542,Z1592,(R (R Z2562 u58 58) u178 178),Z3925⟩,⟨Z796,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2815,Z4164⟩,⟨(R u85 Z1105 85),(R u57 Z2070 57),(R (R Z3100 u92 92) u122 122),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R Z2164 u122 122),Z3246⟩,⟨(R u65 Z441 65),(R Z1392 u92 92),(R Z2406 u15 15),Z3639⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1653 u92 92),Z2639,Z4057⟩,⟨(R u84 Z923 84),(R u101 Z1935 101),(R (R Z2881 u64 64) u184 184),(R u84 Z923 84)⟩⟩,⟨⟨Z87,(R u84 Z1215 84),Z2218,Z3308⟩,⟨Z475,(R u14 Z1506 14),(R u79 Z2428 79),Z3756⟩,⟨(R u79 Z656 79),(R Z1737 u33 33),(R u36 Z2661 36),Z4117⟩,⟨Z980,(R Z1983 u167 167),(R u57 Z2925 57),Z980⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1251 57),(R Z2271 u100 100),Z3328⟩,⟨Z515,(R Z1574 u15 15),Z2484,Z3872⟩,⟨(R u79 Z774 79),Z1809,(R (R Z2777 u53 53) u62 62),Z4140⟩,⟨(R u85 Z1066 85),(R u36 Z2028 36),(R u121 Z3026 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1338 u92 92) u122 122),Z2340,Z3505⟩,⟨Z546,(R u79 Z1598 79),Z2586,Z3932⟩,⟨(R u79 Z810 79),(R u37 Z1875 37),(R Z2830 u53 53),(R u79 Z810 79)⟩,⟨(R u85 Z1110 85),(R u57 Z2083 57),(R u57 Z3117 57),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R Z2169 u122 122),Z3259⟩,⟨Z459,(R u21 Z1456 21),(R u79 Z2412 79),Z3649⟩,⟨Z598,(R Z1657 u92 92),Z2644,(R (R Z4063 u62 62) u126 126)⟩,⟨Z929,(R u101 Z1939 101),Z2889,Z929⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1220 84),Z2222,(R Z3312 u126 126)⟩,⟨Z479,(R u14 Z1517 14),Z2439,Z3774⟩,⟨(R u14 Z674 14),Z1758,(R u84 Z2677 84),Z4123⟩,⟨(R u84 Z1027 84),(R u101 Z1996 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u84 Z1027 84)⟩⟩,⟨⟨(R u36 Z159 36),(R u121 Z1271 121),(R u37 Z2278 37),Z3424⟩,⟨Z522,Z1583,Z2488,Z3910⟩,⟨(R u14 Z788 14),(R u36 Z1819 36),Z2795,(R (R Z4146 u62 62) u126 126)⟩,⟨(R u21 Z1078 21),Z2045,(R u121 Z3036 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z401,Z1352,Z2356,Z3521⟩,⟨(R u79 Z551 79),Z1609,(R Z2592 u122 122),(R (R Z3938 u62 62) u126 126)⟩,⟨Z820,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2839,Z820⟩,⟨Z1129,(R u121 Z2100 121),(R u121 Z3144 121),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1190,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u14 Z465 14),(R u85 Z1481 85),Z2416,Z3666⟩,⟨(R Z612 u92 92),(R u36 Z1724 36),Z2648,Z4070⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1959 37),Z2901,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1225 84),Z2255,Z3317⟩,⟨Z499,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u14 Z685 14),(R u36 Z1770 36),Z2684,Z4130⟩,⟨(R u84 Z1038 84),Z2009,(R u121 Z2938 121),(R u84 Z1038 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1288,(R u37 Z2290 37),Z3446⟩,⟨(R Z534 u15 15),(R u79 Z1587 79),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3916 u62 62) u126 126)⟩,⟨(R u14 Z792 14),(R u36 Z1828 36),Z2811,(R (R Z4152 u62 62) u126 126)⟩,⟨(R u21 Z1083 21),Z2057,(R u121 Z3040 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z405,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3545⟩,⟨(R u79 Z557 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z4041⟩,⟨Z883,(R u37 Z1908 37),Z2850,Z883⟩,⟨(R u21 Z1140 21),Z2117,Z3227,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
