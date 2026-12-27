import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2722154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (lf 15369281669) (lf 127008023109831) (lf 61029808365639)) (node (node (lf 13758505101) (lf 126456722931776) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 14966972559) (lf 2023651)) (node (lf 14295670933) (lf 30239925518358) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 12684894357) (lf 11732417495893935570990) (lf 69825498701903) (lf 3195173))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 15503646887) (lf 57179973926920) (lf 8781695141208057757862)) (node (node (lf 44533509398537) (lf 1753174) (lf 44533509398537) (lf 44533509398537)) (lf 8781505959783715618958) (lf 1728595) (lf 17114783927)) (node (lf 118207768879251) (lf 4228341787) (lf 1117015867454570708) (lf 141304359002361)) (node (lf 12819062927) (lf 140200551833775) (lf 14967070935) (lf 3178801))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 1044931881714614408) (lf 7315628109) (lf 68726792429613)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 51132995624981) (lf 8523833403)) (node (lf 18143619768341) (lf 35738221977645) (lf 53332555817045) (lf 3187075)) (node (lf 1297071879269580816) (lf 141300197630113) (lf 141302345490649) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 138550545711156) (lf 13745036271621) (lf 13745036271621)) (lf 7315234853) (lf 7449747535) (lf 1648386740299874350)) (node (lf 10182981044251920580612) (lf 32988906012708) (lf 1761367) (lf 141304224768237)) (node (lf 972865490711134344) (lf 12953559213) (lf 123709890928845) (lf 3277077)) (node (lf 12953329809) (lf 11953940565911115702276) (lf 55531981545509) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 126458200178887) (lf 495453140528414790)) (node (node (lf 918828891648401540) (lf 139650862661696) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 6510223439) (lf 2056403)) (node (lf 30238247673875) (lf 105015642742935) (lf 9076798002144061472918) (lf 141304358985967)) (node (lf 846764701211852940) (lf 12953575611) (lf 12913288357932669026382) (lf 3162407))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 127005338427527) (lf 745551) (lf 1908841)) (node (node (lf 97316510998665) (lf 125359358771296) (lf 97316510998665) (lf 97316510998665)) (lf 1369121227842879504) (lf 6107619411) (lf 2039929)) (node (lf 100615582834823) (lf 12685107355) (lf 1117015867454554264) (lf 141304358969537)) (node (lf 14966513807) (lf 1581121) (lf 17114587351) (lf 3227955))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 15906513101) (lf 139104127590605)) (node (node (lf 12013756563) (lf 2064508) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 50583239802900) (lf 16980598971)) (node (lf 17593863946260) (lf 11658630518499585720364) (lf 68725987057749) (lf 3260675)) (node (lf 1319057) (lf 9445602264933595480224) (lf 141302345441441) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 117659958689846) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906250925) (lf 7449862223) (lf 140203773255855)) (node (lf 117108257235091) (lf 103366241173668) (lf 52232641372183) (lf 141304224522429)) (node (lf 155037179789339) (lf 139100905971885) (lf 15101305037) (lf 3211543)) (node (lf 123708011454617) (lf 125908377182341) (lf 468429893160960036) (lf 3342685)))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 56628540137479) (lf 7047012421) (lf 131407277777095)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 11879702671) (lf 53331750395921) (lf 1728691)) (node (lf 47832447000599) (lf 1107989974220161174) (lf 119311441764505) (lf 141304358756543)) (node (lf 990895282450497676) (lf 140200686117047) (lf 15101321435) (lf 3309863))) (node (node (node (lf 13221666949) (lf 136349106503696) (lf 13221666949) (lf 13221666949)) (lf 15637733541) (lf 1794255) (lf 8121032805)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460909) (lf 14698586323) (lf 140754200477912)) (node (lf 14429642899) (lf 16845889723) (lf 8255152219) (lf 141304224555201)) (node (lf 999903581619568782) (lf 35738289143840) (lf 53332690051153) (lf 3309885))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 13758931085) (lf 138554371768524)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 121510599237829) (lf 2072701)) (node (lf 119307817394327) (lf 12953559227) (lf 12839492374438441861196) (lf 3350935)) (node (lf 12953329817) (lf 5704884293) (lf 9445746397715736690848) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 1490998) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 14027448519) (lf 1007715)) (node (lf 10268876933) (lf 103366241058964) (lf 51682885550102) (lf 1153060609606779068)) (node (lf 12550627475) (lf 1564735) (lf 16980353237) (lf 3326231)) (node (lf 55528894275589) (lf 5839118407) (lf 130307497435301) (lf 3293535)))) (node (node (node (node (lf 1409392645) (lf 3309947) (lf 1409392645) (lf 1409392645)) (lf 12282355879) (lf 7046995977) (lf 127008828350631)) (node (node (lf 11745222791) (lf 139652204838996) (lf 11745222791) (lf 11745222791)) (lf 16040452263) (lf 123159329751244) (lf 16712130775)) (node (lf 10256777027746147745798) (lf 4228358203) (lf 136904298930389) (lf 9445881521099733975230)) (node (lf 14966595735) (lf 12819325111) (lf 140202833862863) (lf 3244331))) (node (node (node (lf 1543577607) (lf 100065759117336) (lf 1543577607) (lf 1543577607)) (lf 15637815461) (lf 6241787981) (lf 16712016101)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 14698569875) (lf 8523849851)) (node (lf 14429905047) (lf 1548349) (lf 14967087323) (lf 1157564759124213952)) (node (lf 35736342700049) (lf 141300197744817) (lf 53332622934096) (lf 3277119))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 8707854109071898083468) (lf 69826438291535)) (node (lf 46730922074117) (lf 33538661834789) (lf 990910679573217428) (lf 68727664902236)) (node (lf 720660063086346376) (lf 16980091067) (lf 15101305051) (lf 3326223)) (node (lf 15101075617) (lf 5704818693) (lf 15504023779) (lf 3227987))) (node (node (node (lf 684626317392527492) (lf 116561118134336) (lf 684626317392527492) (lf 684626317392527492)) (lf 1433647) (lf 14966972615) (lf 811059)) (node (lf 117108257235077) (lf 30239992635415) (lf 135804250415303) (lf 69827243663455)) (node (lf 14832378011) (lf 69823350956087) (lf 53332690034775) (lf 3244321)) (node (lf 11611185285) (lf 6912794631) (lf 1062975421309026468) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 118211393151111) (lf 61029808365607)) (node (node (lf 11610988677) (lf 1572928) (lf 11610988677) (lf 11610988677)) (lf 3154436111) (lf 16040714383) (lf 2023635)) (node (lf 117110136283269) (lf 34088551759894) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 14832378005) (lf 11732696719620923932718) (lf 69825364451415) (lf 3227941))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (lf 15503515783) (lf 57179973910536) (lf 9076843046387410583718)) (node (node (lf 2951623176328392572936) (lf 136353804124246) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1450033) (lf 5839167571) (lf 16577781975)) (node (lf 10268893319) (lf 8254906427) (lf 1008925627905638552) (lf 141304359002337)) (node (lf 14966546575) (lf 17114325175) (lf 17114587355) (lf 3211569))) (node (node (node (lf 4765048839) (lf 125354526933016) (lf 4765048839) (lf 4765048839)) (lf 127554490237064) (lf 6241755149) (lf 68726792233005)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 46734814781461) (lf 13946306041455445753914)) (node (lf 13745439023113) (lf 68723839311925) (lf 68725987057755) (lf 3195139)) (node (lf 1297089473536073752) (lf 869299194305052832) (lf 123710025179297) (lf 3227973))) (node (node (node (lf 1140924421) (lf 139650057355316) (lf 1140924421) (lf 1140924421)) (lf 7315365933) (lf 6375989319) (lf 140203773452495)) (node (lf 10182981059645083369476) (lf 32988906012692) (lf 52232641470535) (lf 141304224768189)) (node (lf 972865490711117960) (lf 139101174472877) (lf 139103322218709) (lf 3293461)) (node (lf 15100813457) (lf 125908377247941) (lf 59930162274341) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3260783) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 117661570228358) (lf 495453140528414758)) (node (node (lf 1216014783430647814) (lf 117661971955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4058562945784431820814) (lf 53331750412305) (lf 2056371)) (node (lf 47830433718291) (lf 135802505322663) (lf 9076798001593970114710) (lf 141304358985919)) (node (lf 990879889287708812) (lf 140200686117051) (lf 12913288357382577635406) (lf 3211559))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 127005875298439) (lf 181425459019852) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 5839151123) (lf 141303956185305)) (node (lf 118207768879239) (lf 16845873339) (lf 1794139) (lf 141304358772929)) (node (lf 855771900466610318) (lf 35738356260897) (lf 17114587343) (lf 3309875))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 14027432077) (lf 139104127590573)) (node (node (lf 14161240211) (lf 2080894) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 46734747664404) (lf 17114816731)) (node (lf 13745371906056) (lf 11658900736126696767532) (lf 68725987057741) (lf 3293443)) (node (lf 1581217) (lf 1153027620231053472) (lf 8302034753247350751392) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 6375989263) (lf 139654017630382)) (node (lf 12147925139) (lf 103366241173652) (lf 51682885648454) (lf 139104127525053)) (node (lf 1269907) (lf 16980091061) (lf 16980386013) (lf 3227927)) (node (lf 1351717) (lf 116561924366468) (lf 486445941139210276) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 1324087980348203014) (lf 4765294601) (lf 128108608413863)) (node (node (lf 11745239183) (lf 1736788) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 6510223377) (lf 1126035161941164210)) (node (lf 47832446984211) (lf 1107986125593821334) (lf 136904298930391) (lf 140204578824383)) (node (lf 990895282853150860) (lf 12953575599) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 11879637129) (lf 14631420108) (lf 136904835916005)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 14295916691) (lf 136905708339416)) (node (lf 118209782145171) (lf 12550824091) (lf 6376087635) (lf 141303956119745)) (node (lf 999903581619536014) (lf 35738289045536) (lf 53332690051105) (lf 3326269))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 15906611405) (lf 130307430383788)) (node (lf 46730922074131) (lf 12550824083) (lf 121510599237781) (lf 68727732019293)) (node (lf 119307280507017) (lf 139101174472891) (lf 12839492372788973043788) (lf 3178761)) (node (lf 15100813465) (lf 6778626117) (lf 9445746396616225063072) (lf 3293515))) (node (node (node (lf 9731907717) (lf 136351656640566) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 14966989007) (lf 1007699)) (node (lf 12147957909) (lf 1499191) (lf 119311441748167) (lf 1139548160517701820)) (node (lf 14698111123) (lf 35738356244535) (lf 16980353229) (lf 3244315)) (node (lf 1315079681447600132) (lf 6912860231) (lf 1062977070778040516) (lf 3318163)))) (node (node (node (node (lf 4630618117) (lf 3342715) (lf 4630618117) (lf 4630618117)) (lf 11745419399) (lf 57179973926980) (lf 131407143297191)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 12819226767) (lf 114912791199888) (lf 16712130743)) (node (lf 10256777044238822162438) (lf 4094124083) (lf 123709622493337) (lf 9445881521099197104318)) (node (lf 10403111055) (lf 140200551866551) (lf 15101321423) (lf 3260715))) (node (node (node (lf 2617319431) (lf 105563317338136) (lf 2617319431) (lf 2617319431)) (lf 15637717129) (lf 7315529805) (lf 136355080093924)) (node (node (lf 3422724115) (lf 138553766936676) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 981902380739747986) (lf 8389615707)) (node (lf 118209782145159) (lf 35738222026805) (lf 14967070875) (lf 1157564758855778496)) (node (lf 53328528744465) (lf 141300197744801) (lf 53332622934048) (lf 3309887))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 1695823) (lf 69826438291503)) (node (lf 46732801155093) (lf 33538661834773) (lf 972894631594852500) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 106115557138605) (lf 139103053766869) (lf 3178773)) (node (lf 10805780625) (lf 6778560517) (lf 1876069) (lf 3277139))) (node (node (node (lf 9731940485) (lf 117660629778496) (lf 9731940485) (lf 9731940485)) (lf 3288719399) (lf 16040714439) (lf 679987)) (node (lf 117110136316053) (lf 34638307581975) (lf 119311441649815) (lf 69827243663423)) (node (lf 10403094669) (lf 69823350956079) (lf 69825498701915) (lf 3293473)) (node (lf 15369347237) (lf 56630687948871) (lf 1062977070777794724) (lf 3342691))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (lf 125906229502117) (lf 127007486173319) (lf 56631493189671)) (node (node (lf 13758472325) (lf 136352327729216) (lf 13758472325) (lf 13758472325)) (lf 7449468967) (lf 8781650092566125265038) (lf 2023603)) (node (lf 7822230218758660702340) (lf 105015642841255) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 12684894349) (lf 11732696719070832541742) (lf 69825364418639) (lf 3309861))) (node (node (node (lf 10000343173) (lf 116557896908816) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 647245) (lf 9076870068535266164902)) (node (node (lf 2951695233922430500872) (lf 138552827412566) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 35737416622097) (lf 6107603027) (lf 16577781943)) (node (lf 12282175639) (lf 4501284810151336230938) (lf 1117012018962530456) (lf 141304359002305)) (node (lf 14966841499) (lf 17114325167) (lf 140202699579599) (lf 3309873))) (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 127555161342088) (lf 14027432133) (lf 1639370194458083372)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 3959840787) (lf 51132995510293) (lf 17114833147)) (node (lf 18143619768329) (lf 68723839311917) (lf 68725718605909) (lf 3227907)) (node (lf 1297089473536073744) (lf 1153027620231151792) (lf 141302345474265) (lf 3211591))) (node (node (node (lf 1677795333) (lf 105565330604086) (lf 1677795333) (lf 1677795333)) (lf 11879686309) (lf 7449731143) (lf 140203773452463)) (node (lf 10268876947) (lf 29140413874196) (lf 52232641470487) (lf 141304224653533)) (node (lf 155035032051730) (lf 16980123837) (lf 15101305045) (lf 3326229)) (node (lf 15101075617) (lf 117111747289221) (lf 486445941139456068) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 126457663250566) (lf 468430992672604198)) (node (node (lf 9731956871) (lf 123159530176596) (lf 9731956871) (lf 9731956871)) (lf 11879702695) (lf 6510223437) (lf 1859795)) (node (lf 30238247673863) (lf 855784546461073558) (lf 123709622509781) (lf 141304358887647)) (node (lf 990895282853200020) (lf 106115691372719) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 1695949) (lf 7047274597)) (node (node (lf 7674566190327676371080) (lf 1835104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 12470404365078758055954) (lf 1153058410315186392)) (node (lf 118209782161559) (lf 12819325107) (lf 6376104027) (lf 141304224751841)) (node (lf 999887088542466190) (lf 35738221944865) (lf 9371954918371161194702) (lf 3178813))) (node (node (node (lf 10134610055) (lf 139648178307096) (lf 10134610055) (lf 10134610055)) (lf 163831125229612) (lf 14832738501) (lf 130307497500845)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 50583239688212) (lf 17114816699)) (node (lf 17593863946248) (lf 11658900734477227950124) (lf 68725718556749) (lf 3318163)) (node (lf 1843361) (lf 1153027620096835744) (lf 9445746397716005191840) (lf 3195211))) (node (node (node (lf 9731907719) (lf 125356540198966) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 7449731087) (lf 131407076245678)) (node (lf 14295408787) (lf 99517749035156) (lf 51682885648406) (lf 1153060609606910172)) (node (lf 1532059) (lf 16980091053) (lf 139103053717709) (lf 3277079)) (node (lf 29140078338053) (lf 125358017388676) (lf 130307766132933) (lf 3244383)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 1324114368627269638) (lf 5436399625) (lf 131407143526599)) (node (node (lf 13892722831) (lf 136353669906516) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 123709085573265) (lf 17114800375)) (node (lf 47832446984199) (lf 1107989974220062870) (lf 123709622509721) (lf 9445881521099734106334)) (node (lf 10805797015) (lf 140200686117039) (lf 140202833862871) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637815463) (lf 1679437) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 14698602707) (lf 140754200363224)) (node (lf 12282159239) (lf 16845856923) (lf 8255168603) (lf 1157564759124410592)) (node (lf 999903581216882830) (lf 35738154827808) (lf 53332689952801) (lf 3211583))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 12483674284) (lf 14832738445) (lf 138554371571884)) (node (lf 46732801122323) (lf 837769598330101906) (lf 119311307415701) (lf 68727731888189)) (node (lf 119307280490633) (lf 12685107381) (lf 123709890978005) (lf 3211529)) (node (lf 12953329809) (lf 5167947781) (lf 6913040483) (lf 3342667))) (node (node (node (lf 10268778629) (lf 138550679928886) (lf 10268778629) (lf 10268778629)) (lf 15906218125) (lf 16040730831) (lf 1007667)) (node (lf 14295441557) (lf 34638307680295) (lf 122610110881991) (lf 1153060608667254972)) (node (lf 12550627475) (lf 69823350956091) (lf 9298167940976811344076) (lf 3293467)) (node (lf 1315106069726666756) (lf 6912925767) (lf 1062977070778040484) (lf 3342687)))) (node (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 15503581351) (lf 43985163288584) (lf 9076870068535266394310)) (node (node (lf 13892968591) (lf 125358687682646) (lf 13892968591) (lf 13892968591)) (lf 16040583343) (lf 123159329751184) (lf 17114783975)) (node (lf 10268893331) (lf 8254890043) (lf 136903762026649) (lf 9445881518900173848766)) (node (lf 12819062935) (lf 17114325179) (lf 17114603743) (lf 3309867))) (node (node (node (lf 4764803079) (lf 116558433779736) (lf 4764803079) (lf 4764803079)) (lf 96768164659336) (lf 6241755205) (lf 1941613)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 1744981) (lf 8389615675)) (node (lf 7896026202252887867526) (lf 68723839311931) (lf 9224371956933029675162) (lf 1157563659344150720)) (node (lf 53330676293657) (lf 141300197728433) (lf 53332622835744) (lf 3326271))) (node (node (node (lf 13745036271623) (lf 1474612) (lf 13745036271623) (lf 13745036271623)) (lf 7315267629) (lf 5436465223) (lf 69826438094895)) (node (lf 46732801122309) (lf 29140480991253) (lf 990909030104334484) (lf 68727664771132)) (node (lf 972865490711134356) (lf 12953559221) (lf 14832853205) (lf 3195157)) (node (lf 12953329817) (lf 55531042086981) (lf 59930162520133) (lf 3342675))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 13893165199) (lf 67076786634802)) (node (lf 12147925125) (lf 34088551858214) (lf 118211661586583) (lf 69827243532351)) (node (lf 12684845197) (lf 69823216705591) (lf 53332690001999) (lf 3326241)) (node (lf 12148056197) (lf 56630687883271) (lf 1892455) (lf 3178861))))) (node (node (node (node (node (lf 141838207991812) (lf 3211631) (lf 141838207991812) (lf 141838207991812)) (lf 125906229436549) (lf 127008023044231) (lf 61029808136231)) (node (node (lf 13758734477) (lf 138551351017536) (lf 13758734477) (lf 13758734477)) (lf 4228243471) (lf 1712209) (lf 2056419)) (node (lf 1237015) (lf 100617327796375) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 14832607373) (lf 106115691405495) (lf 12913153249393756520526) (lf 3326245))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 745549) (lf 9076870067985174806694)) (node (node (lf 2951695242168969052172) (lf 139652339056726) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416605713) (lf 5704933395) (lf 16577650871)) (node (lf 14429659287) (lf 12819341499) (lf 1117015867454570648) (lf 141304358969569)) (node (lf 12819030159) (lf 9371810785588751548590) (lf 14967038159) (lf 3195187))) (node (node (node (lf 10134560903) (lf 1245208) (lf 10134560903) (lf 10134560903)) (lf 127555161325704) (lf 14832771277) (lf 1639378441399271468)) (node (node (lf 14161207443) (lf 2031736) (lf 14161207443) (lf 14161207443)) (lf 11289668611578937106450) (lf 50583239802948) (lf 16980599003)) (node (lf 18143619751945) (lf 68723570810925) (lf 53332555767885) (lf 3252619)) (node (lf 1319065) (lf 1153027620231151776) (lf 141302345441489) (lf 3227975))) (node (node (node (lf 1677860873) (lf 116560447045686) (lf 1677860873) (lf 1677860873)) (lf 12685025453) (lf 5302181903) (lf 131407143362735)) (node (lf 99516071190675) (lf 32988905898004) (lf 47834326425623) (lf 141304224653501)) (node (lf 155037179535378) (lf 12685058221) (lf 139103322218701) (lf 3162391)) (node (lf 106113677861009) (lf 125907840311429) (lf 486445941139456036) (lf 3293533)))) (node (node (node (node (lf 9798992004) (lf 3309935) (lf 9798992004) (lf 9798992004)) (lf 56628003266567) (lf 5436399685) (lf 495453140528185382)) (node (node (lf 96216999387271) (lf 125358553464916) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 5436448785) (lf 1859763)) (node (lf 47830433718279) (lf 1107989974220161190) (lf 136903762043093) (lf 141304358887615)) (node (lf 990895282853200012) (lf 12953575607) (lf 140202833862875) (lf 3260711))) (node (node (node (lf 11074183301) (lf 1179664) (lf 11074183301) (lf 11074183301)) (lf 11879637157) (lf 1794253) (lf 8121032807)) (node (node (lf 7674638247921714299016) (lf 136354475212896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 14430150867) (lf 140754200477928)) (node (lf 12282159251) (lf 12819325083) (lf 6241869907) (lf 141304224751809)) (node (lf 999903581619568790) (lf 35738289143856) (lf 1843297) (lf 3277117))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 15906480325) (lf 139104127393965)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 117112149942421) (lf 1144052860663316666)) (node (lf 17593863929864) (lf 106115557187765) (lf 12839366271999406669900) (lf 3326211)) (node (lf 10805780625) (lf 1613893) (lf 9445746397716005126304) (lf 3244363))) (node (node (node (lf 10268778631) (lf 126456051843126) (lf 10268778631) (lf 10268778631)) (lf 15906218149) (lf 4058707078566841466894) (lf 139654017433774)) (node (lf 117110136283283) (lf 846776247694688404) (lf 47834259308566) (lf 1153060609606910140)) (node (lf 1794203) (lf 9298023808194401697964) (lf 14832804045) (lf 3293463)) (node (lf 55528894341157) (lf 1630279) (lf 128108474179749) (lf 3277151)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 1324114369164140550) (lf 5436383241) (lf 131407143526567)) (node (node (lf 113811198713999) (lf 138552693194836) (lf 113811198713999) (lf 113811198713999)) (lf 11745419407) (lf 123709085556881) (lf 16712130791)) (node (lf 10256632912558071889926) (lf 9076653868811560468630) (lf 136903762043033) (lf 9445881521099734106302)) (node (lf 12819112087) (lf 17114341567) (lf 15101321431) (lf 3195179))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 15637733513) (lf 5436448837) (lf 16712016103)) (node (node (lf 1204243) (lf 1867876) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 14430134419) (lf 2056315)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 4501428942933745877018) (lf 1157564759124410560)) (node (lf 1318945) (lf 106115691421873) (lf 53332555735073) (lf 3244351))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 15906480269) (lf 1957999)) (node (lf 29138736029701) (lf 1482805) (lf 990910679573217476) (lf 68726792364093)) (node (lf 119307817394313) (lf 139100906021045) (lf 139103322218715) (lf 3244303)) (node (lf 15100813457) (lf 6778691653) (lf 194620404039779) (lf 3162451))) (node (node (node (lf 10268844169) (lf 139650191573046) (lf 10268844169) (lf 10268844169)) (lf 8707709976289488437388) (lf 14027448463) (lf 811091)) (node (lf 99516071190661) (lf 34638307680279) (lf 122610110881943) (lf 2089087)) (node (lf 12684894363) (lf 35738356211759) (lf 1826911) (lf 3326235)) (node (lf 12148121765) (lf 5839052807) (lf 1044961022799544484) (lf 3228003)))) (node (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 12282290311) (lf 57179302821896) (lf 9076870068535266394278)) (node (node (lf 927837190414786694) (lf 126458199326806) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 123159329734800) (lf 17114783959)) (node (lf 100615582834835) (lf 4228341811) (lf 136904298930329) (lf 9408965512754617893054)) (node (lf 14966546583) (lf 12819292335) (lf 140202699612375) (lf 3326251))) (node (node (node (lf 2617434119) (lf 117657945423896) (lf 2617434119) (lf 2617434119)) (lf 127555161342116) (lf 7315497029) (lf 68726792429645)) (node (node (lf 3025491222364862709779) (lf 1884262) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 51132995625029) (lf 8523833435)) (node (lf 1253401) (lf 68723570860085) (lf 1810525) (lf 3162371)) (node (lf 53330676293649) (lf 141300197728417) (lf 53332488618016) (lf 3350935))) (node (node (node (lf 1677795335) (lf 136351522422836) (lf 1677795335) (lf 1677795335)) (lf 4094009381) (lf 6376005711) (lf 1648378493358686254)) (node (lf 10182836929063844724740) (lf 33538661720085) (lf 990910679573102740) (lf 68726725247036)) (node (lf 972861642219094152) (lf 139101174472885) (lf 16980353243) (lf 3227925)) (node (lf 15100813465) (lf 55531042021381) (lf 59930162520101) (lf 3178845))) (node (node (node (lf 11611021453) (lf 125357211287616) (lf 11611021453) (lf 11611021453)) (lf 7449485359) (lf 16040845519) (lf 2056439)) (node (lf 14295408773) (lf 34088551858198) (lf 122609976533143) (lf 69826438225983)) (node (lf 14832328845) (lf 69823216672815) (lf 69825498701911) (lf 3178789)) (node (lf 15369412773) (lf 12027736550504854511622) (lf 61029942616103) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bca469c3f509d5 0x1a1418a48d58ae2 0x36c0a4430d861a 0x80c1b382f0862b) (w 0xb24188420381fa 0x3f40fe82f091af 0x236e35c870491b3 0x62246ec4a309d9)) (q (w 0x131a46fc26b04da 0x952470c6d90ce6 0x1c121c5c38b072a 0x114404448e38ce6) (w 0x239e06d82e291cb 0x169428048e98576 0x1dfc0fa48eb8d3e 0x1c39f874111db))) (q (q (w 0x23c611983c291df 0x187a479c29f013d 0x52247ac6850d1e 0x7dc32948f78222) (w 0x133c22782ef03fe 0x1a2438a48f98d22 0x19c0a648fb8d06 0x23fe33a82fe91fb)) (q (w 0x24062cd85910865 0x3a481c67b09d9 0x1364018890581da 0x1a2426c490789ae) (w 0xaec17f49098dda 0x243636286ec9217 0x243e16982d1074d 0x1412488c4a30991)))) (q (q (q (w 0x245609389138d3e 0x245e07380f7001d 0x47448cc123001d 0x140c34185089237) (w 0x1426406878e8a07 0x221a3c7c7211219 0x58248ec8b103b2 0xe4c12a491f83a6)) (q (w 0x7440b049218712 0x24962ea86089247 0x249e36287250de1 0x24a645781d91109) (w 0x24ae3948721110d 0x24ac468872f1111 0x24b640b87cc9257 0x20063f2880d1001))) (q (q (w 0x249a497c6c50de1 0x128c275493186be 0x74c491887c9267 0xe5c38c493582c2) (w 0x24e633b84ea926f 0x233446787251109 0xe3c43b492b9256 0xe8c186493b872e)) (q (w 0x24fe33b85e8927b 0x250635083a30621 0x250e442863910fd 0x1c024a2c6a70621) (w 0x19cc38049478d72 0x132a4a5c4eb1293 0x1ae4381494d8946 0x254636286ee929f))))) (q (q (q (q (w 0x9524a9c2c91281 0xde4382495583ee 0x1624acc6b912af 0x1c8c497495b8446) (w 0x257e364833692bb 0xbaa4b0c1c70355 0x71c0ac49638d0a 0x259e158825492cb)) (q (w 0xbf24b4c2bb05c9 0x6b2141c2870506 0x115c379496b838e 0x1dbe3a6876e92db) (w 0x25be43180fb1131 0x224a4b8c1ff05d1 0x1f4a4b9c85d01f6 0x934215879d0fe6))) (q (q (w 0x25de34c86b092eb 0x1ac24bcc21f0625 0xb34175497b8d36 0x3a4bfc0ef12fb) (w 0x11b44a5498181de 0x7dc178446788ce 0x260e1af86f088db 0x26160e883970795)) (q (w 0x261e29f83390de1 0x1e7e12687510f3d 0xc424c4c4af09b1 0x87c186498b8d42) (w 0x6ca4c7c38f131b 0x87c02c4991872e 0x265633c85e89327 0x9524cbc36b0de1)))) (q (q (q (w 0x16a448a49998d92 0x266e0e3815a922b 0x13623b5c8130ed5 0x15bc219499d8ae2) (w 0xb24175499f8aba 0x1dc63a887709343 0x99412a49a3822e 0x269e0b5800e934b)) (q (w 0xb444d4c16b0199 0x18924d6c0ed1357 0xbaa4d7c2210d4a 0x86418649b186d6) (w 0xe6e1cd82549367 0x21f24dac7210d5d 0xeca4dbc1df03ba 0x165c28149b986f2))) (q (q (w 0x26f635f87049377 0x26fe34186910625 0xc4a4e0c6c70a79 0x157c21949c38d42) (w 0x271e33d84ca938b 0x1d343cec79d0499 0x1a54358474d84ae 0x74c2ce85d09393)) (q (w 0x27362b589969397 0x14f24e7c16f0359 0x91a0b9c4b902e6 0x264225cc2b103ee) (w 0x1bc24c8c1d90b3a 0x238c27649d18cfe 0x2756090800e93a7 0xb244d849d78256)))))) (q (q (q (q (q (w 0x276608f800e9363 0xd941e649db8252 0x267c48349dd83ba 0x2606081898093bf) (w 0x1b724f0c07b0155 0xde417e49e38d72 0x279e2a4889293cb 0x3c44f4c0e5001d)) (q (w 0x27b61a189e293d7 0x2aa4f7c0f102c5 0x113c32a49f182f6 0x14ee29d85ac93e7) (w 0x27d60d981ab08f2 0x27de215892d100d 0x12bc4ef49f98cbe 0x27ee02b840b13bf))) (q (q (w 0x255a4fec3cf0835 0x15fc4f289ff8cea 0x184c34b86b29403 0x281636287149407) (w 0x1e64503c8130e89 0x9bc32a4a09800e 0x91a505c5f30bee 0x1954506c26904de)) (q (w 0x28463678692941f 0x1372509c36904a9 0xbb417886910dd2 0x284e1ab8a128dd3) (w 0x10ac0038a070f9d 0x28560e481b2940f 0xc0250bc3430db5 0xaec1704a198416)))) (q (q (q (w 0x287616482ec9437 0x131a50fc57f09d5 0x288e2a48a2187ae 0x28960b7855f0a79) (w 0x17d2513c16f0a79 0x1b243494a298c92 0xbf2516c2d31457 0xaec17e4a2f8cf2)) (q (w 0xd641b682549463 0x28d62b989c49467 0xe9a51bc02f04ed 0xe9e0d981ad065e) (w 0x27ca3a7c7510e9d 0x17d412385f704d2 0x133251cc1ff0ea3 0x18f436c4a3b819e))) (q (q (w 0x28fe33b85e4947b 0x9ac12a4a41898e 0x235c17682eb0732 0xb3c3494a438592) (w 0x131c1e785f2948b 0x25f6075897c948f 0x26c2524c8d9001e 0xb3c12a4a4b81d6)) (q (w 0x293e07e89b0949b 0x28c2528c6b90db1 0x1a5c3574a5386f2 0x1b7252bc61314ab) (w 0x16a438a4a598686 0x29761eb887e94b7 0x219a52fc4790815 0x1b3412a4a618442))))) (q (q (q (q (w 0x29961a183b494c7 0x15fc533c11109e1 0x29ae533886494d3 0x29b61108a5310cd) (w 0xf2c537c3611241 0x532538c1cb079a 0xf5c2664a73820e 0x29de51e85f494eb)) (q (w 0x296253cc34311d1 0x21b253dc6b90a92 0x72c1e34a7d94ea 0x1d1c3a2800694ff) (w 0xb9433d84c88e8b 0x2a060b681ae8e8f 0x2042541c3d710b1 0x41c0a44a858f3e))) (q (q (w 0x2a261eb886c950f 0xeca545c43f0db1 0x8844274a8d8546 0x2a465268310951f) (w 0xea439c4a93844e 0x2a5e16482e8952b 0xb3c54cc3310d25 0x2a6e11382551526)) (q (w 0x236454ec2cd001d 0x87412a4a9f85d6 0x2a8e0b6818e9543 0x17ca552c0db12d1) (w 0x2a9e2a486b9147a 0x152442e80db0999 0x1c12553caa7079e 0x10ac1bf8aa98b02)))) (q (q (q (w 0x2aae3ca87cb049a 0x1d043bf81f50e8d 0xf641eb83d11556 0xd1c26684c9094a) (w 0x36c35c86dd067e 0x28241264aab8a92 0x2ab652e84cc9413 0x152406d8aab14f9)) (q (w 0x184c1108aa710ba 0xfaa53ec8470c32 0x2aae0148aa7889e 0x7fc51c85f50bee) (w 0x1ae42a48a3c955f 0x2ac40ff85f49563 0x2ac630c861314fa 0x2aba559c4930b7d))) (q (q (w 0x19d41714aaf8da2 0x29641a180db156b 0x17dc1e784cc956f 0x1b3416986929573) (w 0x7ec0078255096e 0x16bc39c8ab90402 0x152436880db00ae 0x7ac3a34abb90ba)) (q (w 0x1ca443180db1572 0x2ac4557821d1576 0x211c30c86130d2e 0x2abe52b8549097a) (w 0x2ab2558ca751179 0x2adc53e8ab10e52 0x152442382d701b6 0x93253ecaaf14ae))))))) (q (q (q (q (q (q (w 0x29d445b47998f32 0x1792558c549155b 0x1f3c2154ab98ce2 0x2aee1a782548f9f) (w 0x952557caaf1561 0x2a7c1aac36706aa 0x1b72558c057043a 0x2afe2638abd8ce6)) (q (w 0x2abc42e80cf1561 0x1c844644a7d94fa 0x289a558c8cb155f 0x53a513c6cb0b46) (w 0x2ac452b4ac180b6 0x2b1632685f49587 0xbaa563c029141d 0x28ac12a4ac984d6))) (q (q (w 0x2172515c1f7059a 0x21c41bc8a2b1462 0x874110820b1106 0x186402b8697001e) (w 0x21c4552885c9597 0x13cc1108acb03fa 0x7ac52b872f0d66 0x29f456186130d2e)) (q (w 0x36c1724acb908e 0x220c5298870959b 0x29f456182210416 0x1cbc3574ac390ba) (w 0x33c1b58a9e959f 0x1b24165869295a3 0x91c41782b304aa 0x2b440a7805b00ce)))) (q (q (q (w 0x1acc44184f3037a 0x211c30c80571586 0x184c567821d1596 0x1b8c3494ac38d2e) (w 0x32416a46e385d2 0x2b2e03d81928193 0x17d2568c16d066d 0xf3c2654ad38c96)) (q (w 0x2b5e33a870495ab 0x1a56cc547098d 0x6ba39fc7410e7e 0xe3c1e1474182d6) (w 0x29f456188c895b7 0x2b0e08884ee94fb 0x244256ec0c70d25 0x2b862a48adf81b6))) (q (q (w 0x13c2571c57f1265 0x15242dd4ae5820e 0x1a5c29186b295cf 0x2ba625e86130b5e) (w 0x2bae43d89e5114d 0xf0a53eca7d15d1 0x5bc2194ae983aa 0x218c5008a8e95db)) (q (w 0x2bbe0678148951f 0x2a12578c6c50e2d 0x1c14144865f06ea 0xaec1804af38e02) (w 0x2bde0fe800e95eb 0x279415c86e31456 0x280444584f3043a 0x226430c80570416))))) (q (q (q (q (w 0x295c39788790e42 0x184c34b86b314fa 0x214a279ca7d14c2 0x21e444c84f314da) (w 0x1c843978a7d0416 0x294c43444f394ae 0x82c43d88550dc7 0x14fc26c4a2b8afe)) (q (w 0x156c2194a61819e 0x136c26c844d0ab7 0x156e2b6855a94db 0x304007803109ae) (w 0x143c257850514da 0x28ac02b86970802 0x15b611085770e5e 0x28ae26e83cf0839))) (q (q (w 0x15c448384af1141 0x28044384a6d80ae 0x82c1f78a6d14d6 0x1cbc11084f30ada) (w 0x22822b6c84714ae 0x21ea535c8711402 0x143c535886514d2 0x82c1f782210ada)) (q (w 0x13cc52b872f108e 0x15b652b86d11562 0x260410e8a13153d 0x13ce279856d00ae) (w 0x13bc2b6c67b0601 0x29b608883ef14d7 0x17da57cc57f09e1 0x19ec2774afb87d2)))) (q (q (q (w 0x29ae0888a6a95fb 0x15c10e83551491 0x2bfe1d1871e9493 0x224a580c0d7029d) (w 0x143c3594a7d94fa 0x29f430986971607 0x22945348874960b 0x2c2602b840a960f)) (q (w 0xc041b8810713e9 0x5ac0c64b0b85fa 0x2c2423e8b0a961b 0x29a4529887b0396) (w 0x2c1437b85af0576 0x2c3e1f7820b108e 0x5b436780c90d25 0x10c423e8479036a))) (q (q (w 0x128408383711612 0x15fc50f84f111b6 0x2c145838b0f10d2 0x186434b83ef0dee) (w 0x2c1e52484f3108e 0x2c2587c3710761 0x19d436e4b1180fe 0x143c4fd4b1385c6)) (q (w 0x2c0c20549fb9612 0x184c34b80571613 0x1f4c3a68a62962b 0x152c2a1842b043a) (w 0xdcc38f86b70dba 0x1a5c518837106ee 0x116c1a1861b0416 0x29ac453474d88f2)))))) (q (q (q (q (q (w 0x2c54200874d162f 0x2c1c53e820b07de 0x22923a6c84710e2 0xfbc3a68b0514d6) (w 0x21c427988470416 0x211c1058a6c89e7 0x100428789de8e9b 0x15c279874d10f6)) (q (w 0x2c5a279c87114fa 0x82c1f789fb0802 0x13cc3948a7d108e 0x16e2279cb0710e2) (w 0xfa426f474d8afe 0x94438586ce93bf 0x1a2c3448a9b0622 0x12cc168869284a3))) (q (q (w 0x2a6e2bf85ba94db 0x26b2582c0ed1351 0x29ac42749ad8966 0x82c11084f310aa) (w 0x1004524884707de 0x2c1e110886489e7 0x184c34b84f30d5d 0x15c3098a7d1612)) (q (w 0x20424c44f38d2e 0x29f60ed80ab0166 0x1cbc3908a8f10a1 0x145c105886110aa) (w 0x13cc30986970d66 0x184c34b86af1492 0x32e06584ba90ab 0x2b2547cae310cd)))) (q (q (q (w 0x12ec3494b0980e2 0x2c5e0838158962b 0x1aca58cc51d0d65 0x184c34b8b1b8a2e) (w 0x28045474b1d89e6 0x82c37183ef0416 0x13cc30986971632 0x1b8e58e822110aa)) (q (w 0x1cbc43d8ae310f1 0x1a5c3718b190d5e 0x2c74279861307de 0x21dc15d8b0a8dc7) (w 0x13cc2d7820b038e 0x11f4390822110aa 0x1b8c35780570816 0x1b8e3098697163a))) (q (q (w 0x225c28b8ae31149 0x28061f78b190d66 0x3240b5870b1629 0x41c4b581b302da) (w 0x10c423c847d09de 0x147444b840b0946 0xb5c02b83ef1406 0x18642798a0111a2)) (q (w 0x215411086970c26 0x71c3718b1d114a 0x184c34b86af09e6 0x1c2e0e3815c8dc7) (w 0x1d448d485593d6 0x2154501c1631403 0x2a3e02d842090ab 0x1b72585c0cf0991))))) (q (q (q (q (w 0xc1458a4b1d8a92 0x71c4b589f502d6 0x32e0658692860b 0x6b419780c90d9e) (w 0x74457546cf93ea 0xaec218847d0d9e 0x82c28b88690816 0xb5c36885af00ae)) (q (w 0x2c6c52f86b3097a 0x1a5c571822100ae 0x13cc30c861307de 0x9441824aeb8dc6) (w 0x102c218847908fa 0x1a5c58c86b30a2e 0x16bc30c861300ae 0x94637186d109e6))) (q (q (w 0x1b3c0e88a5310f1 0x145c205843108fa 0x82c58c86b310ce 0xc1616b85af00ae) (w 0x11e402b8b1b0815 0x184c34b8251060a 0x1b8c36884f30c32 0x12bc282425195d6)) (q (w 0x184c34b8b18860b 0xb545084aeb89e6 0xcd4199869285ab 0x6c41968a98866b) (w 0x47425d82d5066a 0x102c218847d024a 0x2bac359851702a2 0x186430980570d2e)))) (q (q (q (w 0xb5c37186d109e6 0x13fc52f415184a2 0x9440a8805705ab 0x41c0e386ce82a3) (w 0xb5c36883ef09de 0x16bc44c88a70946 0x10c423c847d0442 0x2c6435985170816)) (q (w 0x184c02b869702a2 0x54637184f30c32 0x946215892d0fd5 0x1ec584432d8b16) (w 0xdbe194836e8b17 0x2c40c9818b04ce 0x5641698adc8d9f 0xa34054825514c6))) (q (q (w 0x2a403b80b28153 0x162c00786cf00fe 0x1ca416b86d113d6 0x1b3e03a800e8153) (w 0x297e0ac892d82d6 0xfbc2778107035a 0x13ba54cc05713d6 0x11f454c4add820e)) (q (w 0x128c02b840b08f2 0x27a54cc1b71142 0x2a642794aeb852e 0x11c402b80a89533) (w 0x10c42ba81cf08fa 0x16bc02b840b085a 0x13cc0a884bd0da2 0x2a637186970c32)))))))) (q (q (q (q (q (q (q (w 0x15240a8cab3105d 0x2a654c80a90dc6 0x297a371c5490b7d 0x2c644494a5f93d6) (w 0x13cc30986971533 0x184c34b8b1b0152 0x71c52f40a989e6 0x2172584c96b14bf)) (q (w 0xd6c55d40a98152 0x2a410e83549577 0x2c7e31e86de962b 0x13cc48b8b15153d) (w 0x952054c0570152 0x295a279c35106c2 0x147c35a40a98152 0x2a7e2518ac2922f))) (q (q (w 0x144c28c88a71132 0x6bc23e8aec962b 0x1aca590c9010366 0x1a5c1108877162a) (w 0x2a4459861307de 0x2c8e28f86b2962b 0x2132592c4a309dd 0x184c34b8b151646)) (q (w 0x137a58ac0a91166 0x27ec4464b27879e 0x136a4fdc0a901b6 0x41c5844b29895e) (w 0x2c6444684a309de 0x11e430983ef0d2e 0x1c9c44d840b08fa 0x15c0548a57162a)))) (q (q (q (w 0x226c53588409613 0xfbc1058b0910d6 0x295c58a87270442 0x27ec1714b098152) (w 0x292442b83430576 0x1ca443e87211162 0x2c24200822110d6 0x2a452b8b150e4e)) (q (w 0x27ec58d884093f7 0x2a430986971612 0x184e52b8b150e4e 0x18224fdc4010a45) (w 0x2aea524c4ef0cee 0x295e1e583c7055e 0xba24bbc51312ed 0x9a4377868b04ca))) (q (q (w 0x2c5604e81b09613 0x1ac2595c0930165 0x17643114b2d8a32 0x64a597c6970c66) (w 0x199412a4b3180fe 0x25de39989769667 0x14022c9c5930a01 0x1c6259ac4b50b1a)) (q (w 0x2cde35383910b2a 0x132a59cc59d0e31 0x17543054b3b94ba 0x15402b8312967b) (w 0x2d0623d866e967f 0x2d0e32c865b12e9 0x187a5a2c6770c19 0xe342794b478bb2))))) (q (q (q (q (w 0x1bba5a4c3cb079a 0xfbc3134b4b8c7a 0x236a5a7c657169b 0x940ae4b5186e2) (w 0x14fc26f4b5382c2 0x1a5c31986b296ab 0x2d6607982f096af 0x24845adc28d0795)) (q (w 0x24825aec35b1576 0x2d7e1e383cd056a 0xabc5b0c0930541 0xd6c55d8b5d1242) (w 0x2d2c2f54b5d96be 0xbc417581eb0d16 0x2d8e113830e9697 0x13c25b2cb4509dd))) (q (q (w 0x15ac3784b6787ea 0x1a841c8830e96d3 0x2db6286830496d7 0x2dbe012802705e1) (w 0x63259bc72b166d 0xfd44504b7182da 0x2dd61fa84ee96e7 0x188a4d2c28f1349)) (q (w 0xb2c4d24b778096 0x2de61e682eb05e2 0x1c5a5bdc0fb09b5 0x2df634e86270d0e) (w 0x188a5bfc68f05d1 0x1a3c1764b818d3a 0x2dee2578b7a9707 0xe2c1e582930e2d)))) (q (q (q (w 0x1d3e3a78006970b 0x2e1e19c8371078d 0x2d6e1c68b5b061d 0x6ca5c4c22b0625) (w 0xe841cd4b8b8126 0x2e3610382ec8737 0xc4a5c7c299061d 0x2e4616488d7052a)) (q (w 0x2e4e33f86c904aa 0xbb25cac6a511ad 0x16544894ac99592 0xc3414b81b2972f) (w 0x17543064b99873e 0x290a5cec3f51737 0x13c0554a439722 0x24841e54b9f8092))) (q (q (w 0xfd45924ba183b2 0x2e96029830e9747 0x298a5d3c56309b1 0xd4c12a4ba98526) (w 0xa4c5784bab86c6 0xe3c1864bad9756 0xb240928940975f 0x9541ce87189763)) (q (w 0x2de41e34bb394c6 0x19fc38e4b7986be 0xf5c45d471b8e36 0x23ce24188f28e3b) (w 0x2baa472c02d11c9 0x1a6c46b404f809e 0x32619980c895d7 0x2dea199c6991605)))))) (q (q (q (q (q (w 0x4d44c74b038a22 0x162e0ed858a931f 0x2c225bdc62d1739 0x1a945494b0986d2) (w 0x2c860e68b209527 0x119a5afc1d516bd 0xef45d644678b0a 0x2d760ea8b5c973b)) (q (w 0x1a3a5c74b000d 0x1d2400347438e86 0x1d263ca824c800f 0x9323cac7970499) (w 0x1ea4163424d8f36 0x1e6e3d382c68f2f 0x10aa163c7ab058d 0x1f3421547a78f96))) (q (q (w 0x1eae3e8842a8f53 0x10aa3e5c7d30855 0x1f64256442b8faa 0x1f463ed84ac8f9b) (w 0x12b23e9c7dd0959 0x1fdc2eb44ad8fae 0x1f5e3fd85d68fab 0x1b0a2ebc7f90bad)) (q (w 0x206436147d99036 0x1d9e40a87668d87 0x1d223c4c8150f11 0x20543d34749902a) (w 0x12b640a84ac8f4f 0x1e023aec8170eb9 0x205c3f04781902e 0x1d0e40b87428fb7)))) (q (q (q (w 0x1e6a3cac8170f29 0x205c3d4479b902e 0x1d7e409875e8f53 0x1e323c1c8130f05) (w 0x204c3e1478d9026 0x1f1e40987c68f87 0x1f323cbc8130f2d 0x204c3ea47cd9026)) (q (w 0x1f76406880a8fab 0x932003c80d000d 0x20343d5424d901a 0x1d8e3f987628f57) (w 0x1dea3bac7f30ee9 0x1fcc3f3477b8fe6 0x1f9e3f987f08fc3 0x1f2a3a5c7f30e95))) (q (q (w 0x1efc3de47cb8fe6 0x1d663df87588f7b 0x1dda3c3c7bf0f0d 0x1efc3c947778f7e) (w 0x1d963df87648f27 0x1df23d9c7bf0f65 0x2a4c186477d8f7e 0xede1db8b9c8f7f)) (q (w 0xb923f8c6391471 0x18f42fc47f38cf2 0x14fc34687f78dbe 0x28223fcc4df09b6) (w 0x188a3fdc2bf057a 0x2036110880b8d4a 0x194c409c2730de1 0x137c2278689102b))))) (q (q (q (q (w 0x158c40bc90909b2 0x206e15d82e29033 0x25d2484c39b1315 0x179c2f4825d087e) (w 0x2a4e1fa885a9473 0x12ac5cec3f70e89 0xbb25d6c4ed09e2 0x2ede1648bb583fa)) (q (w 0x3a5dcc631111d 0x2ef64df8bbb843e 0x3a40ac8150dd9 0x113c40a4bbf8966) (w 0x99c5d44bc189ae 0xf2c1e387190e36 0x2ea634f85a9072e 0x2eac1db83950795))) (q (q (w 0x2f0e1c683ca876f 0xf1a5e2c3cf09b9 0xae417f43b7876e 0xa3c14d80aa978f) (w 0x2f2e01782e89793 0x2f3625384a5140d 0x19dc17881eb0bd1 0x2f3e26684c7019e)) (q (w 0xba4229826f0ca5 0x19fc34286ef0de2 0x2f4e2bb850a97a3 0x26625eac9c705c5) (w 0x266637a86f104d2 0x2f5e34c850f0d61 0x9525ecc6c50e31 0x1d1215ac2b5055e)))) (q (q (q (w 0x15ec4de4bdb8212 0x2f76075800e937b 0x141a05ec0bd02cd 0xb2c5684bdf8d12) (w 0x195c2bb871497c3 0x168425a8a2497c7 0x4c40664a258d8e 0x3ac0b582cd096e)) (q (w 0x2f9e003876c97cb 0xb0c17f411b8236 0x19f25f5c10917d3 0x33c2654bed8bba) (w 0x2fc62a084c697df 0x2fce2a0857b0b75 0x2fd634f85a917b1 0x13325fbc69f17b1))) (q (q (w 0x114c3294bf98042 0x2ff62cf843297f7 0x1eba5ffc67b05fd 0xd361a687af849a) (w 0x1c942d4839717ed 0x1d8600387609803 0x1362601c1c91045 0x1bc2602c5710202)) (q (w 0x40c26c4c0788a6 0x302e33a82fc9813 0x1322606c72517b1 0x1fc0554c0f8a7e) (w 0x4345ed4c11811a 0x305609d800e9827 0x1ee21a4c7ad0691 0xc6460bc383049a))))))) (q (q (q (q (q (q (w 0x114401683ec9833 0x4040c98c1b89ba 0x307e160867c983b 0x1c7a610c6bd0db9) (w 0xe5c38f4c238d3e 0x4c409b800e984b 0x9f413f8702984f 0x1e9c3fe86469853)) (q (w 0x30b612e843b1857 0x30aa617c3ef0841 0x302c6144c3184ba 0x191a605c27d04f6) (w 0xe7c5b04c3384ba 0x30d61d18bd896c3 0x30de13e827b0605 0x290261cc25b0dbd))) (q (q (w 0x308261dc63f07ba 0x2ae436c4c3d867a 0x38a61fc63f086e 0x16a444440e38ec2) (w 0x3106020860c8ec3 0x310e13f827b1679 0x2f32622c5d50bcd 0x311e26484cd07ba)) (q (w 0x312623184690c11 0x3102625c35f1341 0x16a438c4c41807e 0x313636283a30d3e) (w 0x1792627c5a911a1 0xd7c54b4c518baa 0x10f422085ea98a7 0x1f94069855298ab)))) (q (q (q (w 0x315e3e787ab0e8a 0x3166177868b0de1 0x2012618c4411861 0x30ce6198c5b8f3e) (w 0x31761ba86c10e09 0x317e46587251105 0x11042f24c619192 0x31962ea8c4098c7)) (q (w 0x1bb2633c4af09b9 0x11843804c698c7a 0xec2635c5810b7a 0x177c33e4c6d86ea) (w 0x2ae436d45df8da6 0x31be2d488769573 0x3a638c0b901c5 0x124c2114c738066))) (q (q (w 0x31de21f842a98eb 0x1c6261cc25d1871 0x15dc46d4c798e7a 0x12bc08084dc98f7) (w 0x31fe1b8870498fb 0x17aa640c139062d 0x1b043814c8383d6 0x10dc21d88e0990b)) (q (w 0x1f2c4018644990f 0x322e408865e9913 0x31b2646c3451411 0xdec1d94c6d867a) (w 0xe163dc8384991f 0x131a3dcc4af0a15 0x1b243794c91894a 0x27fe4ff82fe9927))))) (q (q (q (q (w 0x1c0264ac3db083d 0x11341f64c978cae 0x3bc64cc4d909b6 0x117c2dd400b8016) (w 0x32761e7841e9937 0x136426d844d0865 0x16042bd87ca993f 0x16042bd87ce9943)) (q (w 0x2fc62528bf09947 0x1362652c5a91131 0x2502653c4af0a1e 0x1c844a84ca98272) (w 0x18f429f8a409957 0x32b63628cab0de2 0x1262657c47b0e3d 0xa7455d4cb188e2))) (q (q (w 0x7545af8b5d14ae 0x2d7624885be94af 0xbb2659c4930b79 0xfbc2854cb58d16) (w 0x1a343114cb7820e 0xce455f4cb98a16 0xd741784cbb979e 0x295e52b882e997b)) (q (w 0xbaa4ffc37913fd 0xa743364bcb9796 0x2fde5fb8a05197f 0x3a660cc071955) (w 0xe7c5b14cc3896e 0x4041aa82ea96c7 0x331e04680aa998b 0xffa664c4750cdd)))) (q (q (q (w 0x19c63a47c98f92 0x106c23185bc98eb 0x17c0a64ccb8912 0x310e62183b2999b) (w 0x333e1e9863f0bc9 0x3122668c44f07d9 0x31242de4cd38baa 0x335e1f9841a99ab)) (q (w 0x336631f83dd11c1 0x90264dcc9b0b7d 0x83417e4cdb80b6 0x8441804cdd86ee) (w 0x1e643a58c1319bf 0x11743044ce18f3a 0x335666a8ce388c2 0x33960368073001d))) (q (q (w 0x1982673c2b90cf9 0xf5c65d4ce9900e 0xa9e15383b49977 0x1b72675c219061d) (w 0x167c2804ced8d76 0x33c613081f299df 0x33ce1ef80d90999 0x1bdc30e86130c3d)) (q (w 0x11ec20646138d2a 0x33de2aa843299eb 0x1ac216ac05505a9 0x45a67cc6990a2e) (w 0x32ca67dc0070eda 0x45410a4cfd8376 0x340607982ea99ff 0x6bc0d6829b013d)))))) (q (q (q (q (q (w 0x341633687169a07 0x2722683c72d0d61 0x1cc45bc4d098e4e 0x342e2bb84ea96f3) (w 0x343628f869b1a0d 0xeda687c56309bd 0x2e221dbc3910d42 0xf5c20f4b898d4a)) (q (w 0x344e025840c9a23 0x2dda68ac63d0bf5 0x1ca44e44b778092 0x345e31e85e49393) (w 0xc3268cc12d0a09 0x1c941db4225844a 0x346e39786b0876f 0x2e161b08b8509e5))) (q (q (w 0x347628284790819 0x347e34c84b70a0e 0x58a690c12302c1 0x2df2691c15d008e) (w 0x23cc38f42d585aa 0x2df632586f291e7 0x23ca692c09f0365 0xd841e148f38d16)) (q (w 0x2d165a288d29a4f 0xdc4083830d0416 0x18bc46d8d2996ce 0x2a430f4d2b87ea) (w 0x18c465d40a98c3a 0x34b61fa8ae29977 0x562697c4a311a5 0x17ca698c0f100e2)))) (q (q (q (w 0x2aa699c6330bb2 0x2e3a69ac093051a 0x12bc2834b8f853a 0x34e61058b7a9a6f) (w 0x2baa69dc22b165d 0x34f6164869b174a 0x34fe1a882b514e1 0x35061b28571124d)) (q (w 0x1a5c31985d90151 0x35161308c2a9a87 0x351e085810f0e9d 0x2eb63e7842b175a) (w 0x1f3a233c46708dd 0x34fc5af446f8f06 0x1c6c14984f296bf 0x29c40e58397078e))) (q (q (w 0x352634a8bd89a7f 0x1c6c38c8b8f14c5 0xf5c2f44b8f8736 0x75415a83c29a97) (w 0x353e28689889a9b 0x2e326a8c3d70995 0x4ec69b4d5381fa 0x6640cf818a9aab)) (q (w 0x150c2bc85ba8333 0xd1461c83b4833f 0x14b429984c89873 0x35662ec86929aaf) (w 0x13626adc6b90cf9 0x27ba6aec4d70062 0xb346394d5f80ea 0x5226b0c2f105d6))))) (q (q (q (q (w 0x358426e4d63837a 0x3596080835d1ac3 0x6ca6b3c2bb0cf9 0x35ae38d8d69853e) (w 0xbc26b6c3650de1 0xc7460f4d6f83fe 0x12bc28889149ae3 0x35ce02d841e922b)) (q (w 0x11dc0d94d7582b6 0x35e635185069aef 0x13726bdc3650de9 0x167438d4d7d8be2) (w 0x1b141b186ee9aff 0x1e0c0fa4d818c96 0x361636289cc9b07 0x56a6c3c1c702c5))) (q (q (w 0x362607881930046 0x2ce26c5c379075d 0x1cb434a86c5074a 0x363e033814e9b1b) (w 0xf1a6c8c72d1399 0x11e42834d9383a2 0x143c2824d958a0a 0x1cb45b44d978d32)) (q (w 0x73c03b815896d3 0x35263908d489b33 0xec26cdc6970d59 0x113426d4d9d86f2) (w 0xa40b14d9f89b2 0x368e20088ea9b43 0x18226d2c3430761 0x1ccc35a4da78cae)))) (q (q (q (w 0x18cc6cd4da98a3e 0x140402a85049b37 0x36b622786529b57 0x36be09b84030a05) (w 0x1a64257850f1b55 0x8a423f866e9b63 0x142a6d9c6230c3a 0x14c2834db5826e)) (q (w 0x36de0e685cc80a7 0x36e638a8cbf0e31 0x1fe26ddc57f12b1 0xb8417181eb019e) (w 0x36fe03782449b7b 0x26726e0c4030a15 0x12bc2888dc381ea 0x371e49083c29b8b))) (q (q (w 0x36aa6e4c6890de1 0x5626e5c67f0d12 0x48c0ac4dcd83a6 0x37461ae8d6e9b9f) (w 0x19526e9c4b309b1 0x17642fb4dd584ea 0x376639889829baf 0x376e23984750e35)) (q (w 0x1bb26eec4450ba5 0x112426b8ddf8d12 0x74c2e94de1888a 0x15a40e685ca9bc7) (w 0x379e1bc82fe9bcb 0x37ae0888de98576 0x36aa6f6c2730ca9 0x156429e4def896a))))))))) (q (q (q (q (q (q (q (q (w 0x37c631b86b28a7b 0xbc26f9c34305c1 0x28a41f586e70062 0x7fc19985f70bea) (w 0x37de0f585fa9beb 0x14026fcc12702b5 0x88c1214dfb881a 0x37fe2a484c69bfb)) (q (w 0x2622700c1070601 0x14124c4c0fb0a22 0xb441894e03896a 0x381e11082429c0b) (w 0x572704c69b0d65 0xa143304e0b83be 0x383e63f830c9c1b 0x1ac257fc6a115fd))) (q (q (w 0x14743584e118e42 0x179429f8c689c27 0x38561c8830c98d3 0x243270bc56309ad) (w 0xc4a70cc5630e46 0x3ec1764e1b8442 0x247e096891e9c3b 0xb8a182c6a70609)) (q (w 0x39c1764e1f8572 0x4940ac4e2183fe 0x187c5a086229c47 0x5d60ba83369c4b) (w 0x2eba50ec1ff1439 0x13542fb4e27820e 0x38a634889c289ab 0xc02715c0db11ed)))) (q (q (q (w 0xe745f04e2d9206 0x14142038cc297c3 0x256a661c6a30a06 0x3a4adc407011a) (w 0x2e45044e2f81e2 0xbf466e830106e6 0x38ce149866e9c63 0x38d60ff82cb05d1)) (q (w 0xc3a71bc2ab12cd 0x1a7430e4e398d4a 0x1104296842a9c77 0x29163528a449c7b) (w 0x38fe1be837f12e9 0x84a720c5190d59 0x390e304860d050a 0x2ea2722c5d91019))) (q (q (w 0x28cc6494ba983b2 0x3743a74c9384aa 0x152455f4e4781aa 0x1a0c3918b389c93) (w 0x18bc45f4e4b8d12 0x44448182fe9c9b 0x394619382549c9f 0x394e37886ed04e6)) (q (w 0x395606d85711125 0x8f272bc1250619 0x8f2011c02b0046 0xb8a72cc02f004a) (w 0x12d467747fb8ff6 0x48c4cd4cef8d3e 0x396e1a386dc9337 0x16e272ec52102b9))))) (q (q (q (q (w 0x33ea72fc4eb081e 0xb9c15d82bf0042 0x902730c4c505c6 0x398e03981f90566) (w 0x1e62722c6351c89 0x98436f4d839b06 0xa7c241866c9ccb 0xd1c73282e09ccf)) (q (w 0x2e143458b5a9ccb 0xe4439583c709e6 0x10c2774b5b8d42 0x23725c2c1150602) (w 0x147c7054e698afe 0x39b607b8b8c9cd7 0x3422737c38d19d5 0x14fc4f14e718a3e))) (q (q (w 0x39d60818bb49ce7 0x2d8a73bc13b12f1 0xe7c1864b638d4a 0x89c5a34e798432) (w 0x25264a484ec968f 0x1bba73dc69105d9 0x2b4a73ec5670ca6 0x1b44ad4e7f840a)) (q (w 0x1a4c30a850a92b7 0x3a0e21f841a9d03 0x3a1638f86890a15 0x1aba743c5131a11) (w 0x1c02744c6950e4e 0x2442745c6b90afe 0x191436d4e8d8a92 0x3a4634e87189d1f)))) (q (q (q (w 0x74c0938b531985 0x3a560e88dc69d27 0x198274bc34f1c69 0x11ec2054e9993ee) (w 0x1bc0ac4e9b8c3e 0x3a6c4064e9d8252 0x3a86167830e9d3f 0x3a8e22b82750ca5)) (q (w 0x3822752c0db0991 0x15c43784ea78a46 0x15fc1fa8a669d53 0x3ab634484dc9d57) (w 0x174a595c2ad1655 0x1afc33e4eaf88e6 0x3ace21c85529d63 0x31ac22e8673143d))) (q (q (w 0x2d1e3528b469d6b 0x252275bc2cf15a1 0x41c34784f1169e 0x15fc352830d061e) (w 0x3ae60de83b4969f 0x58a385c1270e15 0x14345d34ebb80ea 0x11441f64ebd895e)) (q (w 0x29fe1b88a7e9d7f 0x3572508c16f1421 0x115c6ea4ec18a7e 0x365e2578d969bab) (w 0x38426c0c7251b01 0x18ac5cd4e118d2a 0x31963158c649737 0x3782054c6970151)))))) (q (q (q (q (q (w 0x1a5c6ac4de1888e 0x35563538d549d87 0x256a73bc6a71ced 0x18ac622495b826e) (w 0x33662a68cd8988b 0x330268fc00d1a3d 0x1a7c5fb4cc18d8a 0x2d6e0ee8b5a97ef)) (q (w 0x3a025c7c6a1171d 0x18e46fa4e818d46 0x31e634e8c789beb 0x1272656c7211959) (w 0x189224ec49f085a 0x388224fc6210d02 0x12cc0054621859a 0x18963908cc08017))) (q (q (w 0x30fa61dc54d1875 0x15346434c3f8872 0x33062bf88d2990f 0x38862268451031d) (w 0x10aa762c1f718a5 0x35f2763c5410a8e 0x1bc437a8c590d12 0x35f6080836b0ae2)) (q (w 0x1a2426e803319a1 0xdac4cb8c590dea 0x2192764c5710202 0x3a8c0c94ecb8272) (w 0x19f2766c6f51d47 0xbdc3a78ecf8fae 0x236c1fb83f50226 0xf5c1ec84eb09da)))) (q (q (q (w 0xbde25184c70946 0x2882768c1f105c9 0x1c8c5024ed38946 0x3b5e34d86ae9dab) (w 0x108276cc11111b9 0xfd454f4edb890e 0x132c7238ec69dbb 0x42c2774edf9442)) (q (w 0x1732770c3f50956 0x1a8461a4ee38a4a 0xc6418d82fc986b 0x9f4517860a9dcb) (w 0x17bc1f64a2f84fe 0xfd430445ef8066 0x2f12774c5d51dcf 0x3bae275841b0942))) (q (q (w 0x3a42776c1110295 0x1322748c6c50e4a 0x2ec44684eef8cee 0x3bc6430884b10ea) (w 0x90a779c10b09d9 0x281a77ac06f043e 0x1fac2c44ef787f6 0x14fc2df4ef98f52)) (q (w 0x1a7c25a850a9df7 0x44c16183009dfb 0x153454584c69dff 0x1b7400f8c8c9e03) (w 0x37a646c4c9098e 0x1082781c73f0eb6 0x3c161f8893308be 0x3c1e28d81e902c5))))) (q (q (q (q (w 0x3c2645a857f16cd 0x127a785c631116d 0x124c4174f0d8cca 0x3c46332871e9e1f) (w 0xbc40fb82ab1d29 0xb2c12a80fb06ba 0xd7417881f705d6 0x4740074f1381f6)) (q (w 0x1a7459986269e2b 0x179413086469667 0x173278bc6770bd2 0x1c845024eaf9d5e) (w 0x44c08a8f029e33 0x15ac3794f1b8222 0x1a7c2ca850a9e3b 0x3c861cb8b389e3f))) (q (q (w 0x1f425b5c22116d5 0xd1436e47d18a66 0x3c960dc82a69e47 0x394258ac3a51629) (w 0x62c0c6829b04e2 0x462138c1af12d6 0xa6e17f82fd007e 0x3946023804b0a05)) (q (w 0x3c9e35f85830e01 0x1c0a794c1d70359 0x16144ba4f2b91fe 0x18c420d4f2d8b06) (w 0x239e15e88e69e5f 0x125c798c4950865 0x3cd63918c349e67 0x137279bc64b0dd9)))) (q (q (q (w 0x10e42dd4f398d1a 0x12244ba4f3b8b7a 0x18dc31c88b49e7b 0x1acc34b886e9e7f) (w 0x196445f4f419c12 0x211c28e88929e87 0x1d2c3c882149e8b 0x3d263d587e49e8f)) (q (w 0x3d2e3a587910425 0x187a7a6c8f50625 0x3d3e2ec82210c6a 0xc4a7a8ce470855) (w 0x324c33f868b0432 0x86412a4f538de6 0x19fc34586c90626 0x1abc34a88769eab))) (q (q (w 0x1e341094f579dae 0x1a5478c4f598f32 0x3d6e43b88751e33 0x38227aec5131a0d) (w 0x1bc0b04f5f8c72 0x357c4ed8f61801e 0x3d962ea8d4a9ec7 0x3d9e34a86971189)) (q (w 0x3da624483f10835 0x3dae106837f1461 0x3db61228027047d 0x64a7b7c68b0dd9) (w 0x127a7b8c27504e6 0x39440ad4f739542 0x4b41824e518256 0x1e9c3ef854e860b))))))) (q (q (q (q (q (q (w 0xb8c00e88ee9eeb 0x9a41e44f7785c2 0xb7c2f54f7984e6 0x3dee1eb86310996) (w 0xfdc107865b0c1d 0x10ac3e78e470faa 0xfc4275420f92ea 0x391c3eb4f7d8b0a)) (q (w 0xb827bfc3f507ee 0x101c3114f8183de 0x3c0a7c1c6a30446 0x15e43e74f858172) (w 0x9fc32f4f878afa 0x3e2e10c8a4c9f13 0x3e3634d830d0622 0x24261868f8b1211))) (q (q (w 0x172a7c7c39b0e3d 0x281a7c8c4530892 0x1a9470d4f9387a2 0x1a1c34783369c37) (w 0x3e5e08882fe9f2b 0x1a947a74f998576 0x3e762bf88da9f37 0x18727cfc04b0815)) (q (w 0x36d27d0c61f00ae 0xa1410a4db5880e 0x3e9620586269f47 0xbda7d3c12d0625) (w 0x52a17bc6b90afe 0x12bc6fd4fa981b6 0x1c5a7d5c6991b62 0x3c1a7d6c7290d2a)))) (q (q (q (w 0xcfc40d4faf81f2 0x3ece0888e2c9f63 0x2b9618b83ef15c9 0x2b0a7dac6a50c4e) (w 0x5627dbc3010cf6 0x44c2764fb981e2 0x3ef609681609f77 0x27fe2bf811113fd)) (q (w 0x2b0a7dfcad705f9 0x14127e0c11117fe 0x97c3ca4fc3937e 0x3747684fc58f16) (w 0x3f26164830e9f8f 0x7ca7e5c10716e9 0x98c2f34fcd803a 0x49c0ac4fcf84be))) (q (q (w 0x3f4e096830c9fa3 0x6324dac6951369 0xd0c1d74fd5834a 0xe8c72b4fd786e2) (w 0x3f6e0de83b29fb3 0x1e7a7eec1390619 0x234a7efc33b0682 0x152455b4fe191c6)) (q (w 0x2d161fa8b449fc7 0x3f961fe811516c9 0x3f9e35d85450db1 0x3fa609c89bf0a15) (w 0x14a7f5c68505d1 0x15c206405380ae 0x3fbe35c86da9fdb 0x25327f8c0db1aa1))))) (q (q (q (q (w 0x3fd606d8ff387ae 0x8fa58dc6991635 0x1d2c3c84ff783d6 0x150c5a14ff99c86) (w 0x3ff60f582e69ff7 0x3b9a7ffc3d70bc9 0x3f72800c8d30cee 0x36c5ea5003871e)) (q (w 0x401e07a815ca00b 0x38a804c0510819 0xdc47cc500b803e 0x403e0848148a01b) (w 0x34aa808c5491975 0x35c7684d2b8afe 0x17a467885e4a027 0x405e15e82e0a02b))) (q (q (w 0x40662c086590e01 0x2f52638c01f18e1 0x172a80dc0db07ae 0x40762b285970a1a) (w 0x32461eb85451921 0xfd4254858309d5 0x408615f811aa03f 0x319427481111c85)) (q (w 0x4bc58250238baa 0x16fa582c4b305a2 0x40962468423087a 0x12341e98c630b7d) (w 0x17c3a187a2a04f 0x3212814c2a900ca 0x14b436c502b86ea 0x504488502d8d76)))) (q (q (q (w 0xcfc36d502f91ba 0x178c17050318d7a 0x40d60098744a067 0x369281bc3cf1299) (w 0x1f942a85039837a 0x43c666503b8f56 0x40f61e9841a999b 0x6b281fc5470b7d)) (q (w 0x3eda0bfc0ab02fe 0x3ede088803d0076 0x5a2820c5271339 0x1e543c543218642) (w 0x117c231841aa087 0x2db2823c3cf208b 0x410c10a50498272 0x387e19c8e1ea087))) (q (q (w 0x1e72824c6a72091 0x3092825c37b06ea 0x128c7804c258d3e 0x277e07f89dea09b) (w 0x3f82827c25905c1 0x3cc72e505186e2 0x4156338860aa0a7 0x25d27dcc0751f71)) (q (w 0x152c5ae50578af2 0x416608a874496bb 0x58282dc3730f31 0x7741e1505d8a42) (w 0x3f961088fe4a0bf 0x182e14082890c15 0x32725f3cbe70535 0xf642664c9d80b6)))))) (q (q (q (q (q (w 0x418e0ee9006a0c3 0x17a249fc3d7127d 0x288453a867705be 0x2f7607e8bdca0cb) (w 0x3cd27c2c0411f09 0x1c8c5ec4f358b3a 0x1d3c1fe84eea0cf 0x14c433e50699a8e)) (q (w 0x41b62328946a0d7 0x1542837c58509d6 0x13ac6a38d570fd2 0x1324265843d09de) (w 0x10a42a850718946 0x33b62a28ceca0e7 0x41d63a78c910855 0x222283bc6410db5))) (q (q (w 0x41e643e88651e6a 0x41c43ef84630f4d 0x132c21e8d570aa2 0x3b1a838c4a30992) (w 0x16cc2be81491a8e 0x3b8a83dc4a30992 0x41f60f287310ad6 0x1542748c3971d21)) (q (w 0x1af4747507f8fbe 0x15143d389750ffa 0x3a3e35e86da8ffb 0x21d2840c35f15b5) (w 0x1ff483f5083975e 0xde438147fd8f4e 0x4216361867ca0ff 0x421e27784130295)))) (q (q (q (w 0x16cc844c017029d 0x128c26584c920f6 0x422e0b681aaa0f7 0x128c843d0870995) (w 0x423e3038302a11b 0x424621583f70e9d 0x2312849c6d705cd 0x425618986a50d42)) (q (w 0x10aa3d7c7af0695 0xe0284bc54507e2 0x251c46d83190512 0x1d2c163509993c6) (w 0x1ae4826842a858f 0x16fa84dc5830b0a 0x7bc173509d837a 0x1ef41c0509f8682))) (q (q (w 0x41da850c2890856 0x1c8c6c25077868a 0x20dc420884d1096 0x428e79a88389b0b) (w 0x10ca852c6010cf9 0x2ec4435458f8b1e 0x25d419e87fca14f 0xcf474747fd8a8a)) (q (w 0xf641f88a06a153 0xd7c39883cc940f 0x42b65d88870a157 0x188a857c31d0cf9) (w 0x31fc18850b18456 0x952859c67f0d6e 0xc441c6c387071a 0x316431e8c82a16b))))) (q (q (q (q (w 0x1c8c4e64c838dea 0x42e6362886b216f 0x10aa85dc3a51715 0xd0417350bd87a2) (w 0x430635f842aa17f 0x430e383870508ca 0x1c1c35f84652075 0x3dfc75850c58e0a)) (q (w 0x128c1eb83d1140e 0x192c2fc50c781aa 0x1b0418c8704a193 0x22a479a88bca197) (w 0xfc43d350cd90da 0x433e21e85510fbe 0xfd4868c7cb0bad 0x435633e90d387e2))) (q (q (w 0x435e21e90cf0daa 0xfc486987cb2109 0x436e3508316a1b3 0x1f3a86ec36510c9) (w 0x22a286fc54d0a8a 0x15ac43e50e18ad6 0x210c5ad887ea1c7 0x405a872c86d1152)) (q (w 0x10948395017867e 0x14c418e87d8a0e7 0x1bae37585f8a1cf 0xb8a143c2870115) (w 0x281c15f90d9215e 0x391c26584a321a6 0x128c2a085471d8e 0x7c7c250af87e2)))) (q (q (q (w 0x128c46e84c709d6 0x1a841cd8bd89f0b 0x1b1437688710c96 0x43ae39188aca1d3) (w 0xe421050eda1d2 0xf441fb8a06a1df 0x43ce61a886aa1e3 0x22ca87ac1cd1dc5)) (q (w 0xe4460650f3a1e6 0x21b443f90f78d42 0x43ee39888b2a1f3 0x21f2872d0e51179) (w 0x222287ec7250e46 0x2fa87dd0fd21f6 0x44c27750ff8226 0x19f419187d8a203))) (q (q (w 0xaec518860f0fae 0x1a841c887188647 0x118c08b84ee8fb3 0x391c003842b0eda) (w 0x440e06a80dd0946 0x21ac43e8c5310ad 0x429c42051059162 0x1a743328ed4a14f)) (q (w 0x2fa60898be8a20f 0x216a884c0130845 0x3a4642888631d22 0x442e4268e2310ed) (w 0x572886c0b919f5 0x1af460f510f9e2a 0x2dd405c80de983f 0x444600f842b0eca)))))))) (q (q (q (q (q (q (q (w 0x444e0e881d91081 0xc3288aca8f02b1 0xddc3ce5117826a 0x1b4e3698beca233) (w 0xf1a1a4c7490691 0x38fc77c4bed86ba 0x3a467488860a237 0x1bcc22b8f710ca5)) (q (w 0x428c426511d8326 0xdac362911ca147 0x220a88ec0f3038e 0x72c601511f8396) (w 0x1cac1cb8bec9807 0xe8c71c4bed839a 0x2fb65f688b0a243 0x221a891c72b1159))) (q (q (w 0x2e147a84bed97da 0x37fc74682bb07ba 0x3d46251884b106e 0x44964288ea51075) (w 0x449e4318ea51099 0x2442894c2ab09e5 0xaec5c2512b819e 0x2b72897ce47225b)) (q (w 0x374445b4add87de 0x3b4c25184c9019e 0x44c606d885c9ba3 0x37466e89133908e) (w 0xf1c1e682b10715 0x37466e88910a26b 0x397411e81230d9d 0x1c7c39583bf0532)))) (q (q (q (w 0x1a14345838b0e32 0x38dc176835b1576 0x188474b81ff1ade 0x12f42bb84e1116e) (w 0x5721dfc0cf0d52 0x14842779137820e 0x16bc2bc8dff21e2 0x1aa425184e1097a)) (q (w 0x34fa6ffc1dd1192 0x217406a8dff2246 0x3dda6ffc0cf0aee 0xefc6ff51399cca) (w 0x44521dfced31ba2 0x118c22f84ef020e 0xce43fb4dd19df2 0x1fde0ff8d6f1706))) (q (q (w 0x37fe22f90ef09dd 0xefe48883bf1195 0x494877c3a31211 0x44b472390bca22b) (w 0x25043458718a277 0x44f635081250746 0x6ca1dfc3bf1105 0xe8c4a08d9911e6)) (q (w 0x23ce3508e9d024a 0x44fe21284270b11 0x34fa8a0d0f109dd 0x41f442b51438e4a) (w 0x15dc8a15145897a 0x38dc1e15143877e 0xb2c0e58921228f 0x452617882eb03ee))))) (q (q (q (q (w 0x449c1af8911019e 0x452e1df84a32286 0x44d48a6c3531c6d 0x261639281d1130a) (w 0xe2c8a7ce370795 0x44d41b1835322a3 0x48c57b51538e4a 0xbac72e82f1059a)) (q (w 0x138425e835f2256 0x2bde0e885af0d52 0x24ec88588f11cad 0x23c60e8813f10ee) (w 0x442e74a81fb048d 0xd94263913b11e1 0x15e42be84a3019e 0x23c64888af710c6))) (q (q (w 0xf1c0c6832f1c6d 0x33c1b2856b13ba 0xcbe45981e921f6 0x266474b86c91cf9) (w 0x42ac1558b091c6e 0xe1c71b4af786be 0x2f0a1c3c3cd078e 0xe1c1a98bab1c6e)) (q (w 0x23c419784c89787 0xefc251914b2286 0xefe3018d70865f 0x220a478c3a504a9) (w 0x7dc5fd432f865e 0x35bc17889510de2 0x36c41c4bfb8d8a 0x65419b4e7d909e)))) (q (q (q (w 0x6564848255059e 0x20dc42d80d320d1 0x128c89750ab8946 0x5347db8744a25f) (w 0x44bc41b80d31826 0x45461b513b9cfa 0xddc5f483b30e8a 0x452e61c879ca287)) (q (w 0x10aa8aaca211085 0x10dc2da8f872276 0x44ee00f85790afa 0x44b406a82bb2271) (w 0x212c7a888370686 0x15f473e913b213a 0x128c26389110af2 0x44ee1d4873c9ea3))) (q (q (w 0x452a8abc5af0d52 0x45668a1914b987a 0x8528adcc411c85 0x2fa477f83772222) (w 0x1d7c3c680df000a 0x7c2bc857d1f0e 0x457603d8034a223 0x7d28abd157065d)) (q (w 0x9f41d8515f8bc6 0x21d41a1914b076a 0x452c4305161909e 0x7c8b0912f2286) (w 0x450e48884a3098e 0x450c8a5c1c711e5 0x16d47c3842b0f96 0x15e42be8577086e)))))) (q (q (q (q (q (w 0x128c2638911019e 0x1dc2908162a287 0x458606784bd1042 0x10ac8b0912f2221) (w 0x15f42d786a909c2 0x4fc25184c70af2 0x1b7a8b0c1bf036e 0x213c43a91638686)) (q (w 0x1b7c1d588fea2cb 0x218478d88ffa09a 0x128c263843f003e 0x1d3c01e84eea2cf) (w 0x6f40698d47029a 0x444441c51698946 0x15e42be842b22d2 0x45ae25184c7003e))) (q (q (w 0x427442587f71085 0x45b61e783dd086e 0x45ac1648ac9171d 0x131c067857722da) (w 0x455c19789110946 0x44444384b8f85ae 0xcbc48884a3098e 0x45ae5c7813f05ae)) (q (w 0x45b643a87f710d9 0x128c263843f11fd 0x131c1e8916a91ff 0x2e3e5c78bb10946) (w 0x45028b5c67505c1 0x458c4198d99020e 0x10fc8b2916701aa 0x450c2df81bf22c2)))) (q (q (q (w 0x2e3c06785791ea2 0xcbc25184c71222 0x42ac52c884a9067 0x42744254f51a2d2) (w 0x3d442158437209a 0x1a2c35b830f0442 0x131c00f83a30e32 0x44f435089110946)) (q (w 0x15f42bb8b8f1066 0x20ce8ab832f0af2 0x29664258a59106d 0x42748b484370855) (w 0x244425184c7003e 0xf743fb88bc971f 0xf3c06782d72222 0x1fde46884a3098e))) (q (q (w 0x218c8978c7722c5 0x20cc46888770fee 0x2e3c25184c71222 0x1fde197857d0af2) (w 0x49463bc1c71cb9 0x12f4419884d1ea3 0x33c2d786a909c2 0x15f42bc8b8f1222)) (q (w 0x45b23fbc7f7065e 0xf3c48880cf07ae 0x3c6c419c4a3098e 0x7c77c846309de) (w 0x128c3fb82d7098e 0x128c8aa51119222 0x13bc20984c6a283 0xae417544138946))))) (q (q (q (q (w 0x104c0a683ab05fe 0x7fc4388f1b2282 0xcbc36e833905e2 0x131c00f80cf05ae) (w 0x444429a89110946 0x131c2ed871ca223 0x14947c851418946 0x2e0c2fc83670caa)) (q (w 0x450445d81ff05e2 0x12f488888b1039a 0x1fdc2bb86a909c2 0x131c1e78911019e) (w 0x16c7824f918946 0x3c6c2774f0582b2 0x7c16b911188c6 0x450e48884a3098e))) (q (q (w 0x10c3a483770605 0x3c0e06f8f030eb6 0x1774302879f0fad 0x2fa477f867d06ee) (w 0x3c6c2778f030176 0x3be429a902d1e46 0x30f441991431e07 0x7c16b87f7065e)) (q (w 0x4fc48884a3098e 0x230c78d8b749067 0x7fc5c185f70c6a 0x3e4441988750e3a) (w 0x7c1e780cf05ae 0x20ce48884a3098e 0x23fc3f687e722b1 0x109400f8f1b0b12)))) (q (q (q (w 0x109625184c7084e 0x20cc25183d1098d 0x13bc0a184209067 0x444247fc46308be) (w 0x244425184c7003e 0x1ffc83a86449f23 0xeac18180430e8a 0x33b47918413029a)) (q (w 0x104e77c8535205a 0x21ba3ffc6351bad 0x11a42fd86090c6a 0x178c77c886d08c6) (w 0x19d433882e103d6 0xd0c31e86dd19da 0xf3c3fb884f22ca 0x128c1978833098e))) (q (q (w 0xb842f18f76a0eb 0xaec8b183431cca 0x131c26480d5225a 0x44420951438946) (w 0x20dc7c880d31586 0x128c26484c7003e 0x128c8884413865e 0x450c209813f1e06)) (q (w 0x131c00f87f720ea 0x20cc61e84a30992 0x458c2124413865e 0x1fdc209843f22ca) (w 0xcbc41984c70992 0x9641d744138946 0x175a212c2e11eee 0x1b0c3cc867d041a))))))) (q (q (q (q (q (q (w 0xbec212833b0682 0x13bc38e85db0646 0x128c77c846308d2 0xaec89f874b0e8a) (w 0x181410a43238fea 0xbfc18083770d87 0x19843074f0389d2 0x3e4615d842505f6)) (q (w 0x41d619d83410f39 0x176c2eb8cdd1f22 0x19f478184ef0e3a 0x1e4419184290a6a) (w 0x44b415d88110e96 0x21d443080d5225e 0x131c00f87f70826 0x128c19788330992))) (q (q (w 0x104e50e91548647 0x1fdc419c8ff1df1 0x22da47fc9110946 0x287420988ff07ba) (w 0x128c2638911019e 0x2ec445e43dd8646 0x24440678a1d1da6 0x3a1eec3dd0646)) (q (w 0x23fe09a8413825e 0x14d436e833905d5 0x33c19182c907ba 0x36c42b43dd9222) (w 0xd0c8194bb19082 0x296441b867522c6 0xcbc48884c72262 0x21127c8c4a307ba)))) (q (q (q (w 0x7ac30485fb0c6a 0x18f4170846308d2 0x19c48b183431df2 0x296441b88430cea) (w 0xcbc26383cf0fee 0x20cc7c883dd0946 0x20ce48884a30fee 0x42ac819c7f5227d)) (q (w 0x40ca855c3ef1c8a 0x216485584ef1a8e 0x20cc21f9163106e 0x7c19187f71f22) (w 0xcbc48884a3098e 0x2dd442d483387ba 0x128c1f784e91c8a 0x2014322503390b2))) (q (q (w 0x40cc2778d472157 0x296479180db1f22 0x20cc2138535205a 0x128c263801f0646) (w 0x20ce1ee832f1222 0x37fa52cd16b0db9 0x33b48818ef908c6 0x37fe8b18343087e)) (q (w 0xf742bb914b10c5 0xc8c4198911019e 0x131c419813f1bfe 0x1fdc19784a31222) (w 0x23621eec32305e6 0x20ce10c800f06aa 0x25041878135025e 0x37fe16486a10746))))) (q (q (q (q (w 0x28727c8c3dd2281 0xc8c7c888bb2256 0x77c4794f9187ba 0x132406780db1096) (w 0x23444588f9110c2 0x128c3fb832307ba 0x159c21943238aee 0x19943318e5307bb)) (q (w 0x1b1434e8ed517b2 0x15e45c747f78e46 0x43c426348f38afa 0x2dd44224b8f8946) (w 0x1d2c2eb8ce69f23 0xdac1fb83f505de 0x14d485b88a903fe 0x2e3c2518ac30d8a))) (q (q (w 0x23cc19190b91586 0x1324069801f019e 0x14d6251832f098e 0xddc3c88b750429) (w 0x2e1417f83010e96 0x7fc1b582ef0572 0x14d443b88bd0222 0x131c067801f01a6)) (q (w 0x128c76988470992 0x26c229ac323065e 0x128c29a84c9019e 0xdcc84245358646) (w 0x2ec5f484ef1e06 0x1e4606f8f1b000a 0x2e1608a83f709dd 0x21b45c7c36b1add)))) (q (q (q (w 0x2e3e5c788b699cf 0x2fa41b983d121b1 0x3c6c27786d10176 0x2444263801f05ae) (w 0x3c6c27790f10946 0x128c263801f05ae 0x33c7698ce71222 0xc8c19785791222)) (q (w 0x3c0e2ea85e899cf 0x284c34283a517b1 0x7fc6b7902d85da 0x421673381b2a067) (w 0x95434e839d0e36 0xe946b550b79766 0x2e0c37385f89ad7 0x40ce0ff8d6f2066))) (q (q (w 0x1a7486ccb751169 0xe946b58b39020e 0x1c8c5fd8a1303a6 0x40ce36290331152) (w 0x173c0ac8487151d 0x2dd41fa81d3020e 0x17e431a86e7118a 0x35bc5c185f70dd6)) (q (w 0x40cc45988bd03fe 0xf3c06785770946 0x339c76984c9098e 0x1bae29a83230946) (w 0x284c10c839f1cad 0xb2448880cf05d6 0x14d619185350dd6 0x23cc41b912f2179)))))) (q (q (q (q (q (w 0x39f4263857d0af2 0x173a375c4a30992 0x1bb440a8449039a 0x15ac39190f491e7) (w 0x15dc35484e1097a 0x36c4214a8f9762 0x1bac5474ce790b2 0xcbc29a84c9224e)) (q (w 0x194a375c3230946 0x64c379807f0102 0x1a741d28f10951f 0x1e3489787909e23) (w 0x3e1c3e5842b0ebe 0xf442bc857d0946 0x1324263801f0da2 0x1bac438813f0946))) (q (q (w 0x2dd2197c32f0646 0x41c86c5033822a 0x24bc5198d6b1e22 0x3b4c45490e10e46) (w 0x1bac2518577038e 0x42f619783230d8a 0x42da870c6570e35 0x289c21950b79ad6)) (q (w 0x9541d28e4b1bb6 0x1bb41ac836d0c92 0x1b142b5892f0b9e 0x42f40e390eb115a) (w 0x1bac1918577065e 0x44cc488432f9196 0x376e1a089748dd7 0x244406785772295)))) (q (q (q (w 0x1bae19785350dd6 0x9c27a8c5af1ea1 0x3a740928159125a 0x3d4445981df0ad6) (w 0x1bac89384c9019e 0x12f41918535065e 0x15dc35484a309c2 0x5347db8c568647)) (q (w 0x212c197c11101b2 0xcbc41d453590ea 0x3648b4432f90ca 0x24c419788470dd7) (w 0x1524296853f0a6a 0x15f476385470b66 0x1e44443432f8646 0x3c00888d906ba))) (q (q (w 0x71c72e811d0246 0x33c35484e110ea 0x35bc88e4535827e 0x14d4067892d86d6) (w 0x14fc25184bd065e 0x14b43e585490b5e 0x3b1c3b287930a8e 0x211a197c57d0646)) (q (w 0x13c0114535a0f6 0xe9458a81b10522 0xd41aa817d00f6 0x3c03a81fd11b2) (w 0x71c72e811d0246 0x3cc496402381e6 0xf3c0118534925b 0x138425e832f0996))))) (q (q (q (q (w 0x16bc2bb86a90946 0x3c10f830e8047 0x293c54b81f70736 0x1a84164836b1496) (w 0x8e6ff8022865f 0x21c4525cac3108d 0x14b42518ef908c6 0x2c5646483230a9a)) (q (w 0x2e143a24f51a172 0x1fb426580d901a6 0x118c81d8589087a 0x14b42518d85153e) (w 0x2c547a886d10646 0x15346e84b158046 0x128c85c8ef101e6 0x429c0e983230a5a))) (q (q (w 0x36160118b15027e 0x1e42496c92d17d9 0x142449684cb2212 0x1fac3f787e70eba) (w 0x16242a68439087a 0x14b429f84a31df2 0x8c6c2813f0646 0x3cc7824023962a)) (q (w 0x118c5928107038e 0xec2011cb150046 0x7fc3ff4509867a 0x1e460838b248ebb) (w 0x11b23f7c39b19d5 0x11b61d0839b06aa 0x235c187811f1065 0x3cc35082c908da)))) (q (q (q (w 0x47e07981df1d3a 0x8a419c1071281 0x153477c40239bfe 0x118c191852d0a92) (w 0xd848a8492d953e 0x2c56395913506a2 0x2aa011c02310b9 0x66c5198bed855a)) (q (w 0x361603d818b0326 0x24ba6e8c0930155 0x399a778c7231466 0x1740a64f058442) (w 0xc8c2a488ac80bb 0x2636094898c9ea3 0x41ee8a583a313d6 0x1d145f4832121fd))) (q (q (w 0x44bc17284cb0042 0x1ddc251912d0576 0x429e06d88468643 0x423229ac0230a6a) (w 0x43b445450b98222 0x14fc2bb907107be 0x42e425184cb1162 0xc8c29a88411762)) (q (w 0x14d67a8802305ae 0x1fc85ec16d04a9 0x43ae5198193031a 0x151c3e7832110e1) (w 0xc8c296857d1d8e 0x263c00750ed8046 0x1c7a884c88721ff 0xe8c49e81b31e0a)))))))))) (q (q (q (q (q (q (w 0x1b143508125038e 0x14d483d90eca223 0x444443550ed8aee 0x43b445885350aee) (w 0x391c26545359ea2 0x3be42c4843d0fea 0xc843f1511d8a5a 0x14b488e90730fd2)) (q (w 0x14d4893c4a3225a 0x8c1918f5121da 0x3d460e68b148a6b 0x2c5444150ed9076) (w 0x23b2895c535039a 0x1b6c39f85e304c2 0xb8c17386750042 0x36c087810b200a))) (q (q (w 0xd0c59288472263 0x14b477c84632256 0x153429a85af0046 0x96c1a5512b8646) (w 0x1df40e282bd014a 0x53c17282e70f66 0x5c010801b0fd2 0x132c22f846b20e6)) (q (w 0x36c8388001223a 0x16bc01183230946 0x428c425401b8a6a 0x1d2410b828a814b) (w 0xeb41d583410f12 0x11a43ef82bd0c12 0x1fcc173846308d6 0x40ec2a8814f05ca)))) (q (q (q (w 0x10f400b80210002 0x36c265801b20e2 0x14b4251912b014a 0x14d42d780230646) (w 0x1c6c34e8e668037 0xe5c3918991181a 0x1c6a052c87510ca 0x1cac5d789911e0a)) (q (w 0x41e210bc8870746 0x16bc052821721ee 0x26dc58a8864814b 0x391444042178b5e) (w 0xfbc52e83f5075b 0x106c01e911c88d7 0x21c23bed0450846 0x6e00d857720f6))) (q (q (w 0x1ece432915310e9 0x23b24c8c0d51eed 0x39844b4873f068e 0x1df426283d707b2) (w 0x15342968ef908be 0x3be423184ef0226 0x128c89685af0a5a 0x8c00d892d0a9a)) (q (w 0x19f23bec5350646 0x1df489346c38d86 0x6c29a85af0646 0x7fc54b401b8046) (w 0x258c0fb90b48047 0xe6412a432385e2 0x17547214535873e 0x24b672288c48efb))))) (q (q (q (q (w 0x2f0a00dc01b1195 0x5b48a349b783ca 0x3c037905c981b 0x2a3a721c0f101ca) (w 0xbac178868b03fe 0x37fc43a4f0586d6 0x417608388dc9bff 0x7c020902f19f5)) (q (w 0x2e426384eb0b76 0x40be25188dd1222 0x37fc498832f10c9 0x249a498c5490a7e) (w 0x24c4428886106ca 0x249e81785490a7e 0x132a197c32f1071 0x128c3758d472112))) (q (q (w 0x20dc197884a8dd7 0x16f422e8ec6865f 0xcbc0de89318dd6 0x152449388dd09d6) (w 0xcbe00d84a3205e 0xe4448482b11a4d 0x237473e81b7020e 0x249e16b8e8d15ce)) (q (w 0xf1415582b10329 0x417448441958722 0x1b14392819506c6 0x454c41c884b0722) (w 0x44944938ea51096 0x6521e2c2d70946 0x1b141db872506ca 0xede41c883b1096)))) (q (q (q (w 0x128c275810f140d 0x36c46e84cb0216 0x15242a084a3076e 0x6c19783c50a8e) (w 0xf1606e910c876f 0x13ac0208e8d1fc6 0x2442484c8dd0946 0x128c2758041078a)) (q (w 0xf5c857492791ba 0x249c1e2894d1a4f 0x237425184eb0082 0x6c19783b71212) (w 0x6f44988ea49213 0xedc46e84eb1212 0xcbe00d84a3065e 0x211a1dbcf850991))) (q (q (w 0x6c19789099db2 0x249e0db8e5c865f 0x24c62518e5f098d 0x1d3c2f090e70cf9) (w 0xfc46938ede9bff 0x71c8294d27a15e 0x15242518d269cbf 0xb8c7688dfe9a4f)) (q (w 0x2a5a6ffc4cb05ca 0x1aa472f4edf83ee 0x2374083885d0b5e 0x12f4270832f0036) (w 0x86c04c8058865f 0x8842d58d0480b3 0x250449e913d0d16 0xf12682c6a10746)))))) (q (q (q (q (w 0x1bd27c2c4eb0082 0x349c197502f84d6 0x237427580411262 0x2102197c01b0946) (w 0x28744544d27a1da 0x1bc4d3505390ae 0x41ee0b58270a0e3 0x2374083895310e1)) (q (w 0x42c87849538036 0x24f41108a92a113 0x213c46e810709d6 0x254e00d84a312a6) (w 0xd52503ca070995 0x24244a950a3874a 0x4fc1db49538036 0x12f472f43b78946))) (q (q (w 0x21c272fc6a909c2 0x167483d411f823e 0x1bc03a8107001e 0x3a857c10702b2) (w 0x1dc03a882b0c42 0x14fc85750f780de 0x42bc0678a06a15f 0x15142a680410946)) (q (w 0x397c08f81c70226 0x237425184eb020e 0xb44007411f876e 0x281e03a9070876f) (w 0x397a08fc11f10b9 0x17da72fc8dd020e 0x1c8c46450718c6a 0x2e0c83888c2a23b)))) (q (q (w 0xf3c38e81ff07ea 0x2fec1b490b6a0e3 0x41c4391859d03a6 0x132426384eb019e) (w 0x128c72f88dd020e 0x2fee00d8953023e 0x17e42ec8a9309d5 0xf3c54181fb0c96)) (q (w 0x2ecc43084a3098e 0x74c6b58a930d3a 0x237408384eb0b3a 0x2fec42b88610e46) (w 0xcbc4a9811f0946 0xa838036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(13,4649124499310699536469),(17,125906699346101),(39,113260906021007),(41,9076770979996205637767),(44,891808943554232455),(46,144128933447737351),(82,631417430303927241038331641910),(84,9187550532977523703905),(94,155037179535383),(100,100067639189659),(101,619044376919506660841263349915),(113,3099287203109908037636),(141,3173083187703512612868),(143,631395666060375205429671272500),(168,79171347513376),(185,1126021967399051411),(186,9224227824150620029075),(191,549712177088217122676359151752),(202,77380661420819881385189537),(204,1004423673317326988),(207,563003285842878496),(257,12148121733),(263,11601829021193763296100623524350397283310319796245),(267,9408852887573855993910),(274,855784546259615879),(294,220455974060076),(296,192970331111500),(312,67103500276664964442407060),(321,30239925592079),(323,1216014784571498502),(333,84023517582450822507331602),(339,292766964148076561),(346,106115355779217),(355,17531416866987303042596868),(362,633902377916805766566206816407),(379,38388006895682650913808439),(386,8191327264458348617881),(390,104465886920854),(394,382835107532316694),(400,123627312175762159421546549),(401,58337607596435822028701844),(406,4649007398023202455628),(407,77073670124931920721272917),(409,136904768676053),(410,1108009767241474203),(420,2361457992901419450412),(422,4575067281746565644332),(426,12685058222),(439,9298023808193998979227),(450,14757962747159199006766),(451,1153027620096893088),(453,140200686117036),(454,106115691372716),(461,140200551833772),(467,628940642424331266672850813070),(470,8449500604050592022592),(475,100617327526020),(479,33551491892913852274630695),(482,25691666153874806527926278),(494,1139534415615705294),(521,100615448477828),(530,247607655189311302961954177030),(533,224306412503116),(563,38387453479846891496267846),(565,58035191241693079672496192),(566,1148522920622334100),(567,161084493905996),(590,15034097808),(591,1071984270166769830),(598,14351972260597132320786),(604,1044941228570157192),(618,70126147164367078200475797),(633,12953559214),(641,999917878962077846),(644,562985691710447648),(666,12819292332),(669,9371954918370892693659),(670,9224385468831423414426),(685,139103053717710),(694,45633423851542),(709,936832844864536709),(711,1148541615004565708),(713,74357239914028594649227462),(747,222108194734179),(751,37782953708079925550268453),(759,128106796458149),(773,468430992672546863),(777,9408961004756541432034),(784,125906229338259),(786,1148557009912176828),(865,727945618362887658983301373958),(871,84122438541446),(873,37782953708079925550424114),(881,563003285440167968),(884,77682818922115706425475220),(885,1012664271796683030155034304535),(901,118761685459092),(909,1153061708313116862),(910,1135032458745126981),(927,213856219611140),(928,999903581619536019),(929,216055242866692),(930,218254266122244),(931,414377898519330836),(932,213858904293420),(933,222652312633348),(934,572010485164728400),(935,224851335888900),(936,9298203974172413296776),(940,3350799),(942,127008962543797),(943,3252501),(944,1004420927289540672),(945,3318037),(946,3350805),(947,3186967),(949,3252503),(951,3318039),(952,3350807),(954,3318043),(955,3350811),(957,3318049),(958,88859885128368867582066694),(960,3219749),(961,3252517),(963,3350821),(964,3186983),(966,3252519),(967,1148557009912430812),(968,83018967064646),(969,3350823),(970,216057927548972),(971,14646976032994075500562),(972,217707194990636),(973,14499402080404399087634),(974,222105241501740),(975,224854020571180),(979,213861052039244),(980,216060075294796),(981,220458121805900),(983,4575080794195117850668),(985,9408659220693304999990),(988,9076798001594171441302),(990,3350847),(991,1040435979809554582),(993,3252549),(995,3252551),(996,15053002578593220976646),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,14757823148216879308818),(1001,15052948535398095282194),(1002,218259904036963),(1003,224307217989731),(1004,9445881521098123124919),(1005,3219805),(1006,3285359),(1008,3318109),(1011,3318111),(1015,9408947463717465219244),(1016,9298280535366078734472),(1017,54429382639636),(1019,9408979015306290381018),(1020,567041827846159126976353247292),(1021,18135842856281024290144260),(1022,20771215912812273885561248038315737132),(1023,127008962543780),(1024,2990429),(1029,8560329705973257527462),(1030,1044962122311188663),(1033,9445872513899875238061),(1034,9445872513899271258316),(1035,77380587534779240031101076),(1036,77380587534781988810170516),(1037,32989040254996),(1049,140200014921751),(1066,972865490711117958),(1129,56631157776466),(1130,1139548160517644476),(1131,1107989974220185750),(1132,12617949317),(1133,69827377741886),(1134,51682885672982),(1135,779213455983067284),(1136,563009333223923780),(1137,69825297276990),(1138,108313439240333),(1139,382838957635182617),(1140,382838957366747161),(1141,9408812373322977894598),(1142,1747451633954234372),(1143,3689546993467687747588),(1144,140200551858348),(1145,77380587633862830483816668),(1146,1071984270166614182),(1147,391843406298685460),(1148,8744716073670656098485),(1149,1153061708313116883),(1150,17593863946257),(1151,12282159236),(1152,15101321420),(1153,51682885394454),(1154,117107988676740),(1155,990910679573217414),(1156,684598826245988407),(1157,34088551882774),(1158,1153061709319864540),(1159,9371810785588281720979),(1160,50583374045204),(1161,9408839395470833500310),(1162,140202162692249),(1163,1153058409375604889),(1164,84122774159492),(1165,10268893316),(1166,1134995625105686592),(1167,8302007728898592415880),(1168,12953575596),(1169,972883632652992648),(1170,495453140528439366),(1171,614085967227608346375146864673),(1172,1116981226327769152),(1173,1157494381789249600),(1174,9371977422623053168742),(1175,1153061709319733436),(1176,436900847076171861),(1177,51682885673030),(1178,7969682573058013659200),(1179,9445881521099733975233),(1180,54432134520902),(1181,106115690905654),(1182,140200014823574),(1183,468429892288667684),(1184,140200014921878),(1185,1049444274347475008),(1186,968378385771675798),(1187,69827377872990),(1188,572017632124526614),(1189,572017632124526662),(1190,47834460618772),(1191,69827377872958),(1192,1153061709319864508),(1193,631395363865813795417354838068),(1194,102266729513125),(1195,572024229194113079),(1196,572025878461554743),(1197,127008022601863),(1198,1148557008301686972),(1199,9334908288592877338778),(1200,855768601864618126),(1201,135802303979668),(1202,84122707067016),(1203,106115355779246),(1204,30240126828564),(1205,999883789940473998),(1206,9335178522163913654413),(1207,9371635122109512581172),(1208,125906699329714),(1209,84122639433780),(1210,3320765255823988736044),(1211,136904298913985),(1212,1107986125593690247),(1213,140754200232119),(1214,12617949331),(1215,117110606307475),(1216,117110136283270),(1217,9445872513898734166197),(1218,140204712665241),(1219,1153060609605738557),(1220,990910129817165977),(1221,1148522370866495638),(1222,104465886814343),(1223,12953510023),(1224,247613699744590872965927837702),(1225,7305734894393693896839),(1226,468429891147554852),(1227,1153060609606779061),(1228,9445872497403912134830),(1229,972861642084778119),(1230,1139529467276443796),(1231,14832804046),(1232,103366375415956),(1233,15089679859869974413318),(1234,105015844151461),(1235,10402971780),(1236,945853788350218387),(1237,945856537129287827),(1238,117110270509203),(1239,1071984270166769847),(1240,139100503318676),(1241,104465886994582),(1242,140204713124072),(1243,1153060607928836279),(1244,571992890495336480),(1245,1013428677844189334),(1246,69825498669118),(1247,116010759012502),(1248,9335052421375286984858),(1249,1148518522240155798),(1250,139103053660364),(1251,46733808001044),(1252,140204444418241),(1253,9445881507353825247385),(1254,1153060609606820021),(1255,999919524538138766),(1256,1153060609405452476),(1257,572008835561537558),(1258,968358042658717828),(1259,118207768879236),(1260,824242854582861956),(1261,100615582834820),(1262,1153060605781213337),(1263,1031445275444158597),(1264,6493974569610265034885),(1265,69827377725500),(1266,571992890495352870),(1267,116556621946973),(1268,84122639843460),(1269,10268876934),(1270,572025878327337013),(1271,972865490711019653),(1272,53198639719287136334233736),(1273,138554371514540),(1274,628941247698974383220416757902),(1275,201766424133708),(1276,4095636601008770613294),(1277,69823731201487537983512728),(1278,108308875313222),(1279,4685909891719199383577),(1280,10268893321),(1281,972865490711142548),(1282,9445881522749001547998),(1283,10403127433),(1284,2140029502323630850052),(1285,9298203974172413624516),(1286,130307698565256),(1287,1135037413796184200),(1288,628949711360424914528851345563),(1289,139100905971886),(1290,999903580948406414),(1291,563017030878896181),(1292,91812912316438),(1293,32989040255012),(1294,125906363785364),(1295,572010484829143110),(1296,55531511914578),(1297,563005485268770898),(1298,16980336855),(1299,140202498285778),(1300,9335097462319832735908),(1301,66498779337617295855370248),(1302,9335160511064274591891),(1303,3837386668333064380454),(1304,34088551882790),(1305,16980091054),(1306,16980353230),(1307,71333560125763488272449669),(1308,2109620692289712716710386317246500),(1309,81919790981188),(1310,130300517498972),(1311,486445941139333188),(1312,3984965149814021595204),(1313,1107986125795016852),(1314,9224412492627606724791),(1315,71335183677961888196108370),(1316,4058752127208035762198),(1317,684594977619623991),(1318,100617327853740),(1319,139100503318661),(1320,69827377856604),(1321,571992890495377446),(1322,140754200363239),(1323,140750441848848),(1324,563000534983155748),(1325,9445881521099734106327),(1326,1026926273861558336),(1327,85222420037766),(1328,972894631594008597),(1329,140204578291884),(1330,562985691106377760),(1331,423386198426705945),(1332,4685909891719534927897),(1333,391851654179504153),(1334,9224480046622218576019),(1335,12953575613),(1336,17181450416),(1337,83015275585544),(1338,55531511914516),(1339,70126147164337935236415580),(1340,4612068860133533720601),(1341,4686035998007666155573),(1342,67707446749695258907492488),(1343,140750441906239),(1344,999903583431557270),(1345,631387505663442291799888666676),(1346,201764276387884),(1347,83015275585556),(1348,1026920776303419446),(1349,563017029805252677),(1350,97311141642272),(1351,626473226154834526316784681105),(1352,9076653868811292082326),(1353,1035926876180766772),(1354,1157564759124213825),(1355,103366375415972),(1356,1121531562715979860),(1357,572010485164728352),(1358,99517815898244),(1359,391859901523484697),(1360,127006076666023),(1361,990895284665188492),(1362,382836208453320729),(1363,130306356584580),(1364,572024229395554366),(1365,130306356584585),(1366,125350500278292),(1367,141304358969468),(1368,141303955308668),(1369,53332488224785),(1370,67623992074260),(1371,4612100396326712680473),(1372,4612172464368527114300),(1373,106115557138606),(1374,68725651431484),(1375,563000536661000252),(1376,75318694191124),(1377,391858252256043033),(1378,8560320698774472466596),(1379,9298226493818341466245),(1380,99517749108884),(1381,8117414157133011886213),(1382,382835108740366361),(1383,1139547611433074881),(1384,1126004373065261234),(1385,9335097462319832473764),(1386,108307600261140),(1387,69825297104947),(1388,436895898602676292),(1389,869298094457880736),(1390,109411541114962),(1391,414379000178581529),(1392,4612122915425703338009),(1393,572010484829167686),(1394,609126650398519927660924878935),(1395,563003286044188704),(1396,869299194305052817),(1397,1121500773102297238),(1398,13826097307),(1399,81915763957782),(1400,9445881522749001547966),(1401,38387896237737305700835372),(1402,30240126844950),(1403,9445872500153026781344),(1404,572010484829044758),(1405,8560320698775009263749),(1406,47833453846550),(1407,1148555359906676919),(1408,238708374114467845),(1409,968391031027835033),(1410,14295687315),(1411,1040437078246555702),(1412,1153060604975915181),(1413,81919790981202),(1414,990895282853150867),(1415,105007723020320),(1416,7674638263316085088398),(1417,563000534983155732),(1418,140202833617056),(1419,720660062952030231),(1420,1121531562716471449),(1421,136904768675993),(1422,563017030140862524),(1423,130300517253180),(1424,1013422079700615318),(1425,1121531562716569753),(1426,47834460635158),(1427,990910679572709445),(1428,972895731307806868),(1429,936844940499099784),(1430,1153058410315129045),(1431,1121523316177813670),(1432,8117414164280642797713),(1433,77077544414117043620905126),(1434,9076811514592278274246),(1435,9408965501208202059959),(1436,9445881521099733999806),(1437,8412580035474758303764),(1438,495453140528439334),(1439,1107994922022486151),(1440,139654017376430),(1441,38387490413869084560539692),(1442,468430992404308006),(1443,8781695141208258961583),(1444,1153027619761291424),(1445,633901771608996330661837840452),(1446,9076870067985174544455),(1447,69822476669742844266422359),(1448,105011884302430),(1449,972865490711134341),(1450,972894630654935133),(1451,136904701681880),(1452,103366241058969),(1453,1148541612991111321),(1454,563003284902903825),(1455,17181450385),(1456,8781474434586324025489),(1457,127005875388591),(1458,3837386685926659637270),(1459,56631157776406),(1460,1139548161390158012),(1461,1148544911525994674),(1462,9076811516241478590614),(1463,103366240837765),(1464,990895284665188500),(1465,14362140743),(1466,56630687973398),(1467,9076843046387410083975),(1468,9335065917328211574932),(1469,56631627538470),(1470,9335178527112722612397),(1471,124807187701924),(1472,9408884439714182512806),(1473,124806717800596),(1474,47834259185671),(1475,1153027618216861757),(1476,1040432131183132807),(1477,8191210148874247389329),(1478,1031423832416747653),(1479,139100368830564),(1480,1107986125795221654),(1481,9335183005420965167254),(1482,1040435979809628310),(1483,9408852906269715611798),(1484,999899734335553686),(1485,544992186539229222),(1486,1787976885586771972),(1487,6494006103054195196039),(1488,1153045212618424492),(1489,56630687997974),(1490,9076653868811560345735),(1491,9335065929974743187604),(1492,1153061707440644289),(1493,139101174472878),(1494,28413077566733106960080900),(1495,106115154362518),(1496,8264952076524132671509),(1497,9445881518899099713708),(1498,99517748904069),(1499,100617461858437),(1500,1026937271394050132),(1501,100616522317956),(1502,950360136756641924),(1503,117112149426308),(1504,5192923331761314540496532849467602),(1505,1153060605781270688),(1506,990909030103941189),(1507,98410451886102),(1508,7047444454062500708488),(1509,103366241173637),(1510,3136320334185749331972),(1511,56826191711672146827321412),(1512,9445872512250003554485),(1513,9076766473646993752159),(1514,382843355748802580),(1515,140754200223957),(1516,9445881522749001416894),(1517,14646962506250328260612),(1518,12147925126),(1519,9261373529272213880982),(1520,1148555356550946997),(1521,9445881521099733065823),(1522,14429888659),(1523,212944427136656475319624056836),(1524,47832917008403),(1525,34088551653395),(1526,6457081081462845964424),(1527,81919321194564),(1528,53332421550148),(1529,572010485097603104),(1530,1153061709319692478),(1531,77380661434351023514378446),(1532,414377897445457925),(1534,1148540514956067020),(1535,45633893752854),(1536,140204712845505),(1537,10805051408),(1538,1139529467276443829),(1539,9445872513899875115196),(1540,8117540287063797440645),(1541,69822679752751),(1542,869299194304921755),(1543,121501739794452),(1544,6494033124651959386247),(1545,1787959290313760772),(1546,968374535333232772),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,8412706206641659478157),(1550,68916889244808477129744544),(1551,563003834994483255),(1552,68725651243067),(1553,9408965508355497582782),(1554,9408965508355497582785),(1555,14429642884),(1556,69827176046639),(1557,4575283472122610548780),(1558,4575283472122811891761),(1559,109408386940936),(1560,4575283473772683313201),(1561,37480722140567033904218156),(1562,1153061709319749815),(1563,30239858483222),(1564,563000535318634528),(1565,563007134804648013),(1566,68725651284027),(1567,563007134804615245),(1568,468430992672219143),(1569,31435871794158843363450912),(1570,544994935452770340),(1571,30528771529027799841030148),(1572,468430992672809039),(1573,1139516820879220884),(1574,1153061709319692471),(1575,1135029716073300092),(1576,486445941273698372),(1577,1139516820879220900),(1578,468429892825489444),(1579,2515249074903823188992562502352900),(1580,77380587498732848476881044),(1581,200664764760108),(1582,69825297129531),(1583,141304223744064),(1584,141295700901952),(1585,3837377684776262672452),(1586,544992186538844167),(1587,990910129817288852),(1588,633901773896045792791588741188),(1589,572024229395554336),(1590,572025876515348512),(1591,1004420926618452022),(1592,3099363781346339233798),(1593,108312969494662),(1594,468427692124086289),(1595,74961665921338909469622420),(1596,5172638446277990141194655717916862),(1597,122604070346814),(1598,990910129817288885),(1599,105011884277854),(1600,9076766462650871070886),(1601,5192923322692562900758818080989252),(1602,69826370846779),(1603,68725181653069),(1604,4021840617514677665836),(1605,1837529677708247086),(1606,20771662115917615945649282286008549382),(1607,571992890025566240),(1608,68726255476821),(1609,1139540462862188716),(1610,468429891281420293),(1611,131400163344478),(1612,8412688192243149996164),(1613,53332488609824),(1614,108311090102342),(1615,8043753310768959438996),(1616,1824027674583752780),(1617,1783495277937418316),(1618,1004420928631717972),(1619,1121517267924459668),(1620,140202162446514),(1621,1148557009912430780),(1622,631425893780959848112539213892),(1623,77078245480477032680317118),(1624,123159329734855),(1625,53332622442513),(1626,138000857333908),(1627,9076798001593969074199),(1628,609136625549340423124380074134),(1629,6678284371163511226453),(1630,106115020128404),(1631,131407076245695),(1632,572013784035156050),(1633,8523395679932774531204),(1634,117110136520878),(1635,6493974569610130817159),(1636,139654017458350),(1637,468427692862636064),(1638,47830903496711),(1639,563007134804754509),(1640,130307430326404),(1641,468430992874135631),(1642,3837386691975785865248),(1643,468430991464718404),(1644,68726255427661),(1645,1044931881714614281),(1646,463906499438460975),(1647,463901001544548359),(1648,2089231806845254059076751080964100),(1649,468430992672694351),(1650,9799082121),(1651,8412526029114077519893),(1652,1765480330611507246),(1653,1107989974220161199),(1654,68725584339004),(1655,1148538315999994054),(1656,1315111018065862660),(1657,454914145603756037),(1658,131407076188294),(1659,1013431426489106636),(1660,140754200223897),(1661,1992356458997280194564),(1662,53332622385169),(1663,88859811269309688327757847),(1664,103366241173657),(1665,67102983767830900373586054),(1666,9445881484261262041238),(1667,1139547611433017560),(1668,140204444491992),(1669,122601385640006),(1670,1139547610023387289),(1671,9335065929974743072916),(1672,468429892288561160),(1673,126457663250569),(1674,1044961020786016365),(1675,1067410293070250052),(1676,74357129233564152391721113),(1677,1139547611432943809),(1678,609136020532996765652402487430),(1679,9187514495383337353363),(1680,972865490711019655),(1681,972865490711117959),(1682,549707644132965457773498335366),(1683,1148501474306162712),(1684,55312193634059060834254911),(1685,55313042283380487756718167),(1686,572013784035156053),(1687,56631157776469),(1688,720660063086321797),(1689,1121526065091354820),(1690,6457112614906776092808),(1691,9076770979996407218326),(1692,91816133959767),(1693,9187519006128649724039),(1694,1121500773102297223),(1695,140754602934465),(1696,140204712829121),(1697,1121527164602982497),(1698,4575283472122610548773),(1699,1842020078028251140),(1700,1148557009912316094),(1701,468429893161099300),(1702,869299194305134737),(1703,1013430876867567764),(1704,55531042127892),(1705,125906229543045),(1706,7969961830873688367239),(1707,52232909922324),(1708,9224480049372071608498),(1709,572025878730129458),(1710,990910679573217413),(1711,118757994471557),(1712,66498779337639292866560134),(1713,436884899660742676),(1714,8117526774614507036806),(1715,549493036112338997),(1716,8818543570815791923350),(1717,9445881505701805949078),(1718,1153060609606779073),(1719,125906699329684),(1720,441397847553171511),(1721,75323526398020),(1722,534838459649448171793478631492),(1723,8191295734861366821014),(1724,8523368657784919343254),(1725,1153060608667254977),(1726,1153060608197435573),(1727,1153061708313141438),(1728,1148557008569901229),(1729,3689610048812018343940),(1730,626464156702119452207947513989),(1731,118757524668552),(1732,66498889919009148279898245),(1733,571992890830938160),(1734,1148557009912340655),(1735,17593863929873),(1736,1139548161390158005),(1737,1153027620231151769),(1738,9076770979996205965462),(1739,1121518367436087446),(1740,84122707067025),(1741,1153058409308528856),(1742,571992890830938144),(1743,972894631594926228),(1744,7969880736940317376645),(1745,9408879927867479834831),(1746,562985691710398496),(1747,1076417492459208774),(1748,1121523865665151129),(1749,9076798002144061571207),(1750,130307430326444),(1751,999917878962151559),(1752,1121518367436087431),(1753,628947897455209185317934907527),(1754,9076838537839242788999),(1755,1153045214564942040),(1756,77380661420849021262217422),(1757,4686035998007800373303),(1758,567041827846159105529970335794),(1759,1044931881714524295),(1760,74357129229057803783684231),(1761,1139529467276443801),(1762,139102651064473),(1763,869298093988085920),(1764,1153060607593439420),(1765,1130525566757953671),(1766,1013394038865428616),(1767,720660062952030343),(1768,6494042131851214160008),(1769,990910679572709523),(1770,16913375373),(1771,1044962122512498852),(1772,9335178524913699397813),(1773,222852783929048801469377454126),(1774,77379554481080115515662496),(1775,1153060608667254995),(1776,9445872495206566863053),(1777,9445746396616225063065),(1778,1013431976446263501),(1779,571992890495352854),(1780,571992890495377430),(1781,4685864843627626668057),(1782,138554371571901),(1783,9076798003793396162695),(1784,136905708331224),(1785,562985691106394148),(1786,77682819084263437972988085),(1787,1062977070777794597),(1788,7969961801733610045576),(1789,609136020754362200886062203014),(1790,1044962118149931143),(1791,171522918010841304290395776262076853534726),(1792,83016819294246),(1793,9076798003793396162710),(1794,1107986124788383891),(1795,1044962119425228936),(1796,136904768684215),(1797,1013428673683046548),(1798,1648386740299874343),(1799,6752256010987735302238),(1800,140204713124056),(1801,1153058410315030681),(1802,1148524020133838998),(1803,9335065929974743187652),(1804,1148557009039925461),(1805,127005875388566),(1806,959366238378950809),(1807,103915861745684),(1808,923346238124064922),(1809,824246703007891592),(1810,76775866388575340004229286),(1811,106115154362391),(1812,1148533915738488982),(1813,3210116305033915269145),(1814,423386197419933718),(1815,84122639941766),(1816,2089249138005804045390101610545156),(1817,139654017433777),(1818,125906699378869),(1819,12953534641),(1820,1040435979809603750),(1821,9408911461862038323398),(1822,1837528577726980174),(1823,38386715538020300621275180),(1824,9445854497302006997205),(1825,614085967227608350223638904981),(1826,127008962560183),(1827,1842018980395655174),(1828,563003285440069692),(1829,1148557008301613246),(1830,15436030057),(1831,423386197889835033),(1832,67103352950413652806238343),(1833,9445872513898734149806),(1834,1139532205316579349),(1835,104465886920857),(1836,96768164536453),(1837,563017029805056045),(1838,614085967227608350223638904980),(1839,67706524308891186391343189),(1840,230282539526668469289428901894),(1841,1044930232447017093),(1842,563000534513369133),(1843,16040902799),(1844,572010484829167638),(1845,1121520012542263444),(1846,1031423832416788613),(1847,1107991623487602863),(1848,140204444491929),(1849,121504558719036),(1850,117110136520837),(1851,118209782366343),(1852,12282355862),(1853,116010624778388),(1854,6715425574331791884309),(1855,9335097462319832539309),(1856,619042261483807790925434208406),(1857,490949539357368390),(1858,631423777755100336306609701014),(1859,140204444491991),(1860,140204444549345),(1861,572025879535558743),(1862,563003285574426644),(1863,68726724984891),(1864,67102024384000184250007604),(1865,8523409194030259167385),(1866,869298093988085913),(1867,125907034923189),(1868,4649079455616703496238),(1869,609136625549358436973200851078),(1870,824246703007891591),(1871,609136625549358436972127109254),(1872,1107989974488637606),(1873,8744783632612264771732),(1874,414377900465627161),(1875,75264192569184845861150872),(1876,1153060609606721724),(1877,4685936918815998140441),(1878,1130524467044843668),(1879,9445746396616225054880),(1880,572011034853392434),(1881,12839492372788973043793),(1882,4685909891720273322016),(1883,1126004373065261239),(1884,436884902009765913),(1885,972865490711117957),(1886,1139534415213011092),(1887,125357547167876),(1888,972894631594336349),(1889,9224493560170953719986),(1890,1139516820879220909),(1891,1837521980522930254),(1892,1153060608130326709),(1893,968379483134885942),(1894,77380587534779238151618708),(1895,15053092659383337893938),(1896,454892702778163205),(1897,55531511930965),(1898,9408979023553500029150),(1899,140754200363191),(1900,423386199433338905),(1901,114905944997896),(1902,463918596079673369),(1903,103366375415981),(1904,56630687506451),(1905,5192910944804581875748044407046296),(1906,33539064520742),(1907,495453140528414807),(1908,495453140528439383),(1909,544757998046166471821327204422),(1910,391843405828882440),(1911,54432000286740),(1912,1148557008301686958),(1913,423386199231766547),(1914,1044935729871003783),(1915,255042852133805447216663412740),(1916,4649011904371877331020),(1917,121502545084448),(1918,9408839397120100843670),(1919,47832447107091),(1920,563017029335531597),(1921,468430992873914404),(1922,9335043392731595571345),(1923,8301994206003069091976),(1924,69521646915150923868856342),(1925,15301812329),(1926,9408884439712303276198),(1927,9664471121),(1928,1148555359436914863),(1929,117110941851801),(1930,84122774061188),(1931,110016824845891427021455428),(1932,1148557009912447198),(1933,3209981195393813356548),(1934,1139548160517742780),(1935,9408852905719624155286),(1936,9445881521099733999809),(1937,563017029805154349),(1938,292766964148019217),(1939,69826371084375),(1940,8302034716959037333646),(1941,572017629976780822),(1942,38386900045993434027507756),(1943,544991085618315332),(1944,1013429776953213073),(1945,123709689569425),(1946,140204712927415),(1947,9445872513899338367149),(1948,1022438075987951764),(1949,53332622811168),(1950,29319771904421380357472300),(1951,136904834859108),(1952,1121523865060425782),(1953,126452360929359),(1954,136903760969752),(1955,3763342978061292322820),(1956,191870819483724),(1957,1992455546985175367684),(1958,74357719601440899416244374),(1959,1108016365720871095),(1960,17114603713),(1961,76473265944723370605379734),(1962,1139548706716352662),(1963,1153058409374793782),(1964,2140065532221906542598),(1965,75264413921088933163139126),(1966,1139547611433017559),(1967,136904567357623),(1968,7969714099905612628100),(1969,972878135564640402),(1970,468430992874053668),(1971,136905774579814),(1972,468427693399597124),(1973,572013781216305199),(1974,127555161342085),(1975,1153060608667254963),(1976,1067474069577007252),(1977,8781695141206178611372),(1978,3542193746401240399948),(1979,30225359338372845508116486),(1980,9445800424966601416864),(1981,36573990994972750910038069),(1982,69824827506767),(1983,30226798337552225449451541),(1984,454896551270432813),(1985,1044962122311327879),(1986,1906761930002791852081350944415765),(1987,1783478785128718412),(1988,1648378493358686257),(1989,100617327837351),(1990,1121500773102223510),(1991,77078245480485829779841196),(1992,8486186868884012990486),(1993,27203967239140392348729348),(1994,1022421581635739802),(1995,391847256133091353),(1996,391847256133115929),(1997,130857387729079),(1998,572025878663061566),(1999,117661570228361),(2000,9076870068535266394247),(2001,1324119320187691014),(2002,609138438938087858917432672390),(2003,9076766458802244731033),(2004,382835107062530056),(2005,75264118773202451481403598),(2006,9408965514403885097150),(2007,8301994206003068993669),(2008,562982392705753108),(2009,423386197419933721),(2010,4827785482278566801817606686490711),(2011,391843405828792327),(2012,87971199107205),(2013,423386199232012307),(2014,7969961814378463568008),(2015,572008833883758630),(2016,391851654649405465),(2017,74357129233564150579642518),(2018,1328595429071634469),(2019,454910295165779973),(2020,1107989974220185766),(2021,83020040822866),(2022,1315079681447600149),(2023,468429893160902701),(2024,968361891083747464),(2025,968378385771577497),(2026,8228238753808459759764),(2027,860256252667011120),(2028,140200014823577),(2029,436884902143983641),(2030,118210252169382),(2031,1842007985816510510),(2032,572013783833829438),(2033,4612122914324849532953),(2034,468430991934283783),(2035,68726725238869),(2036,9076798001593164685478),(2037,135802303979684),(2038,126457663250599),(2039,69827377856572),(2040,454910297111961625),(2041,55531176370196),(2042,454911396824915993),(2043,127555161341989),(2044,257522661627091293989276532740),(2045,2576175538225075449395465706487852),(2046,90713736257556),(2047,486445941139456085),(2048,495453140528382039),(2049,118210453495974),(2050,382843355748802585),(2051,972894628239057046),(2052,126457663250575),(2053,3099363781346204991494),(2054,860235361274994713),(2055,247715573369307155),(2056,6678284371163511267413),(2057,454892702778204165),(2058,88255422209552704338296836),(2059,68723436593188),(2060,572024229798355023),(2061,454910295635566617),(2062,1013428127954239648),(2063,69825901322327),(2064,25993897608793307228454916),(2065,5963328036398969960842355181559831),(2066,468427692728123400),(2067,3837377684776531107872),(2068,14811038588906117376638985),(2069,69826370871355),(2070,633902378470167537688545362068),(2071,9445872506202152607909),(2072,68726724976693),(2073,463918595878346759),(2074,1787940598146211846),(2075,108307734503444),(2076,4612122903329531928601),(2077,4575224926977527496780),(2078,468429891953074246),(2079,436895898468458528),(2080,626472621544323758562007515284),(2081,3763397025106856566790),(2082,57180980633668),(2083,108308875436111),(2084,1013431976379195575),(2085,1819524072808636460),(2086,563017029469773901),(2087,270245118056210477),(2088,860257354729111639),(2089,8264965585124260053044),(2090,554003234286264358),(2091,240189082819664412155060797484),(2092,14647106637931078631428),(2093,14610114074992051601452),(2094,83019436843093),(2095,869299194305052825),(2096,50583239294981),(2097,972894630453649558),(2098,31435797966661147397955637),(2099,9408979023552627589310),(2100,123616465476733266517180420),(2101,441403896880578610),(2102,572025878461669447),(2103,572025877991931983),(2104,623976489153963960525595926597),(2105,1567320846489067599),(2106,1819489987679658030),(2107,563017030409134125),(2108,9334917261701163778102),(2109,67103500276664414485250195),(2110,626472621581253276056335949976),(2111,572024230267854903),(2112,9334921796642577711264),(2113,9298028299147228971062),(2114,8818579617206003564694),(2115,3210116319875443114004),(2116,27204041057642987512864791),(2117,855786744276238478),(2118,391859898503315476),(2119,4095641094161963606038),(2120,27204041026120539034501124),(2121,4612176961917619044372),(2122,6752310062980900307046),(2123,123315045705593203014074439),(2124,96114288695359378257608758),(2125,15053115190025522962517),(2126,436899746759057433),(2127,454899300049461268),(2128,274849892430330134443007098934),(2129,140200551882933),(2130,4501505510174121058354),(2131,83568588398613),(2132,68726725025851),(2133,1837528578062385196),(2134,140199880499254),(2135,77077322755925842137423895),(2136,74357498236005667501957255),(2137,9261089781600605954142),(2138,9076667379610442629270),(2140,391859900516605972),(2141,9408839372927153651857),(2142,11678351515),(2143,292763115857412116),(2144,1837538475210555468),(2145,15053115172981817532478),(2146,314474250221092894978391728190),(2147,2576081446922891215255984782090246),(2148,9335083949869669654692),(2149,69825297096763),(2150,9335079391288017813558),(2151,37480242601799905857560645),(2152,3763586205431351590988),(2153,3689794720588882346055),(2154,302087596051928944325132083250),(2155,16617297288917450319783150509495918642),(2156,8486529149602854748182),(2157,9408695262138332397718),(2158,1139514621787897910),(2159,1783494178157273166),(2160,1153061707239112815),(2161,1139532214645293120),(2162,68913420747953181355851800),(2163,15053110685878018875453),(2164,77380661434350473758605366),(2165,9335043388883304874129),(2166,1148541610238672920),(2167,140200014872726),(2168,3320805793169309999122),(2169,77380587516765934992490550),(2170,633900261816965561004399952024),(2171,815235654388318224),(2172,77078356079876674463203382),(2173,1157564200911634496),(2174,1157565308946088000),(2175,106115154198660),(2176,391858252256043027),(2177,15786408082237463954542165518253727750),(2178,67705896988974545163960372),(2179,9408979015306290380975),(2180,9297983252154631028800),(2181,70126147015732345095528584),(2182,1992356458997481521156),(2183,7969714099905478312068),(2184,1148557008100057241),(2185,106113677393944),(2186,140200014872729),(2187,104465886920839),(2188,14905261980171605827628),(2189,237713202851774116047855476780),(2190,141304358772860),(2191,1318976),(2192,1148544910854865062),(2193,141304358510688),(2196,12953559217),(2198,391858251249393671),(2199,15089828512194930057237),(2200,37782141979264944403849239),(2201,98966247743509),(2202,1153061705292939424),(2203,972865490711117847),(2204,309515236361306589134762164230),(2205,1157563659344150593),(2206,1153061707239055513),(2210,42041865953989732190160205869883236404),(2212,106115490029716),(2214,139101174472881),(2215,1153027620231135392),(2221,88859885128367218314625047),(2222,7231862348606625349765),(2223,10773389469341865779204),(2225,563009333223759925),(2229,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722154,get4 s2722154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42ba5fdc3ef09d5 0x162857c0f303a6 0x42bc46e50b780de 0x2a0c00d89531cbe) (w 0x42be6b58ef09cbf 0x2374083859d03a6 0x397c42b88610e46 0x254c08f8a830a7e)) (q (w 0x44c208fc32f0036 0x391445449538686 0xfd41eb8a839156 0x21ac26584eb07de) (w 0x128c4208bb11db2 0xcbc08f82d70036 0x19f42f090d69cbf 0x132c27586d50a8a))) (q (q (w 0x435e4b482e30992 0xb8c26582bf21e1 0x3972892cced0946 0x1aa427084bd1c86) (w 0x449e1a08f809c87 0x237408381c71c85 0x43b2721c01b1cbe 0x42246934e5f81b6)) (q (w 0x132c264832f0a8a 0x397c251801b11ba 0x292693c11f1c86 0x237469381070b3a) (w 0x128c2758e430036 0x38dc1e440a58036 0x6bc6b584f302da 0x41c88983970b3a)))) (q (q (q (w 0x3b6441d88dd0e56 0x390c197801b014a 0x254c1e29124814b 0xf124a9c0410686) (w 0x13ac1e2c04101b6 0x6c46e84a31a4f 0x138487a4e5f823e 0x21d42ce87230d52)) (q (w 0x14fc2758953097a 0x43b646e84a30992 0xfd438e8e451185 0x3cd425184cb07de) (w 0x237425184eb12a6 0x390c0528e5f21da 0x6c484801b023e 0x254e2b590ae814b))) (q (q (w 0x43947228b5b1101 0xfdc3a290df1442 0x128c1f783f507e2 0x128c10b84eb027e) (w 0x37406a832f0036 0x2d6e72180a5023e 0x43c47bf86bb0cf9 0xfc486f84c71442)) (q (w 0xaec896874509d6 0x35400d84a316b6 0x3bc25adc11f01ba 0x22042ce90e3220e) (w 0xfd40ef8b15110e 0x6c2518b5b09d6 0x2d6e0528e43065e 0x128c265846b09d5))))) (q (q (q (q (w 0x85e0ef8217162a 0x1cac1c882b10795 0x390c00d821688d7 0x435a10bcb5b014a) (w 0x6c25182170576 0x85e5ad811f065e 0x132459d853f1e6d 0x11ac44386c521fa)) (q (w 0x1ecc46e810721de 0x23ba235c4a303a6 0x132c010825f1bfe 0x44c4b482e30992) (w 0x11ac15d912d11ba 0x6c2518b5b042e 0x294721811f065e 0x43c486f84c6842f))) (q (q (w 0x3743a284a307e2 0xd0c676912501aa 0x874519432f8082 0x18d42ec895d0c46) (w 0x254a235c69d0ad6 0xcbc46487230b3a 0x128c27581c7020e 0x6c10b88dd1c86)) (q (w 0x17da00dc0a5023e 0x232a052c235045e 0x1bac763401b8036 0x2b208fc1bd0b76) (w 0xb2470d42178126 0x28cc5b88254845f 0xcbe1408214846b 0x10aa375ceff17d2)))) (q (q (q (w 0x2fcc79d8d4708ba 0x15fc0a080d90b7a 0x287c2bf88dd108e 0x221a4a9c4a30036) (w 0x179a58ac8651362 0x3d4c2ea81eb0c7a 0x21144218c531d8a 0xd74011822f1096)) (q (w 0xf645d6883b1072 0x15fc46e81071efa 0x14fc265843d1d1a 0x128c4a984c90a82) (w 0x422441b4b5b8036 0x287c2bf88dd16b6 0x254c26485410996 0x25b25adc01b0946))) (q (q (w 0x3c140fb80890d16 0x2364178819305d6 0x2dc608990f092db 0x132c264854116b6) (w 0x15fc46e8a1f12a6 0x42424a9c01b0946 0x34c82685850b06 0x6c35c884701b2)) (q (w 0x37fe6a3909a96b7 0x211c06c8b5b09de 0x6325adc01b0946 0x24846064e43981a) (w 0xbc40c681f71cbf 0x128c264853f06ba 0x1340d74f058396 0x43fc438404d8362)))))) (q (q (q (q (q (w 0x2d6c78280eb01fa 0x397c490804c9e0b 0x3c1485c8846809b 0x4d45c84f0596b6) (w 0x5b40b58255001e 0x258c46c818d03ee 0xb148344f3785e2 0x1b4c3208f2d1102)) (q (w 0xd5436d827916c6 0x21fc1ef8f370672 0x14fc35c84a3143a 0x7dc7f542c58592) (w 0xe641aa82551e6f 0x4d4189830d073e 0x3ac07e800f043e 0x219416482c51ea7))) (q (q (w 0x21f441d90b9039a 0x132c264909b1e0a 0x41344a984a316b6 0x632162c01b0d72) (w 0x3040074b5b9cbe 0xb16162885c9e0b 0xf0c22a82b70111 0x397c4908b5b0312)) (q (w 0x115617881f703fa 0x33c5adc35d2291 0x438c0e6896c9eff 0x3dfc43e888706d6) (w 0x7644354f7f819e 0x444c48e8c4b11ee 0x1cc457b491d836e 0x4226420884b15ef)))) (q (q (q (w 0x42464358c4b1161 0xb2485a812f2211 0x7dc0fe8b7910ea 0x44225bcc2f112c6) (w 0xb24841812f176a 0xd7c55d88750432 0x42e48488b7996f2 0x257a48ec91d2112)) (q (w 0x7f40078e370186 0xe3c164908106be 0x21ac4589105131e 0x2ed657b887492bf) (w 0x2bdc840cd511175 0x4422857c0230946 0x8648418e590182 0x42bc1a78abb1c6e))) (q (q (w 0x72c4af8bb515ee 0xb147bf834f923a 0x72c84490b912a6 0x24764a982c51efe) (w 0x445a4afc8ff0619 0x30c0d74bb5843e 0x14d45da800f0182 0xb2454b8bcb03ee)) (q (w 0x21944d881cd06d6 0x21f441d88872172 0x15dc4a98f7f123a 0x4514430491d858a) (w 0x1aa4270891d10a2 0xb16162857712a6 0xc0437e837f0d85 0x437c84c46c385fe))))) (q (q (q (q (w 0x211c06c87450f6e 0x119446e80410172 0x6c27586b90e02 0x2de2484c9090946) (w 0x247606790910396 0x2de676c91132111 0xb144a98909123a 0x19f430085d69213)) (q (w 0x432c747831f0da6 0x428218fc6b90e02 0x128c275870108ca 0x11943e5831f16e2) (w 0x151426584eb0e02 0x236c48888dd0a9a 0x180600d84a30d72 0x24243008953069d))) (q (q (w 0x24243008b79058a 0x258a1a7c2c512a6 0xc3446b821906aa 0x236c46e8371020e) (w 0x3b6443280cf162a 0x30c19b82548da7 0x2ed4186800f0432 0x2f2c0fb85351eaa)) (q (w 0xcde4d882c9152e 0x284c484c5351365 0x41c19b8369123b 0x1b4c300888711ba) (w 0xd3c41d8ed910ca 0x426219bc2c50036 0x1d1427587b7212e 0x23740878d47209a)))) (q (q (q (w 0xd3e76c84a30d72 0x2184369c731136d 0x34c06c834f10c3 0x20dc76c884f10a2) (w 0xd3c3008860869f 0x214441b8ed9109e 0x254c162833710ae 0x74422a42c58036)) (q (w 0xb1616280f306ba 0x41ea19bc06f1b9d 0x18f42f5434f823a 0x217416288828c03) (w 0x21861588920858b 0x2e824a9cd93079a 0x26de1b183531c6e 0x8f258ac73112a6))) (q (q (w 0x39725b8c21b00de 0x181c7d14b79a0ba 0x2e861bc8f2b0606 0x364e10a87931915) (w 0xc0c30382850086 0x373e25184ef1e56 0xf642658013083d 0x74c2b5834e9eab)) (q (w 0x3e4e1ec8f929eff 0x131c20d84392075 0x181c1428d92a0f7 0xde43838fbf08ca) (w 0x237425184eb0082 0x4d40074d938036 0x8bc1fa88aaa107 0x6c2bf8bb711fe))))))) (q (q (q (q (q (q (w 0x2b2447f891ca113 0x22aa48ecbb71342 0x13bc8118107045e 0x22c484d90890f26) (w 0x15fc25190531362 0x1e2c5d050898036 0xc0c06c80430e86 0x44485c8a9f17d6)) (q (w 0x2104844886b06f2 0x2a7e00d857f058a 0x2e8606980d90e9d 0x426c41c83f7210e) (w 0x421e00d84a309de 0x4bc844cbb7001d 0x33c2848d087026a 0x17542f485e5003a))) (q (q (w 0x3542678c843108a 0xfdc42288b51742 0x421c50e822f16ea 0x128c277909b2122) (w 0x15ac4b650878036 0x3cc4410509186d6 0x10e40b7842300ce 0x131c2e5818d086a)) (q (w 0x7342b5836b0856 0x128c0698ba121e2 0x20e42c285830aee 0x138429283f70036) (w 0x21d484684bd0d52 0x3cc625184ef1072 0x2476164891d1095 0x8bc84bc9b11185)))) (q (q (q (w 0x42864d888baa133 0x97c857c2590769 0x315421181f3028e 0x131c215877f0872) (w 0x43c48508ba10e7e 0x128c06980d907ee 0x247450e85850b06 0x247484682c50036)) (q (w 0x128c27790871e62 0x3e4c2654c55953e 0xf5c3c38cf09e63 0x421e00d88432136) (w 0x6c84380d91bfd 0x3154083822f143a 0x5b44aa508790e2 0x2e641aa818d05e2))) (q (q (w 0x244429f90d7839a 0x41c54f8577210e 0x1e6a54fc87118aa 0x1be433e83b10636) (w 0x24942ea878b0dfe 0x50485090972046 0x3cc408584e90946 0x2a7c48e810b021e)) (q (w 0x41c4388a1d045e 0x160c16284a318aa 0x373a3cdc01b0b0a 0x247600d83790b0a) (w 0x17f436b8f891b15 0x2a7e4218cf10bd6 0xd1436d825d1b15 0x196c3fe4c558d72))))) (q (q (q (q (w 0x33c61aa82ee8ffb 0x19f479682b904f2 0x7fc3fe85d7183e 0x742638a9f0bb6) (w 0x4442bf84a3003e 0x426c3a78787129e 0x247408a837917d2 0x1ae482687cb101e)) (q (w 0x1e6c62a85850b06 0x128c798801b058a 0xde45f485850b06 0xb1448e81150036) (w 0x10e420d4a9f8f36 0x128c7c9907a98ab 0x2fa42c285830afe 0x6c08a84e906f2))) (q (q (w 0x1e6c162891d153e 0xc4c1aa8f368f37 0x4d40e68b990a6a 0x2f741648bb5043e) (w 0x3e4a54fc8411072 0x2a7c846810b021e 0x16142c1857f0aee 0x6c25180cf0996)) (q (w 0x21147228842953f 0x2fa408a8f929b9f 0x132c54f8379123a 0xb14251879b019e) (w 0x1e6e00d85850b06 0x3c8c52883d70c89 0x41343e58803098a 0x2dc8444a9f8d72)))) (q (q (q (w 0x441a7800e9e47 0x21c474e8f2301be 0x14fc0e3813f0aee 0x160c2518a9f098e) (w 0x1e6c84d87650b0a 0x435a3b2c01b058a 0xf5c4389053024a 0x1d9448884cb0a7e)) (q (w 0x6c2bf85770946 0x424443a47658f36 0x58c0ac8521024a 0x138425e842300b6) (w 0x71c81d84390d52 0x13bc01c841e953f 0x131454f4f2387ee 0x6c2c285830afe))) (q (q (w 0x41c279bc7650f36 0x37c05c84ef171e 0xf441eb87a70eb6 0x1e6c09f85850b06) (w 0x3cdc263801f0eca 0x268206fc4a30036 0x1c740e98b991426 0xf5c0928a1d20a6)) (q (w 0x5647e5886e8e3b 0x3c2fb80750c6a 0xcdc0ff86211706 0x1c744358a8903a6) (w 0x37c26583cf0946 0x15fc2bb84a30eca 0x1e6c079879b0036 0x3d5478d84ca81bf)))))) (q (q (q (q (q (w 0xde45f484a31f26 0x13a408a82c50036 0x160c2c280df123a 0x323206fc01b058a) (w 0x45c1bd876b21be 0x10462e86b911b6 0x6c46e84a309d6 0x1d96144865e8e3b)) (q (w 0x1f742138f272186 0x1db43b884c7153e 0x10467d811707b2 0x2e438e84eb07ea) (w 0x6c2518f7d11ba 0x45e16280df027e 0x45c49889a31d8d 0x237427580410172))) (q (q (w 0x128c7be813f01be 0x151486a41178036 0x1b3a3b6c4a30d72 0x21aa367c159066e) (w 0x74c3674771a0a6 0x4fc0838cfb016e 0x16f23b8c0410ee2 0x103c3b885af124e)) (q (w 0x45c26583d907ae 0x13ac35484e1097a 0x37c46e81070946 0x3646a3411781e6) (w 0x413438e85450856 0x132c05c84c70d72 0x103e00d88dd0946 0x21ac43a81cd2121)))) (q (q (q (w 0x41c26580cf2132 0x8bc422471d8946 0x103c38e47719072 0x41c1fa8771023e) (w 0x128c7be84eb11ba 0x1f5c758411f8036 0x43c46a382c7081f 0x47c08583d907ae)) (q (w 0x41c62e83f50ee2 0x237425184eb0082 0x45c00d82c501be 0x47e0ff8dd6822f) (w 0xb1406f8d93022d 0x2d047a740df90ba 0x388a08bc6a51c8a 0x71c21c842300b6))) (q (q (w 0x3c8c26580cf2206 0x6c2c180df0946 0x1b4c46142c5827e 0x429c26542c79102) (w 0x219238ec0df0946 0xb144384771962a 0x74c58a42c58e3a 0x128c16284c68e3b)) (q (w 0x1e6e0678964858b 0xeba3eec26105c1 0x7d248ec7031f12 0xd0c17386db04c2) (w 0x14d45408254924f 0x13cc60681ae9263 0x2e64441838f1347 0x2c562798c0c953f))))) (q (q (q (q (w 0x6c35c8927153d 0x74c09284c501be 0x15fc81d83d707b2 0x160c21e842b0f0e) (w 0x15dc162801b0b0a 0x2e3e61483ae953f 0x2944107c5dd041d 0xd1c19f867d209a)) (q (w 0x1ae44f1891105b6 0x177606f801b0946 0x3a744648f7f001d 0x33c3cd807503a6) (w 0x17742bb81251222 0x160c2c282c5153e 0x1df43fe45dd8036 0x1c0c48e8257224a))) (q (q (w 0x21f41b885350686 0x244401b898f131a 0x201c72e80cf13d6 0x426c3d48793038e) (w 0x138425e86b9209a 0x16142c180df0d52 0x6c2bf85dd024a 0x160c21e903a8efb)) (q (w 0x1e6e00d857f0b0a 0x1e6c48880cf18ed 0x12f42ee81250efa 0x177616286a909c2) (w 0xf5c87882bf0ed9 0x17762ee88708edb 0xb6c19f820f0cf9 0x278c4888a511cb6)))) (q (q (q (w 0xb6e0e98770841f 0xe3c3b8cb991345 0x41c6ff883b039a 0xf5c3b6892709de) (w 0x41342c1857707b2 0x426c3c384a30d72 0x848af477d898a 0xd0c36d82e704c2)) (q (w 0xb142ee877c8ffb 0x1dc23bec01b01be 0xe3c0e5908d020e 0x1ff43be887d1082) (w 0x17742bf8577098a 0x426c3c380df0d72 0x160c10782c50036 0x1ae482682c50b0a))) (q (q (w 0x83e25180df0036 0x83e107879b0589 0x37c10790a71221 0xe7c6b4420f8bba) (w 0xb16406861f1682 0x437a107c20f10e1 0x131c06a80dd0e8a 0x1ff41c045dd8996)) (q (w 0x1f2c3c187b5063e 0x13142a290df0f52 0x177414486b9209a 0x13ac020894708ca) (w 0x374504431f8946 0x132472d90cb01aa 0x104144831f13c6 0x236c46e84eb128e)))))))) (q (q (q (q (q (q (q (w 0x37c00d84a30d72 0x884163431f841e 0x237469384ca8ee3 0x1df610780df0946) (w 0xd0415f879f1d9d 0xdec35f8e6119f6 0x10f425190c5219e 0xf5c1ec8c5d0082)) (q (w 0x1afc707479b87ea 0x1dc62d790cf0ee2 0xdec6a38c8b1e4d 0x10f4862879b219e) (w 0x6c7be83f507b2 0x83c46e84a309d6 0x1ed62d7879b81be 0x1dc21d6c3ad1675))) (q (q (w 0x128c275810707ea 0x83c00d88dd0f6a 0x8fa3b8c77d063e 0xb923fecf6d0412) (w 0x1e1c1a082bf03ea 0x1e6c7638e6119f6 0x237402084c501be 0x6c7be83d707b2)) (q (w 0x1e6e10784a309d6 0x3d82493c06f001d 0x74405b89a396a6 0xeb4083813f19f6) (w 0xf641fa85210f36 0xc7c35484e1097a 0x4fc3b8877d098a 0x128c275804107de)))) (q (q (q (w 0x1c1a020c20f11ba 0x2eb46e743ad9686 0xfbc1fa8a830a82 0xf5c25184eb1efa) (w 0x1dc4020843d07b2 0x10600d820f0efa 0x1df409f879b05b5 0xb6e18f804110ea)) (q (w 0x2dc0ee8d891ec1 0x150427590f121ba 0x41c432886b0a42 0x12f446e879b05b6) (w 0x83c35484a309c2 0x10443a877d0a7e 0xe0205bc13f063e 0x1edc33e8289057a))) (q (q (w 0x1afc79390c30fae 0x43c41fa8d470e8a 0x42c25183d907ae 0x10f400d87b5021e) (w 0x13ac46e831f0efa 0x37c02080b71072 0x43c216dc20f0946 0x13ac16d886b0a82)) (q (w 0x2dc41c88dd0216 0x83c251877d0082 0x83c7c288dc8083 0x10425184c91d4a) (w 0x15143b6404181be 0x3df435c904d0bba 0x97c0fa40b78946 0x1f5c7bd8f80841f))))) (q (q (q (q (w 0xdf43ca8e3d0cfa 0x1e2c3c982810dfa 0xfd4361830105fe 0x161415d84a309d2) (w 0x3e4c62a842a85b7 0x13bc7aa81130e9e 0x104251912d05b6 0x6c2c2858301be)) (q (w 0x3c9c1bf865e85b7 0xc7e408903b2186 0x197e5188fa30e0d 0x1e64053825b209d) (w 0x197c1bf837d050e 0x10e4221842300d2 0x1d4c3c581c3063e 0x1cfc3a187570ef2))) (q (q (w 0x132c06e912f0e8a 0xfd47be8d930576 0x44b4499801b016e 0x37c46e81130946) (w 0x1d3c20740a78082 0x29c1ec83d71f26 0xaec00d8f7d07ea 0x44c49984a3225a)) (q (w 0x29e02080df11ba 0x151c2a083210f9d 0x128c7be80a71d8e 0x10406f8ed90036) (w 0x16147c940a785b6 0x44b4263801b0b06 0x128c05384c901aa 0x24ca05bc0df0082)))) (q (q (q (w 0x131c26480b7218e 0x128c89682bb014e 0x6e02080df0036 0x1061c391291691) (w 0x49470540a783ba 0xd5429a8cea816f 0xb2434d82eb1592 0x258c29a88d681bf)) (q (w 0x2e641aa82f103ee 0x188a0e1cbb711fe 0x2682143c6371d36 0x11b4187821906aa) (w 0xb6e16488cf0d42 0x188a18fcd5f13b5 0x18e47444321967e 0x103e1d08e52870f))) (q (q (w 0x3f520e1c1cd0385 0x110e5c888d706aa 0x258c564890906a9 0x164421985690886) (w 0x2edc0e188ff0b36 0x2d020e1c2c9039a 0x11b61868443853a 0x1060e587330081)) (q (w 0xd2614482630691 0x44f2361ce6f1575 0x70c63b47538aee 0x1d5e27084bd024a) (w 0x6f43b6c5491535 0x1d5c42481c3115e 0x70e00d89b1119a 0xe7c29a83551dbd)))))) (q (q (q (q (q (w 0xb247a981c28eaf 0x87c47f83128387 0x1dc607580fd001e 0x233c35082c905b6) (w 0x420a0e1c01b0386 0x70c06f80eb01fa 0xb6c3ab8aea85b7 0x236447f41c38386)) (q (w 0xb2419142db86ba 0x3fac0fb838c8647 0x3c10f8313061a 0x236416d832301d6) (w 0xb2400d888506ba 0x1a6c3b880de85b7 0x37e0e182c905b6 0x21720e1c2c90d85))) (q (q (w 0x1c8449740df81be 0xc8e396852285b7 0x2032361cf9f0489 0xc3431b88f50886) (w 0x110e34d83130d1e 0x29523abc5490991 0x7ec56947718c6e 0x1df600d88c68ef3)) (q (w 0x1b7a22ac35d08a9 0x33c7f9479b8a7e 0x9545318be08f6b 0x24be0df8ab29213) (w 0x2302541c59b0865 0x11242e74a9f9746 0x167440a86ed1567 0x10ca5d6c6c50e46)))) (q (q (q (w 0x24a457b4be18b46 0x24da494c885115e 0x233c49586c517a2 0x176c46e85770afe) (w 0x2334494888506be 0x24de21d841a9253 0x2d62606c06d1821 0x192c12a4b5986d6)) (q (w 0x31de0ff8b589823 0x952646c28f0365 0x7a457b4cfb95a6 0x38d45bf8cfa9a4f) (w 0x90c123828d1426 0x35a681682f099f7 0x364e73583371e29 0x74c6af81d301e6))) (q (q (w 0x348c54e4dcf8a3e 0x77c0798d5f05da 0x2e8c45f4a9d8a3e 0x1acc34b81071baf) (w 0x3cc0ae81630476 0x443a6ffc51f03be 0x2a72707c1d3066e 0xbda54ec77d1bfe)) (q (w 0x199430942f78a92 0x288c45646138c6e 0xd544844dff8946 0x2a7654e8dfe9213) (w 0x34026ffc075124d 0x388e1aa82550596 0x2c7a54eca9d1191 0xce443585f50a92))))) (q (q (q (q (w 0x7fc6b78dcf1706 0x2c7e079886d0c72 0x1fc271acd5f1e29 0xcdc5c1800f00ea) (w 0x22a40e381ff0c42 0x17d271ec2f701e6 0x18e42fb8e6193e6 0x16ea74dc8a91cdf)) (q (w 0x1c7c4158577037e 0x3a76149828f055a 0x58c38b86ab048d 0x8f40c28299052a) (w 0x2dc40078075006a 0x21fc72483cf1d3a 0x1a2c1ae8339117a 0xbb434282cd0a92))) (q (q (w 0x39bc07982f106aa 0xbc45c183671d36 0x7fc45b418581e6 0x2c7c6e78e3d030a) (w 0x61654e877d01be 0xbc258fcaa70be9 0xa345b8c0f306aa 0x18846ff82470486)) (q (w 0x61445d863903fe 0x341a0c2c77d153a 0x12346a24a9d8a3e 0x1bb42248de29b9f) (w 0x37f445a4de3902a 0xa4c6df4dfd9e7e 0x874347861f050e 0x36fe1b58e231a02)))) (q (q (q (w 0x388e0f58f65117d 0x32ae31286531955 0x388e0c28e2316b1 0x36fe31b81f71b7d) (w 0x6145ac8e2309c2 0x3d944374e238efa 0x39be1b589629c7b 0x22dc3da8e23030a)) (q (w 0x2e0c37385f49c47 0x7fc67d4e9b85e2 0x3a763108dff19f7 0x6143be8e230c72) (w 0x17546ad88c8830b 0xbb415c88bf1ab7 0x2b0a711c4a30f6a 0x22d44218eb187ea))) (q (q (w 0x128c7118ecf90da 0x3e5a711c18501be 0x3b7e441884706f2 0x21c43da82ed0572) (w 0x2954399818501be 0x1ed63be8e230c6e 0x2f1e0888bc705d9 0x12c1aa8293093d)) (q (w 0x82c6fe82e9047e 0xbfc1818bdd0572 0x21fc0888379178e 0x1ccc3da886d1086) (w 0x388c2fe863714aa 0x1ed60c2877d01be 0x128c4268eb11189 0x1a2c8518b38978f))))))) (q (q (q (q (q (q (w 0x128c5f782f105da 0x21c45e3872707ae 0x18dc74488ca978f 0x3cfa5e3cbc717df) (w 0x388e0888dfd96ea 0x21b445e88431d12 0x37c25187b5178e 0x3b4a3dac1850efa)) (q (w 0x288c4554bc78a92 0x211c0888b751d63 0x3b4e43888c90946 0x3b4c4368e231085) (w 0x1ed429186b30c6e 0x37c25184e1097a 0x3b3a3dac1850efa 0xbb40678ff30946))) (q (q (w 0x37c3da86850d2e 0x21123dac1850efa 0x4446eb4e239eca 0x3b7a78ace231d9f) (w 0x295439983d7132a 0x6143be8f150c6e 0x3b7c5f78f149dbf 0x37c43881850efa)) (q (w 0x3d1a5f7c7b503d6 0xbac1aa8279170a 0x128c18182ff0572 0x43c45614edf8222) (w 0xde45ba8ede9e2b 0x3640e6845510fe 0x44425180cf01a6 0x2fac78a84ca88ab)))) (q (q (q (w 0x21fc1bc89590b06 0x3cfc45a8a550e66 0x128c22a8b750946 0x37f474444558222) (w 0x210c0888455117a 0x128c5f7886d1176 0x11560c2877d01be 0xd7444083791dbd)) (q (w 0x33c06980d912c6 0x4445d18f670996 0x7ac2518e3d1c46 0x3b4a52ac3d70d2e) (w 0x37c52a86b30c6e 0x115429187b50efa 0x22dc0c284bd09c2 0x33c1b58b4a88ab))) (q (q (w 0xf5c251872d0996 0x21bc31b8f408f6b 0x384443b857f11a6 0x12f43da852310d6) (w 0x1df252ac4a309c2 0x1a5c6f847b58f6a 0x2fbe0888e689697 0x37c64558845118a)) (q (w 0x2d2c6f883f51495 0x29543da85231c22 0x37c25184e1097a 0x1ed622a81850efa) (w 0x444396877121b1 0x3c2445e4a4b8946 0x148c4548e111696 0x21b442181111496))))) (q (q (q (q (w 0x138425e84550f6a 0x11560c2877d01be 0x47c3f88aab0be9 0x47e0ff86390bb2) (w 0x17d43dac27313e5 0x18e45c182f10bee 0xc455349f383fe 0x3a018c5f70bea)) (q (w 0x160c7c98a4b806e 0x132c6a980eb0b0a 0x22041bc895917d6 0x128c43788c3118a) (w 0x2b0c4384a55819e 0x128c4238a5507ea 0x1a0434786af0e66 0x18e41c389f30062))) (q (q (w 0x27ce25e811f03fe 0x1a04342803105d9 0x148c39689f294ab 0x7fc52a86b30d5e) (w 0x138425e84550c72 0x37e0c2877d01be 0xbac17882cb12a9 0x303222ac355030b)) (q (w 0x37c42e49558566 0x15642b4843293e7 0x2aae63484c6954f 0x213a606c36510a1) (w 0x19a438f4c6997de 0x289c21985ab1aa7 0x282a6f8c6850d22 0xa745194a0b87d6)))) (q (q (q (w 0x388e0dc88fc9bfb 0x1ac271ec56b1b6d 0x3a2634d88ad0a3e 0x18e40ff8a550d5d) (w 0x3b7e33184329da7 0xc25f0c5ab17c1 0x22d26b7cd6f16fe 0xf721c3c8c5070e)) (q (w 0x192c49043dd8aae 0x7644db86ef078e 0x132c16e85e89e13 0xdec5c74f158cfa) (w 0xd0c55a8a16971f 0x3cde4f980db1e37 0x394007806f1a41 0x147c0e38d5f1b26))) (q (q (w 0x364e02f814a9a43 0x406c4234f41821e 0x3d4e69089f30686 0x211c7aac8e910e1) (w 0x39ac0728dfe9ecb 0x3dee0ef851f02c2 0x110a7bec657093d 0x128c8404f7f8442)) (q (w 0x34844258f8181b6 0x3d4e4f9877d1ea6 0x3e064258f8113e5 0x357c7358d2313b1) (w 0x33c673851f03be 0x3d4c45b49d985ae 0x285c1e78d1499cf 0x1cda68ac343200a)))))) (q (q (q (q (q (w 0x102a735c3a90dee 0x3e6c02a8f538cc6 0x13840838a9f1c8a 0x6cc733871e9f0b) (w 0xe8c2ce81cd1f2f 0x1a8454f88330d16 0x3e6c387830c9067 0x3e144198a9f8442)) (q (w 0x6c6738e6b119e 0x17142e0834e9067 0x39ae0e6815d0d9e 0x230431a8a190485) (w 0x27cc15d801b1746 0x212448d80750402 0xd0c00d82e301b6 0x3e1608389f30576))) (q (q (w 0x33c06d8e6b1091 0xd0c15d8f8505c6 0x1fb2735c01b13e6 0x10923f6c5890e8a) (w 0xde46f481150226 0x21ca7c2c2bb0686 0x2334419801b1cd6 0xa1a419cce70036)) (q (w 0x1a6c2ec8e6b8442 0x138409a8f911f47 0xafc33e4f91820e 0x10ac00780110e9e) (w 0xfdc869812f026a 0x1ae42ed84ef07e2 0x15142a684a3020e 0x147c7c889f3156e)))) (q (q (q (w 0x3e4631c84a31c12 0x147c71ac1231c69 0x3dc432a4fd5839a 0xc42fb85f5089e) (w 0xb9c43781eb0bb2 0x39f455b853f16ea 0x12f40e68fd51072 0xd0c31c82d70946)) (q (w 0x27cc7c88de9020e 0x17641c34f91820e 0xb9c0f58b750bea 0x176c2518f370c7a) (w 0x27cc06d83430c72 0x18e4704851f109a 0x147c5ab4387820e 0x36c5d1884d118a))) (q (q (w 0xe1c43b82bb05c6 0x41c4f983431f22 0x3cde0108bd4870f 0x3e327c8c6b91a29) (w 0x3e440fd8f8d8a6a 0x3e4642389f30c72 0x24c40fd8ab51a29 0x3e4442680db1732)) (q (w 0x38242e485c10a3e 0x27cc1a186390e4e 0x3940788f60956b 0x3d861a1881a9a2b) (w 0x27cc1a18f7b1ec9 0x1c9c6738387156a 0x39221c3c8c91066 0xe1c89d483387ae))))) (q (q (q (q (w 0x20ce1a18832956b 0xfdc89c4ce793e6 0xaec58980d509de 0x41c2a48ce710da) (w 0x3dee25189f30686 0x3e461c38125115a 0x386c186870f11e9 0x24bc41550238442)) (q (w 0x339c58980cf1b32 0x22b42a489f30686 0x406a7c8c3871f22 0x21aa816c9f30686) (w 0x40b4420505391d2 0x40b67c883871152 0x40b47f18ce71085 0x3a7c8c9f31f22))) (q (q (w 0x34bc4614b3f967e 0x23442bf81251efe 0x2ad47c883871162 0x41c631b9022a05b) (w 0x2ad47c88aaf2059 0x391c7b48ec6a05b 0xf5c5c284cb1ed3 0x28844f988750946)) (q (w 0xe1c458902d0946 0x3e447c08f911176 0x12f409285229f03 0x3e4631c8e0909c2) (w 0x283a56acad50bf5 0x17d4007844f00ea 0x3bd434782d10bee 0x2a5487781fb1282)))) (q (q (q (w 0x2ad47c08f910c72 0x138425e8523070e 0x2ad47c086391c12 0xe1c4564a0f870e) (w 0x90c146822c9deb 0x8040074f91848e 0x40b6091811d1f22 0x17643a882011235)) (q (w 0x1acc0a9902d0ea3 0x18e41c38a950d2a 0x2a565078ab51f02 0xaec2a483fd2271) (w 0x2cba816c9f301aa 0xfbc81688451432 0x20e415d8b1309de 0x176c55a84a3152a))) (q (q (w 0x152450783431f02 0x41c4f98ef51fc6 0x40b653d8876952b 0x36ec6cc892f1069) (w 0xd0c8168b13019e 0x12ec761507b8a92 0x6bc064816f02d6 0x1c34384870f038e)) (q (w 0x20b2761cd430e13 0x45489c5087925e 0x2c4c06a82bb1746 0x421c2a489f30686) (w 0xd0c58980cf1b32 0x44e2844c54913e6 0xaec1a185db170a 0x21c47619088a123))))))))) (q (q (q (q (q (q (q (q (w 0xb5c27084bd20f6 0x4242761c9f30bb6 0x3b0c41c8b1301aa 0x3bd42a48fe3152a) (w 0x27cc2518343141e 0x230a54acf81156a 0x1acc0a98fcb0ea2 0x41c73488d10d2a)) (q (w 0x1ce23a8c6390946 0x138425e8d430e12 0x3e043a883a905ae 0xe1c4588a0f156a) (w 0x2ac2384ca9513e6 0x22c438488c31a5a 0x1c2655a8a95070e 0x212c3a8c1bd1c55))) (q (q (w 0x22c450788750e12 0xe1e1c389f3152a 0x26cc15884f30785 0xe3c0e887099f1a) (w 0x390c0ce818c941f 0x2a560898f30833b 0x13615883bd0099 0x2ad63be8fd51159)) (q (w 0x1d403789e902b9 0x24d628f893503a6 0x22b22eecf930bb9 0xe1c3be8ab5126a) (w 0x4f40048104926b 0x397c0c7413d8182 0x2cea1dec2b1077a 0x13845d188811f46)))) (q (q (q (w 0x2e8c4404ab58946 0x4d455a4e2b8c6e 0x176c59d4ab5820e 0x64a721c0db0946) (w 0xce40f585f51baa 0x17644748aa50b8a 0x2204721887f16ae 0x2ad409e88651746)) (q (w 0x138425e81cd1c56 0x41c41d80db05ae 0x4f6399838713e6 0x17162a6854512e9) (w 0x4f649a813d0ef9 0x22aa55ac6390d65 0x22b25abc8a916ae 0x1784265413d827a))) (q (q (w 0x7d401084ca8bc3 0x3cc2715c7490efe 0x220a761c10b021e 0x3bd61c3877d0e66) (w 0x2d5a384c38f0e11 0x12f45d18ff50a46 0x44400d88af09c2 0x72c384886b1082)) (q (w 0x4f477a88af10fa 0xe1c4f9801b126a 0x14840e88e34827b 0x21242d784e1097a) (w 0x6c09e8387110a 0xc041408c18926b 0x128c752893496af 0x27cc09e88cd0a92))))) (q (q (q (q (w 0x2c2c72e49358036 0x128c27084bd03a2 0x233444285490b5e 0x21241c38935027a) (w 0x152475249358036 0x4f449a84a3119a 0x191249ac01b13e6 0x15e42ee4b0b98b6)) (q (w 0x220a2eec4a30afa 0x4945074c5b870e 0x283e49a8c5b108e 0x3a9643882f71195) (w 0x3a922eec1150bb9 0x316c394813d141e 0x15fc82e4a0f926a 0x232277ac92b1d4b))) (q (q (w 0x2b8477a4a0f941e 0x6c1c389f3141e 0x72c3844ef5827a 0x24d462d8ef50e13) (w 0x24d476c8874926b 0x283c570892b0afe 0x4f41c389f30036 0x38dc1dc8ea0827b)) (q (w 0x24d61ce8a80870f 0x283e877824f1a09 0x45c540c39f062d 0xd444a94c5b8442) (w 0xd460f48a711c6e 0x341609a869b1cd5 0x342a735c4a31675 0x18e476b4d0b87de)))) (q (q (q (w 0x348669088469d43 0x406c45b4ef58efa 0x1df475089f30686 0x3a8459d8ef5027a) (w 0x36c3be813d0946 0x36da7c0c9f31dea 0x3fd44f94db78b3a 0x3e8e0b7818a9f1b)) (q (w 0x3d564f983431ea9 0x27cc7c08ef51c86 0xc041408e2a9c87 0xcfc1a38aa51f32) (w 0xaec0888e4311d2 0x128c7c08f5510ca 0x38ae4f98ef501b6 0x390e2518ea12101))) (q (q (w 0x3e647aac3ab11ed 0x221c721887511d2 0x27cc77a80db1c56 0x22b2715c77d027a) (w 0x283a721c8cb14f6 0x390c7588ba3020e 0x1dc44f984a3108e 0x234a721c77d027a)) (q (w 0x22f43b888b50ea6 0x390c454884314f6 0x1df475089f30946 0x288c43f4753827a) (w 0x38ac251875310fa 0x1d4e09e877d1d42 0x27cc7f18f8d1151 0x390e09e877d1d42)))))) (q (q (q (q (q (w 0x36c7218ea11cd5 0x1df409e89f30ea6 0x339c45647539c56 0x1a547c288b299cf) (w 0x22a443586390d5e 0x39ae31c86ae9c87 0x3ac6816886d0d2a 0x128c4628fcb20f5)) (q (w 0x3dea77ac9f31b76 0x3bd434a90891cd6 0x1ab277ac77d027a 0x148c42686390d2a) (w 0x138425e8ef51086 0x339c7218eb11b76 0x1dc44f9813d0efa 0x414a673c13d0efa))) (q (q (w 0x27cc1a18ce71fc6 0x21f2673c7531c56 0x2f1e6738e2b178e 0x1abc34a82f71111) (w 0x4f400d8bc71286 0x21f43a988650efa 0x1d4e4648e2b19ce 0x2f1e02080a71081)) (q (w 0x2112673d12914e1 0x44d21a8c8ab06a2 0x1dc41a84e2b89e6 0x7a46b9816086a3) (w 0x3d444264e438a3e 0x20e415d84a31ab6 0xfd41eb8bc71c86 0x22b41a88ba3020e)))) (q (q (q (w 0x1df43a9813d13e6 0x2f1e31b88be86a3 0xd426adc1dd1c55 0xf2a1a8c4a31446) (w 0x288e6ad83950556 0xa1a6adcf6d0411 0x3fd41a842878d2e 0x18e445b435193e6)) (q (w 0x211c6d488ac9c57 0x1df43a983511c56 0x390e31c86b49b53 0x21c2053c0a710d9) (w 0x1ad429180a71d42 0x138425e82f71c56 0x1df43a9813d0b5e 0x34fa053cda906a2))) (q (q (w 0x34fe25188d30aee 0x1a5469f8f3f0d5d 0xd440538753117a 0x2e8a69fc13d0efa) (w 0x234c26480d50bba 0x18e43578f571ece 0x4f44f984a31a7e 0x29c6d485490efa)) (q (w 0xbfc19c8a7e814f 0x177615d811111d2 0x106454804110da 0x3a842eec5dd10e1) (w 0x1df43a9813d0082 0x1064f980a706a2 0xce41b881b7078d 0x44447482ff11ee))))) (q (q (q (q (w 0x1d5c020413d8576 0x27cc25180a701b6 0x77451140419192 0xa0412f8c18814f) (w 0x3e644748aa50602 0x1d4e1fe8ef686a3 0x32ca3abc3ef1ef9 0xb447b14a23837e)) (q (w 0x29fe09281c71282 0x77472e8fb913d1 0x157c04483bc9967 0x258424085ad085e) (w 0xadc1dc804d1cbe 0x3ee41b2910b0562 0x37a44f9404d83ba 0x10ac62a84c6877b))) (q (q (w 0x4542748e471f26 0x160c2c284a3077a 0xf4481d43bd81aa 0x197a2d6c4cb0992) (w 0x197e3a1878b06f2 0x2374089811501ba 0x34fe25188d313e6 0x128c7c98f69098d)) (q (w 0x2e1406a85790afa 0x2a526d4c9f30946 0xd040fa4a95822a 0x952715c2e305ca) (w 0x397e1598e5d855a 0x24ac398857f115d 0x1d52495c6d1110a 0x1d2c8254eb18f02)))) (q (q (q (w 0x316e3528c5a9deb 0x446277bc2b715b5 0xe945784f6986e6 0x453a7bdc69d0cca) (w 0x254c1b183531242 0x15ac778436383a2 0x3bc6155899892a7 0x283a4eec9dd06ca)) (q (w 0x149471e4a0f824a 0x3e0629285d29efb 0x4fc27084bd1dc5 0x303c45781d90aee) (w 0x1eba607c0db0946 0x72c5e14ee384be 0x2f0c36281949f0b 0x10439688ac832b))) (q (q (w 0x192c56a4f8d8efa 0x2ac256ac63903f6 0x3e34020857f0da2 0x4446b14fcb8efa) (w 0x40b624984209fab 0x13aa829cfcb11b9 0x21c47bf88bf16e6 0x36127bfc4a309c2)) (q (w 0x41ee03b891b01e2 0x1043be87211efd 0x3dfe82981071f96 0x42066cc8a23105d) (w 0x44c2518cc10cbd 0x3e347e59053022a 0x132c4f980dd1efe 0xf6432f50898946))))))) (q (q (q (q (q (q (w 0x3e342518cc12112 0x414c08981151f96 0x1cbc44189f31efe 0x1df455880410efa) (w 0x211a32fc0410da2 0xef44384e899d12 0x36c2bf865f1d12 0x22aa1dec77d13e6)) (q (w 0x34363b8886f1a1a 0x343668687711089 0x1042518d3f11a6 0x27cc06d865f0efa) (w 0x34b445f43bd877a 0x34fe32f877d0ee2 0x18dc35643bd877a 0x160c54a8de89eff))) (q (q (w 0xef44f984a30b0a 0x197c3be8e8910e2 0x3e3676b8870952b 0x197c3be8bc7978e) (w 0x3f2c7618ba29f97 0x160c2c283bd0946 0x27cc54a8deb152a 0xf5c3a787d6952b)) (q (w 0x1afc265867d07b2 0x3cc41f889329d87 0x4541de84a31d86 0x27cc15d88dd0226) (w 0x197c74488711a5e 0x2f1a1deca950efa 0x2a541de88d31db2 0x34fc32f877d0946)))) (q (q (q (w 0x3c5435b8aaa877b 0x24ce25183d70baa 0x276675089d91151 0x39f443586951539) (w 0x343449989d910ee 0x39c442149d985ae 0x2a5675088bd1152 0x21dc4358e711071)) (q (w 0x128c4ec8d51152a 0x231479a88aa93b3 0xf747294a958ee2 0x1b145ec8663220e) (w 0x21dc4358f5b10de 0x254a555cf670da2 0x433475088771b1a 0x128c2bb8d5121e6))) (q (q (w 0x197c1de89d901b6 0x27664f980410efa 0x21dc435859d1555 0x128c4ec88d3152a) (w 0xef432f80410efa 0x211450788c493b3 0x1dc44374a958ee2 0x148c3584a95952a)) (q (w 0x12f47b38a95027e 0x22f254ac5af09c2 0x148c4998ea1141e 0x138425e869b0d62) (w 0x21b2507ca950b5e 0x21dc34a8e6b1266 0x27cc4ec8a95141e 0xef432f80410efa))))) (q (q (q (q (w 0x283e51986f093b3 0x2a564598a9d1099 0x22aa4a9c9531761 0x254a555ce710ee2) (w 0x394a4a9cbb11b1a 0x2f643fb91070aae 0x2114420859d0d8a 0x1fde7b38a951556)) (q (w 0x1ad431c856b1bc5 0x213454a851f0cfe 0x39ac4544a959166 0x254c555c6951ce2) (w 0x2eca4a9c2d71266 0x210c6c6859d15aa 0x24cc4a98aab1082 0x128c3fb8a950d2a))) (q (q (w 0x254e3b888c48fef 0x2a561eb8a331959 0x115c0c5819914bd 0x71c19b86ed102a) (w 0x421c24c80b094bf 0x297c29f8573030e 0x2bc42d5829f0526 0x93c1d28cab1a92)) (q (w 0x16bc3b881c7152a 0x3dfa0c3c5db0d8a 0x26d252fc8450a46 0x12f452f81871e7e) (w 0x3cfa0c3c0cf0b5e 0x254c0c389b51fe6 0x197c1de87f71ece 0x13844f980410efa)))) (q (q (q (w 0x128c6d488d2830f 0x197c4ec81870fee 0xef44f980410efa 0x1fde1de88ca830f) (w 0x13244a9c98705c5 0x276415d84a3030e 0x1fdc36289f30cbe 0x32406541878082)) (q (w 0x1a1c81b85f68197 0x18e455286f103d6 0x3fd447488bd0672 0x1d4445980db0ad6) (w 0x1a548068bd88ea3 0x61c76c85770ea2 0x1044f983bd13b2 0x25ea020c65f0efa))) (q (q (w 0xd8c43f41878a46 0x1a541b18888877b 0x24cc1de47519cd6 0x27cc32f8d2d0ea2) (w 0xef41b18880877b 0x21321dec65f0ee2 0x211429189c91982 0x138425e83bd1076)) (q (w 0x16bc32f87710946 0x39ac33f8f08877b 0x21144f989331086 0x20ec420865f0ee2) (w 0x18e46f14751877a 0x2a7428f867f0d6a 0xef41b1887d21c6 0xf1a1dec7510cbe)))))) (q (q (q (q (q (w 0x72c3a8ca7110c2 0x23da430c3650fef 0x36c76c89110b66 0x38444bd8876930f) (w 0x12f44c38d2d0a46 0x25ee2d7813f09c2 0x25ec3b888611101 0x7644db875092f7)) (q (w 0x36c32f813c930f 0x2744735413d93e6 0x23a443f853f0672 0x36c09e89331222) (w 0x4f64f9865f077a 0xce43a8c1d90ea1 0x4f444088ab11d2 0x1dc44f983bd12f6))) (q (q (w 0x61c435413d8cbe 0x25ec09e8987030f 0x197c1de813f13e6 0x250a4dbc4bd09c2) (w 0x26dc4328ed71266 0x197c4f9813d0d52 0x1b44163886e9267 0x138409f81870ee2)) (q (w 0x25ec09e8933097a 0x4f64f9865f077a 0x26620c3cfc50429 0xd945b442c7851e) (w 0x197e2468422877b 0x199c23f8483074d 0xa7c4fa8b2e9267 0x250e3378299053a)))) (q (q (q (w 0x2f624bdcd810715 0x26de362871708fe 0x17ca499c9331285 0x5ac3258ad318e6) (w 0x120c23f896b1262 0x4942ec86330cce 0x102c14c8b2e9287 0x34ea4a1c9430cde)) (q (w 0x4944a1822b08da 0x250e060831288db 0x2726397835f17a1 0x19b24e8c2990619) (w 0x18a456749d98532 0x148a4f9c883027a 0x1ad42d784e1097a 0x4f431483630e5e))) (q (q (w 0x147c4564a5f8e5e 0x18a452f86b5108e 0x3d9a52fc72f027a 0x1a6c34b886f17de) (w 0x2a541de88aa952b 0x297c4f986970cfe 0x177209ec13d0c5a 0x27cc52f872f0d36)) (q (w 0x17764e48858877b 0x177442e835f12e1 0x27cc09e83bd0d0a 0xef63be813d9106) (w 0x177609e83631091 0x41740b0806f1965 0x1cc4495852103a2 0x212427084bd0bba))))) (q (q (q (q (w 0x199430f45dd827a 0x38dc550823e90b3 0x176474b81ff0ef2 0x25c61b188469257) (w 0x2de2026c1230099 0x272627084bd01ca 0x2724007806f0099 0x4f427081dd1abe)) (q (w 0x1cc4456857f0e4a 0x148442386d118c2 0x17744b887311e16 0x138425e83bd0c52) (w 0xa4c5a3404d827a 0x23742bf8c0e877b 0x44449445dd8222 0xe3471c47258da2))) (q (q (w 0x24a616482211d8a 0x21ca329c6530de5 0x3b141c649719f0a 0x26cc0db8a869393) (w 0x3bc41e449f39786 0x2a9410788e894bf 0x2a7606d90b8952b 0x3a4415d811106a1)) (q (w 0xd4602685770da2 0x213a4f9c38d13e5 0x8845a74aab8da6 0x15fc5d84acf871e) (w 0x2b5609f90b91db2 0x25c4026813d0bb9 0x27ca2eec13d10be 0x21c42ec81170ef2)))) (q (q (q (w 0x18a437b8e4d1e16 0x217406d8a9d0036 0x231a2eec04d0bba 0x199c361485f827a) (w 0x45c7cd8221077a 0x18a42ec8871101a 0x6c7268f0b15aa 0x13842ee873110be)) (q (w 0x35ba1dec6f7009a 0x1c9402645dd83fe 0xd7c31485dd1172 0x4f43be84bd077a) (w 0x1b0c49488728d87 0x177445c862d1182 0xd7c25e877d0c52 0x22da09ec13d077a))) (q (q (w 0xd7c25e86c38bba 0x4f400d86290c62 0xd4476c413d877a 0x4f442f801b0c5e) (w 0x6544654351809a 0x4f4630835110e2 0x8647fb413d8da2 0x38dc474887105ce)) (q (w 0x4f419c83531756 0x18a4026885d01b6 0x1b0a026c85f0036 0x18c4314804d06be) (w 0x13625e885f0036 0x1a7412a8aa110b1 0x6563178880827b 0x1bc2026c04d1105)))))))) (q (q (q (q (q (q (w 0x1a947a643518abe 0x1b0e75b8254877b 0x2d0a392c20b0ead 0x1df6382870106ea) (w 0x62242cc39d11e1 0x19b4578485f84ea 0x24a629a87be91e3 0x41d24b8c48b0b79)) (q (w 0x1b2460849f38e96 0x192c29a86c2953b 0x15cc37646c38de6 0x24cc6a14ad58c92) (w 0x2bc622488149267 0x28cc3788a9d0de9 0x23c64db88f0953b 0x1bb2597c9b70b1d))) (q (q (w 0x193c37a4af195e2 0x2a025b4ca3304aa 0x40bc5694a81844e 0x71c2364ad38c96) (w 0x11b4752893288db 0x1341d484e1038e 0x2a72236c8ad1a86 0x19945a349338ad6)) (q (w 0x2f1e49a825496f3 0xe8c092908515fd 0x1166040845897a3 0x2fbe2ec8ad31251) (w 0x2a02565c0f11595 0xa7c7d24a818d4a 0x3bf204cc09d0132 0xb2473a4c0f8b3e)))) (q (q (q (w 0x32b634c8f5c9823 0x39b2182c5110609 0x1b548734cb38592 0x34b63958f209a1b) (w 0x30ca697c1cd2039 0x1a847c74c3384ba 0x34fe2878faa9a77 0x3fa265cc6a31971)) (q (w 0x1a9c7e14d498d4e 0x35be2cb8e929abf 0x262495c6351255 0x71c1384099852e) (w 0x28be1068a2e84e3 0x2c526c0c68b2165 0xdac4b64b158396 0x1bae00286ea92db))) (q (q (w 0x37c26c6c37d1909 0x72c0ce4da98d16 0x37c60e4907a833b 0x3342736c36b12f9) (w 0x13742f88d610012 0xbac34586f30d22 0xdac08082f10ae2 0x35866ae83ec8be3)) (q (w 0x135c22786b50bda 0x158c37685190d06 0x17b63968b2d0cfe 0x3ba26becd7d1d91) (w 0x7244aa4e758c5a 0x35be28a8d6e92ab 0x261a1a7c0e5069d 0xe946d449878e62))))) (q (q (q (q (w 0x1b0e51986c29b53 0x394a6c2c1c91b09 0x258a5eccbd9220e 0x10273ec36b01e6) (w 0x232c4da80418c52 0x6e46c74e89809a 0x3a4e70488709d23 0x3a4c291872d1f19)) (q (w 0x3a4e09f84e1097a 0x216a20cc4190995 0x215c3968edd0ee2 0x3a4c1798deb18d2) (w 0x22fa42bc04d0082 0x11b637b88b708da 0x11b41fa8ae31159 0x3a2442b88471fe6))) (q (q (w 0x1cb448b884688db 0x104744885708da 0x554191446d809a 0x3b4c52a8e9b0d66) (w 0x22da191ccfb03fe 0x12f427083231fe6 0x3642191c04d0082 0x215e39686af0cfe)) (q (w 0x32a191c32308d9 0x155c6f140cb82de 0x1a94162446d8d8e 0x1a2c18b42c58442) (w 0xc8c4634c698cfe 0x192471085f28647 0x14d45c589309b23 0x254660389509717)))) (q (q (q (w 0x301e2d583a51aa5 0x173a038c07102b5 0x32341d34d53892a 0x32368998322874f) (w 0x15fc73481072101 0xc8c067804d115a 0x245a6f1cc8d1d12 0x1346f1872d0082)) (q (w 0x39bc3594917991a 0x12f42918323019e 0x37a191c91709c2 0x245c16b83230c52) (w 0x2d6473e8dbe81bf 0x245c06f84e1117e 0x26d446584a31982 0x215c0268041115a))) (q (q (w 0x1060268041122e 0x231a06fca130309 0x3d1c52940418082 0x3efc39287068647) (w 0x291a42bc57f143e 0x215a372c53f0dca 0x1a3c188491786f2 0x1e443df4a478d02)) (q (w 0x2d1c311829d07de 0x6c31486a5044e 0x18ac46247918bb2 0xdc43834c8d917a) (w 0x127c3478657062e 0x13b41f781070c46 0x287e2bf86a5143e 0x9c26dfc1071c35)))))) (q (q (q (q (q (w 0x4945234de3819e 0x210c31588449cd3 0x39f634386f09cdf 0x38e434782cf0279) (w 0x6a744c2210736 0x45a749c0411e16 0x3a2408b4e97853a 0x1de400d86290f22)) (q (w 0x10400d86290bb2 0x10400d8e4d1d26 0x1e464b48870822f 0x1e4441b90b9109d) (w 0x25341e787ff03d6 0x213e74981172266 0x213c744ce4d0035 0x7ac3c8484f8082))) (q (q (w 0x1e464a683cf0ffe 0x3a6e08b885d1d26 0x1b942af89b70865 0xe741ac818d1b22) (w 0x1a7409e81c70196 0x17643bc84bd1196 0x92419d8f768197 0x359c35b80ca8abf)) (q (w 0x21c448b912f0fae 0x6c31484a309c2 0x13408b8e930bb6 0x33c2fe884f0082) (w 0x393442e88ad1d36 0x1e42065c0410036 0x232a372ce93022e 0x94c13c813d0646)))) (q (q (q (w 0x44b42b581df046a 0x32c25188712266 0x6c31487790bfa 0x13474985d9022e) (w 0x37406a80cf0082 0x6c726885d0dca 0x40dc3ae40cb8082 0x393408bce930196)) (q (w 0x2422191c0410036 0x245c465813d04a6 0x13425188ad10e2 0x1de419180cf143a) (w 0x10400d86290bb2 0x1047448e930196 0x33c50e88708647 0x232c15c8de68dcb))) (q (q (w 0xfbc1b5846b05de 0x128c42381111586 0x1b94067804d03fe 0x45c1918e930196) (w 0x10400d86291d3a 0x6c72680cb1d26 0xafc17240418082 0x32e25989a8809b)) (q (w 0x427c17381f10ff5 0xc8e08784ec822f 0x3902235d04b0761 0x17c08b46e58e5a) (w 0x125624a85ca8f23 0x213e07684b31339 0x137a48bc5711af5 0xabc4cc4d7b805e))))) (q (q (q (w 0x204c4864d918792 0x3ad42de48138d8a 0x1ec07f81929d27 0x66c79980ac9d37) (w 0x3a760c5819b82de 0x166c750c0950365 0x26b474d800e9d4b 0x6cc23980b29d6b)) (q (w 0xf8c2fc4eb7812a 0xb1c1e64ec38c92 0x18dc75342c7878e 0xf3602084e1112a) (w 0x110a753c6371dad 0x36fa764c22120e2 0x358c4424dbf8d16 0x36fe3788dbf1d4e))) (q (q (w 0x8fc7b6826f0411 0x3b4c13485349da7 0x1a3c2ec86f3061e 0x18dc7648d050d0e) (w 0x3b4e11086a509c2 0x2f8438f8a271dbd 0x1cea5f0c64f0e76 0x7c445c8ec31b52)) (q (w 0x95413c90750e96 0xb9417181eb17c2 0x1a3c34882cf0de6 0x1a9418b8c690572) (w 0xbe1910a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(13,66527433515093),(17,125906699346101),(24,8560320698774942154901),(32,16979255381),(38,29139474219027),(39,113260906021007),(41,9076770979996205637767),(44,891808943554232455),(46,144128933447737351),(56,65287897906426778783719557),(76,9076838540038198648975),(82,1031448572636569767),(83,140754602696857),(84,9187550532977523703905),(91,1013428675696337044),(94,155037179535383),(100,100067639189659),(101,959364587232329875),(111,139100369043604),(113,3099287203109908037636),(139,30527775292244086690578438),(141,3173083187703512612868),(143,9298280536465791942837),(158,9408884439714182414508),(168,79171347513376),(185,1126021967399051411),(186,9224227824150620029075),(191,549712177088217122676359151752),(194,103366241140884),(195,30829859164184106292781062),(202,1035933475532513344),(204,1004423673317326988),(205,68007981009567443235995784),(206,990898033511293076),(207,563003285842878496),(225,1107991623890297013),(257,12148121733),(263,1315106070867517444),(267,7674633752568625463432),(274,855784546259615879),(279,127005875413142),(282,9335043388884110278804),(294,220455974060076),(296,192970331111500),(312,8191345245317726650516),(321,30239925592079),(323,9187519004480455884934),(333,84023517582450822507331602),(339,292766964148076561),(346,106115355779217),(354,628943666177924525768559558806),(355,9445872497404247769248),(362,633902377916805766566206816407),(365,1148557009912299708),(379,4686035998007800537143),(386,999917329071923353),(390,104465886920854),(394,382835107532316694),(399,972878135564640407),(400,609136625549358419929361334407),(401,423386199231766535),(406,4649007398023202455628),(407,1324114369768120326),(409,136904768676053),(410,1108009767241474203),(411,87971199090823),(420,33551713172779043142451252),(422,4575067281746565644332),(423,999920074293977235),(424,1153060609606770876),(426,12685058222),(433,140754468479129),(439,9298023808193998979227),(450,14757962747159199006766),(451,9482734445510197125286),(453,140200686117036),(454,106115691372716),(461,140200551833772),(467,628940642424331268322118254734),(470,314467903286734918135088365612),(475,100617327526020),(478,8781695141205171814550),(479,33551491892913852274630695),(482,3136266277794537988117),(486,626467483609581372692193280087),(494,139103322218702),(519,77380661434362018496241847),(521,100615448477828),(524,472924695621173257),(530,247607655189311302961954177030),(533,224306412503116),(545,9372067512757542764694),(554,12148129940),(556,8707854109071898083473),(563,38387453479846891496267846),(565,14905541204448148553760),(566,77380587534781989011521689),(567,161084493905996),(586,68010268698602297288294545),(590,15034097808),(591,1071984270166769830),(598,14351972260597132320786),(604,1044941228570157192),(618,70126147164367078200475797),(633,12953559214),(641,999917878962077846),(644,562985691710447648),(666,12819292332),(669,9371954918370892693659),(670,9224385468831423414426),(685,139103053717710),(687,30225543832836830037950470),(694,45633423851542),(709,936832844864536709),(711,1148541615004565708),(713,74357239914028594649227462),(726,37480242588286357860892692),(738,37782363340203724858834988),(747,222108194734179),(750,1044961021859954869),(751,37782953708079925550268453),(752,3726688205987186515988),(758,139104932864213),(759,128106796458149),(760,16980287669),(768,1067410293070004260),(773,468430992672546863),(777,1148554809681133743),(784,125906229338259),(786,1148557009912176828),(809,76473782489603825087250604),(815,468427692728418312),(865,9335178527112722571438),(871,720660063086346386),(873,139103321989303),(881,563003285440167968),(882,9335174032859749687509),(884,77682818922115706425475220),(885,1324114371378864147),(900,136902151168150),(901,118761685459092),(909,1153061708313116862),(910,139103321989273),(914,1044962114592628775),(927,213856219611140),(928,999903581619536019),(929,216055242866692),(930,218254266122244),(931,414377898519330836),(932,213858904293420),(933,222652312633348),(934,572010485164728400),(935,224851335888900),(936,140752589430972),(937,31133160660864922755940356),(939,1044962118283944007),(940,3350799),(942,127008962543797),(943,3252501),(944,1004420927289540672),(945,3318037),(946,1648378493358686271),(947,3186967),(949,3252503),(950,4686035998007800537120),(951,3318039),(952,17181909223),(954,3318043),(955,3350811),(956,1139538264443338925),(957,3318049),(958,314473646016437503046470606892),(960,3219749),(961,3252517),(963,3350821),(964,3186983),(966,3252519),(967,1148557009912430812),(968,250083535194063558169554223113),(969,3350823),(970,216057927548972),(971,14646976032994075500562),(972,217707194990636),(973,121504424362044),(974,222105241501740),(975,224854020571180),(979,213861052039244),(980,216060075294796),(981,220458121805900),(983,4575080794195117850668),(985,9408659220693304999990),(986,138554371514557),(988,9076798001594171441302),(990,3350847),(991,1040435979809554582),(993,3252549),(995,3252551),(996,15053002578593220976646),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,14757823148216879308818),(1001,15052948535398095282194),(1002,218259904036963),(1003,224307217989731),(1004,9445881521098123124919),(1005,3219805),(1006,490925348289396781),(1008,3318109),(1011,3318111),(1014,311989907624873321228211896324),(1015,9408947463717465219244),(1016,9298280535366078734472),(1017,54429382639636),(1019,17181450428),(1020,567041827846159126976353247292),(1021,18135842856281024290144260),(1022,8560316169884131492006),(1023,127008962543780),(1024,2990429),(1029,8560329705973257527462),(1030,1044962122311188663),(1033,1153061709319733421),(1034,9445872513899271258316),(1035,77380587534779240031101076),(1036,77380587534781988810170516),(1037,32989040254996),(1049,4612140935321771057205),(1063,139102718173331),(1066,972865490711117958),(1067,574473998380409084108373213239),(1068,17114325164),(1071,8744603462786767601812),(1072,17181941953),(1129,56631157776466),(1130,1139548160517644476),(1131,1107989974220185750),(1132,12617949317),(1133,69827377741886),(1134,51682885672982),(1135,779213455983067284),(1136,563009333223923780),(1137,69825297276990),(1138,108313439240333),(1139,382838957635182617),(1140,382838957366747161),(1141,9408812373322977894598),(1142,1747451633954234372),(1143,3689546993467687747588),(1144,77380661434359820144066734),(1145,77380587633862830483816668),(1146,1071984270166614182),(1147,391843406298685460),(1148,8744716073670656098485),(1149,1153061708313116883),(1150,17593863946257),(1151,12282159236),(1152,15101321420),(1153,51682885394454),(1154,117107988676740),(1155,990910679573217414),(1156,140199880671404),(1157,34088551882774),(1158,1153061709319864540),(1159,9371810785588281720979),(1160,50583374045204),(1161,9408839395470833500310),(1162,140202162692249),(1163,1153060608667197633),(1164,84122774159492),(1165,10268893316),(1166,906210496653136089734894305340),(1167,8302007728898592415880),(1168,12953575596),(1169,972883632652992648),(1170,495453140528439366),(1171,84122438541444),(1172,127005875339414),(1173,1139537714687254709),(1174,9371977422623053168742),(1175,53332488495121),(1176,8191178623127905370262),(1177,1153060608197533870),(1178,1148539963320828054),(1179,490949539155984452),(1180,54432134520902),(1181,106115690905654),(1182,140200014823574),(1183,468429892288667684),(1184,140200014921878),(1185,9076622340864584360083),(1186,968378385771675798),(1187,69827377872990),(1188,572017632124526614),(1189,572017632124526662),(1190,47834460618772),(1191,69827377872958),(1192,9445881522749269713084),(1193,77380587633788601904807956),(1194,11611021447),(1195,572024229194113079),(1196,572025878461554743),(1197,127008022601863),(1198,1148557008301686972),(1199,104465886920836),(1200,855768601864618126),(1201,135802303979668),(1202,84122707067016),(1203,106115355779246),(1204,30240126828564),(1205,999883789940473998),(1206,1139531664151806100),(1207,9371635122109512581172),(1208,436900846203306001),(1209,84122639433780),(1210,3320765255823988736044),(1211,136904298913985),(1212,1107986125593690247),(1213,1148557008569901247),(1214,12617949331),(1215,117110606307475),(1216,117110136283270),(1217,9445872513898734166197),(1218,140204712665241),(1219,16980385985),(1220,990910129817165977),(1221,1148522370866495638),(1222,104465886814343),(1223,12953510023),(1224,247613699744590872965927837702),(1225,7305734894393693896839),(1226,468429891147554852),(1227,1153060609606779061),(1228,9445872497403912134830),(1229,972861642084778119),(1230,1139529467276443796),(1231,14832804046),(1232,103366375415956),(1233,972865490711134354),(1234,105015844151461),(1235,10402971780),(1236,945853788350218387),(1237,945856537129287827),(1238,117110270509203),(1239,1071984270166769847),(1240,139100503318676),(1241,104465886994582),(1242,140204713124072),(1243,9445881522749001294014),(1244,571992890495336480),(1245,1013428677844189334),(1246,69825498669118),(1247,116010759012502),(1248,9335052421375286984858),(1249,1148518522240155798),(1250,139103053660364),(1251,46733808001044),(1252,1139516821416108213),(1253,9445881507353825247385),(1254,1153060609606820021),(1255,999919524538138766),(1256,1076464776828543126),(1257,572008835561537558),(1258,968358042658717828),(1259,118207768879236),(1260,131407076245671),(1261,100615582834820),(1262,1153060607593291929),(1263,1031445275444158597),(1264,6493974569610265034885),(1265,69827377725500),(1266,571992890495352870),(1267,116556621946973),(1268,84122639843460),(1269,10268876934),(1270,572025878327337013),(1271,972865490711019653),(1272,53198639719287136334233736),(1273,19647295310230786880356356),(1274,628941247698974383220416757902),(1275,201766424133708),(1276,4095636601008770613294),(1277,69823731201487537983512728),(1278,108308875313222),(1279,4685909891719199383577),(1280,10268893321),(1281,972865490711142548),(1282,9445881522749001547998),(1283,10403127433),(1284,2140029502323630850052),(1285,76170886956420412948971652),(1286,130307698565256),(1287,1153060609606779054),(1288,628949711360424914528851345563),(1289,139100905971886),(1290,999903580948406414),(1291,563017030878896181),(1292,91812912316438),(1293,32989040255012),(1294,125906363785364),(1295,574474000446755190729370951762),(1296,55531511914578),(1297,53332622712849),(1298,16980336855),(1299,140202498285778),(1300,9335097462319832735908),(1301,66498779337617295855370248),(1302,9335160511064274591891),(1303,468430989786751023),(1304,34088551882790),(1305,16980091054),(1306,16980353230),(1307,71333560125763488272449669),(1308,2109620692289712716710386317246500),(1309,81919790981188),(1310,130300517498972),(1311,486445941139333188),(1312,3984965149814021595204),(1313,1107986125795016852),(1314,9224412492627606724791),(1315,124807321936022),(1316,4058752127208035762198),(1317,9798975495),(1318,100617327853740),(1319,139100503318661),(1320,69827377856604),(1321,571992890495377446),(1322,9113736533434378395812),(1323,140750441848848),(1324,563000534983155748),(1325,9445881521099734106327),(1326,1026926273861558336),(1327,77380587498735597860126880),(1328,972894631594008597),(1329,140204578291884),(1330,562985691106377760),(1331,423386198426705945),(1332,4685909891719534927897),(1333,391851654179504153),(1334,9224480046622218576019),(1335,12953575613),(1336,17181450416),(1337,83015275585544),(1338,55531511914516),(1339,70126147164337935236415580),(1340,4612068860133533720601),(1341,4686035998007666155573),(1342,67707446749695258907492488),(1343,140202229555353),(1344,1040432131183337622),(1345,123710025187532),(1346,201764276387884),(1347,83015275585556),(1348,1026920776303419446),(1349,563017029805252677),(1350,97311141642272),(1351,626473226154834526316784681105),(1352,9076653868811292082326),(1353,1035926876180766772),(1354,88255274563518880117104644),(1355,103366375415972),(1356,1121531562715979860),(1357,572010485164728352),(1358,1153060608197492910),(1359,9482774998800651444374),(1360,127006076666023),(1361,990895284665188492),(1362,382836208453320729),(1363,15101305038),(1364,572024229395554366),(1365,9335065917328143597620),(1366,125350500278292),(1367,141304358969468),(1368,141303955308668),(1369,77379997225459182223335584),(1370,136905708314840),(1371,4612100396326712680473),(1372,4612172464368527114300),(1373,106115557138606),(1374,68725651431484),(1375,563000536661000252),(1376,75318694191124),(1377,391858252256043033),(1378,8560320698774472466596),(1379,9298226493818341466245),(1380,99517749108884),(1381,8117414157133347430533),(1382,382835108740366361),(1383,8523265057395732914263),(1384,1126004373065261234),(1385,77380587552798587014054061),(1386,1153060609606852813),(1387,69825297104947),(1388,436895898602676292),(1389,869298094457880736),(1390,109411541114962),(1391,414379000178581529),(1392,4612122915425703338009),(1393,572010484829167686),(1394,609126650398519927660924878935),(1395,563003286044188704),(1396,869299194305052817),(1397,1121500773102297238),(1398,13826097307),(1399,81915763957782),(1400,9445872513899271258321),(1401,38387896237737305700835372),(1402,30240126844950),(1403,1139534413736353952),(1404,572010484829044758),(1405,8560320698775009263749),(1406,47833453846550),(1407,1148555359906676919),(1408,238708374114467845),(1409,968391031027835033),(1410,14295687315),(1411,1040437078246555702),(1412,1153060604975915181),(1413,4021840609816753848364),(1414,990895282853150867),(1415,105007723020320),(1416,7674638263316085088398),(1417,563000534983155732),(1418,106115624190107),(1419,720660062952030231),(1420,1121531562716471449),(1421,136904768675993),(1422,563017030140862524),(1423,70126147164364328347664516),(1424,1013422079700615318),(1425,1121531562716569753),(1426,47834460635158),(1427,990910679572709445),(1428,972895731307806868),(1429,936844940499099784),(1430,1153058410315129045),(1431,633902378470275643873630453950),(1432,8117414164280642797713),(1433,77077544414117043620905126),(1434,9076811514592278274246),(1435,9408965501208202059959),(1436,9445881521099733999806),(1437,8412580035474758303764),(1438,495453140528439334),(1439,9076694401208206639236),(1440,139654017376430),(1441,38387490413869084560539692),(1442,468430992404308006),(1443,8781695141208258961583),(1444,1153027619761291424),(1445,16711999704),(1446,9076870067985174544455),(1447,69822476669742844266422359),(1448,105011884302430),(1449,972865490711134341),(1450,972894630654935133),(1451,311980235037594166445973274646),(1452,139100368961689),(1453,12953493652),(1454,563003284902903825),(1455,17181450385),(1456,8781474434586324025489),(1457,127005875388591),(1458,3837386685926659637270),(1459,56631157776406),(1460,9445872497405053059246),(1461,1148544911525994674),(1462,9076811516241478590614),(1463,103366240837765),(1464,99517480599705),(1465,14362140743),(1466,56630687973398),(1467,9076843046387410083975),(1468,9408884439714383716527),(1469,56631627538470),(1470,9335178527112722612397),(1471,124807187701924),(1472,9408884439714182512806),(1473,124806717800596),(1474,47834259185671),(1475,1153027618216861757),(1476,1040432131183132807),(1477,8191178622027588354193),(1478,1031423832416747653),(1479,572024227247915055),(1480,1107986125795221654),(1481,9335183005420965167254),(1482,1040435979809628310),(1483,9408852906269715611798),(1484,999899734335553686),(1485,544992186539229222),(1486,1787976885586771972),(1487,6494006103054195196039),(1488,1842018978516606982),(1489,56630687997974),(1490,9076653868811560345735),(1491,9335065929974743187604),(1492,1153061707440644289),(1493,139101174472878),(1494,9408979013657022922912),(1495,106115154362518),(1496,8264952076524132671509),(1497,9445881518899099713708),(1498,12752183431),(1499,100617461858437),(1500,1026937271394050132),(1501,100616522317956),(1502,950360136756641924),(1503,117112149426308),(1504,5192923331761314540496532849467602),(1505,1153060605781270688),(1506,990909030103941189),(1507,9408839372378203226262),(1508,7047444454062500708488),(1509,103366241173637),(1510,3136320334185749331972),(1511,56826191711672146827321412),(1512,77078245408419437031456921),(1513,9076766473646993752159),(1514,382843355748802580),(1515,140754200223957),(1516,5192928284428645743145361986011356),(1517,14646962506250328260612),(1518,12147925126),(1519,9261373529272213880982),(1520,866192377300650906209576683237257588461728585827967749016006615515142),(1521,9445881521099733065823),(1522,14429888659),(1523,212944427136656475319624056836),(1524,47832917008403),(1525,34088551653395),(1526,6457081081462845964424),(1527,633901773232535033667653132438),(1528,53332421550148),(1529,572010485097603104),(1530,1153061709319692478),(1531,77380661434351023514378446),(1532,414377897445457925),(1533,109407715909714),(1534,1148540514956067020),(1535,45633893752854),(1536,140204712845505),(1537,10805051408),(1538,1139529467276443829),(1539,1148555360443424943),(1540,8117540287063797440645),(1541,69822679752751),(1542,1139514621653680180),(1543,1148538315932745878),(1544,117110270763141),(1545,1787959290313760772),(1546,968374535333232772),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,8412706206641659478157),(1550,68916889244808477129744544),(1551,563003834994483255),(1552,68725651243067),(1553,9408965508355497582782),(1554,9408965508355497582785),(1555,14429642884),(1556,69827176046639),(1557,4575283472122610548780),(1558,4575283472122811891761),(1559,109408386940936),(1560,4575283473772683313201),(1561,4575283464424686755886),(1562,1153061709319749815),(1563,30239858483222),(1564,563000535318634528),(1565,563007134804648013),(1566,68725651284027),(1567,563007134804615245),(1568,468430992672219143),(1569,31435871794158843363450912),(1570,544994935452770340),(1571,30528771529027799841030148),(1572,468430992672809039),(1573,1139516820879220884),(1574,1153061709319692471),(1575,1135029716073300092),(1576,486445941273698372),(1577,1139516820879220900),(1578,468425493705179204),(1579,2515249074903823188992562502352900),(1580,77380587498732848476881044),(1581,9371986446864738566294),(1582,69825297129531),(1583,141304223744064),(1584,141295700901952),(1585,3837377684776262672452),(1586,544992186538844167),(1587,990910129817288852),(1588,1130507972356915350),(1589,572024229395554336),(1590,572025876515348512),(1591,1004420926618452022),(1592,3099363781346339233798),(1593,108312969494662),(1594,468427692124086289),(1595,139103590326425),(1596,5172638446277990141194655717916862),(1597,122604070346814),(1598,990910129817288885),(1599,105011884277854),(1600,9076766462650871070886),(1601,5192923322692562900758818080989252),(1602,69826370846779),(1603,68725181653069),(1604,4021840617514677665836),(1605,1837529677708247086),(1606,9371981942711529709673),(1607,571992890025566240),(1608,68726255476821),(1609,1139540462862188716),(1610,468429891281420293),(1611,131400163344478),(1612,8412688192243149996164),(1613,53332488609824),(1614,108311090102342),(1615,8043753310768959438996),(1616,1824027674583752780),(1617,1783495277937418316),(1618,1004420928631717972),(1619,1121517267924459668),(1620,140202162446514),(1621,9408979025202096079020),(1622,139104932864215),(1623,77078245480477032680317118),(1624,123159329734855),(1625,1031424932129742981),(1626,138000857333908),(1627,9076798001593969074199),(1628,70126220933327874010955926),(1629,6678284371163511226453),(1630,106115020128404),(1631,131407076245695),(1632,572013784035156050),(1633,8523395679932774531204),(1634,117110136520878),(1635,6493974569610130817159),(1636,139654017458350),(1637,468427692862636064),(1638,47830903496711),(1639,563007134804754509),(1640,130307430326404),(1641,468430992874135631),(1642,3837386691975785865248),(1643,468430991464718404),(1644,68726255427661),(1645,1044931881714614281),(1646,463906499438460975),(1647,463901001544548359),(1648,2089231806845254059076751080964100),(1649,468430992672694351),(1650,9799082121),(1651,17181450429),(1652,1765480330611507246),(1653,1107989974220161199),(1654,68725584339004),(1655,1148538315999994054),(1656,815249400767217812),(1657,454914145603756037),(1658,131407076188294),(1659,1013431426489106636),(1660,140754200223897),(1661,1139538264442970248),(1662,53332622385169),(1663,88859811269309688327757847),(1664,103366241173657),(1665,67102983767830900373586054),(1666,9187519004480456024215),(1667,1139547611433017560),(1668,140204444491992),(1669,122608901873746),(1670,1837537925454864445),(1671,9335065929974743072916),(1672,468429892288561160),(1673,126457663250569),(1674,972865490711134357),(1675,1067410293070250052),(1676,74357129233564152391721113),(1677,1139547611432943809),(1678,609136020532996765652402487430),(1679,9187514495383337353363),(1680,16711950360),(1681,972865490711117959),(1682,549707644132965457773498335366),(1683,1139534413736353945),(1684,55312193634059060834254911),(1685,55313042283380487756718167),(1686,1148555360443572417),(1687,123709488275664),(1688,720660063086321797),(1689,1121526065091354820),(1690,6457112614906776092808),(1691,9076770979996407218326),(1692,91816133959767),(1693,9408965508355497320620),(1694,1121500773102297223),(1695,9187514498681872752846),(1696,140204712829121),(1697,1121527164602982497),(1698,4575283472122610548773),(1699,1842020078028251140),(1700,999917328065290406),(1701,468429893161099300),(1702,869299194305134737),(1703,1013430876867567764),(1704,55531042127892),(1705,77379554490089513927573649),(1706,7969961830873688367239),(1707,52232909922324),(1708,9224480049372071608498),(1709,70126110063690805182513317),(1710,990910679573217413),(1711,8191327264456335212694),(1712,68916889258320926755881157),(1713,436884899660742676),(1714,8117526774614507036806),(1715,549493036112338997),(1716,77380661434346622715986068),(1717,9445881505701805949078),(1718,1153060609606779073),(1719,127008694263961),(1720,441397847553171511),(1721,75323526398020),(1722,534838459649448171793478631492),(1723,8191295734861366821014),(1724,8523368657784919343254),(1725,8117540287062857785477),(1726,140754468642997),(1727,1153061708313141438),(1728,1130504121851306078),(1729,3689610048812018343940),(1730,76472675338142644828176517),(1731,118757524668552),(1732,66498889919009148279898245),(1733,571992890830938160),(1734,69826370822199),(1735,17593863929873),(1736,633901772789642017670159401105),(1737,13745371906055),(1738,9076770979996205965462),(1739,1121518367436087446),(1740,84122707067025),(1741,1153058409308528856),(1742,571992890830938144),(1743,972894631594926228),(1744,7969880736940317376645),(1745,9408879927867479834831),(1746,562985691710398496),(1747,1076417492459208774),(1749,9076798002144061571207),(1750,130307430326444),(1751,999917878962151559),(1752,1121518367436087431),(1753,628947897455209185317934907527),(1754,9076838537839242788999),(1755,1153061707440685272),(1756,77380661420849021262217422),(1757,4686035998007800373303),(1758,567041827846159105529970335794),(1759,348491185248189054647173757659806869692436),(1760,74357129229057803783684231),(1761,1139529467276443801),(1762,139102651064473),(1763,869298093988085920),(1764,1153060607593439420),(1765,1130525566757953671),(1766,1013394038865428616),(1767,37480722235160220412788773),(1768,6494042131851214160008),(1769,990910679572709523),(1770,16913375373),(1771,126449676361750),(1772,9335178524913699397813),(1773,222852783929048801469377454126),(1774,77379554481080115515662496),(1775,1153060608667254995),(1776,9445872495206566863053),(1777,8191345245317726650389),(1778,1013431976446263501),(1779,571992890495352854),(1780,571992890495377430),(1781,4685864843627626668057),(1782,138554371571901),(1783,9076798003793396162695),(1784,1139531662272684177),(1785,562985691106394148),(1786,77682819084263437972988085),(1787,1062977070777794597),(1788,7969961801733610045576),(1789,609136020754362200886062203014),(1790,139104261497021),(1791,10268852361),(1792,83016819294246),(1793,9076798003793396162710),(1794,1107986124788383891),(1795,1044962119425228936),(1796,136904768684215),(1797,1013428673683046548),(1798,1648386740299874343),(1799,1013428673683030148),(1800,140204713124056),(1801,1153058410315030681),(1802,1148524020133838998),(1803,9335065929974743187652),(1804,1148557009039925461),(1805,127005875388566),(1806,959366238378950809),(1807,103915861745684),(1808,923346238124064922),(1809,35735805804561),(1810,76775866388575340004229286),(1811,106115154362391),(1812,1148533915738488982),(1813,88255274473445787856699396),(1814,423386197419933718),(1815,84122639941766),(1816,2089249138005804045390101610545156),(1817,139654017433777),(1818,118757994471575),(1819,12953534641),(1820,1040435979809603750),(1821,9408911461862038323398),(1822,1153060607929073880),(1823,38386715538020300621275180),(1824,9445854497302006997205),(1825,140754200338648),(1826,127008962560183),(1827,1842018980395655174),(1828,563003285440069692),(1829,1148557008301613246),(1830,15436030057),(1831,423386197889835033),(1832,67103352950413652806238343),(1833,9445872513898734149806),(1834,1139532205316579349),(1835,104465886920857),(1836,96768164536453),(1837,563017029805056045),(1838,102266461061265),(1839,12483698833),(1840,76170886956420411942076580),(1841,1044930232447017093),(1842,563000534513369133),(1843,16040902799),(1844,124807321936025),(1845,140754200477925),(1846,16980025491),(1847,8486529178192438960152),(1848,140204444491929),(1849,121504558719036),(1850,60480052568151),(1851,118209782366343),(1852,12282355862),(1853,116010624778388),(1854,1153060608063275196),(1855,9335097462319832539309),(1856,619042261483807790925434208406),(1857,490949539357368390),(1858,631423777755100336306609701014),(1859,140204444491991),(1860,126451958079573),(1861,572025879535558743),(1862,563003285574426644),(1863,68726724984891),(1864,35735805788177),(1865,4685909895568966672416),(1866,869298093988085913),(1867,9372022476764356272311),(1868,4649079455616703496238),(1869,8117526762517664243845),(1870,557139514502138156813596590216),(1871,609136625549358436972127109254),(1872,8191286718314249896081),(1873,8744783632612264771732),(1874,8301967182756507205777),(1875,140754200354999),(1876,1153060609606721724),(1877,4685936918815998140441),(1878,1130524467044843668),(1879,9445746396616225054880),(1880,2400521),(1881,12839492372788973043793),(1882,544757999522261818376765710470),(1883,62568921720526574835605640),(1884,436884902009765913),(1885,972865490711117957),(1886,1139534415213011092),(1887,125357547167876),(1888,972894631594336349),(1890,1139516820879220909),(1891,1837521980522930254),(1892,1157562008935522454),(1893,968379483134885942),(1894,77380587534779238151618708),(1895,1035875748755726361),(1896,454892702778163205),(1897,5213205741062513359041546872586327),(1898,9408979023553500029150),(1899,140754200363191),(1900,423386199433338905),(1901,114905944997896),(1902,463918596079673369),(1904,56630687506451),(1905,4575080794195117850661),(1906,33539064520742),(1907,495453140528414807),(1909,544757998046166471821327204422),(1910,391843405828882440),(1911,54432000286740),(1913,423386199231766547),(1914,38385793133245025526792196),(1915,869298094457749649),(1916,4649011904371877331020),(1917,121502545084448),(1919,47832447107091),(1920,563017029335531597),(1921,468430992873914404),(1922,83023128215684),(1923,8301994206003069091976),(1925,15301812329),(1926,9408884439712303276198),(1927,9664471121),(1928,1148555359436914863),(1929,117110941851801),(1931,110016824845891427021455428),(1932,1148557009912447198),(1933,563009331411722260),(1934,1139548160517742780),(1935,9408852905719624155286),(1937,468422195505823751),(1938,292766964148019217),(1939,69826371084375),(1940,8302034716959037333646),(1941,572017629976780822),(1942,38386900045993434027507756),(1943,544991085618315332),(1945,123709689569425),(1946,140204712927415),(1947,3136216737647807332357),(1948,1022438075987951764),(1949,53332622811168),(1950,29319771904421380357472300),(1952,47830433693703),(1953,126452360929359),(1954,136903760969752),(1955,3763342978061292322820),(1956,191870819483724),(1957,1992455546985175367684),(1959,1108016365720871095),(1960,17114603713),(1961,9408915964910768808070),(1962,26296534937108082111750164),(1963,1153058409374793782),(1964,2140065532221906542598),(1967,136904567357623),(1968,562985691240636436),(1969,972878135564640402),(1970,819738700769886261),(1972,1819489987813892140),(1973,572013781216305199),(1974,127555161342085),(1975,1153060608667254963),(1976,1067474069577007252),(1977,8781695141206178611372),(1978,3542193746401240399948),(1979,30225359338372845508116486),(1980,9445800424966601416864),(1981,1153061709319823535),(1982,633901773822803818579901448344),(1984,5192910944804508061749052024553624),(1985,1044962122311327879),(1987,1783478785128718412),(1988,1648378493358686257),(1989,100617327837351),(1992,8560325178182092259462),(1993,3320796782121629925382),(1994,1022421581635739802),(1995,631424986976103888759909777558),(1996,391847256133115929),(1997,130857387729079),(1998,572025878663061566),(1999,117661570228361),(2000,9076870068535266394247),(2001,990912325283381388),(2003,9076766458802244731033),(2004,382835107062530056),(2006,9408965514403885097150),(2007,8301994206003068993669),(2008,562982392705753108),(2009,423386197419933721),(2010,4827785482278566801817606686490711),(2011,391843405828792327),(2012,87971199107205),(2013,423386199232012307),(2014,7969961814378463568008),(2016,391851654649405465),(2019,454910295165779973),(2020,1107989974220185766),(2022,1315079681447600149),(2023,468429893160902701),(2024,968361891083747464),(2025,968378385771577497),(2026,3579060199205053341716),(2027,860256252667011120),(2028,140200014823577),(2029,436884902143983641),(2030,118210252169382),(2031,1842007985816510510),(2032,572013783833829438),(2033,4612122914324849532953),(2034,468430991934283783),(2035,68726725238869),(2037,135802303979684),(2038,126457663250599),(2039,69827377856572),(2040,454910297111961625),(2041,55531176370196),(2044,257522661627091293989276532740),(2045,2576175538225075449395465706487852),(2046,90713736257556),(2047,486445941139456085),(2048,495453140528382039),(2049,118210453495974),(2050,382843355748802585),(2051,972894628239057046),(2052,126457663250575),(2053,3099363781346204991494),(2055,247715573369307155),(2056,6678284371163511267413),(2057,454892702778204165),(2058,88255422209552704338296836),(2059,68723436593188),(2060,572024229798355023),(2061,454910295635566617),(2063,69825901322327),(2064,25993897608793307228454916),(2065,9482774999350541475990),(2066,468427692728123400),(2067,3837377684776531107872),(2068,14811038588906117376638985),(2069,69826370871355),(2070,468427692258238472),(2072,68726724976693),(2073,463918595878346759),(2074,1787940598146211846),(2075,108307734503444),(2076,4612122903329531928601),(2077,4575224926977527496780),(2078,468429891953074246),(2079,436895898468458528),(2080,626472621544323758562007515284),(2081,3763397025106856566790),(2082,57180980633668),(2083,108308875436111),(2084,1013431976379195575),(2085,1819524072808636460),(2086,563017029469773901),(2087,270245118056210477),(2088,860257354729111639),(2090,554003234286264358),(2091,240189082819664412155060797484),(2092,14647106637931078631428),(2093,14610114074992051601452),(2095,869299194305052825),(2096,50583239294981),(2097,972894630453649558),(2098,31435797966661147397955637),(2099,9408979023552627589310),(2100,123616465476733266517180420),(2101,441403896880578610),(2102,572025878461669447),(2103,572025877991931983),(2104,9482775008696390312086),(2105,1567320846489067599),(2106,1819489987679658030),(2107,563017030409134125),(2108,9334917261701163778102),(2110,626472621581253276056335949976),(2111,572024230267854903),(2113,100615448576132),(2117,855786744276238478),(2118,391859898503315476),(2119,4095641094161963606038),(2121,4612176961917619044372),(2122,6752310062980900307046),(2126,436899746759057433),(2127,454899300049461268),(2130,4501505510174121058354),(2131,83568588398613),(2132,68726725025851),(2133,1837528578062385196),(2134,140199880499254),(2135,292766964148117536),(2136,74357498236005667501957255),(2138,9076667379610442629270),(2139,891808943755673735),(2141,9408839372927153651857),(2142,11678351515),(2143,292763115857412116),(2144,1837538475210555468),(2148,9335083949869669654692),(2149,69825297096763),(2152,3763586205431351590988),(2157,9408695262138332397718),(2158,1139514621787897910),(2159,1783494178157273166),(2160,1153061707239112815),(2161,1139532214645293120),(2164,77380661434350473758605366),(2165,9335043388883304874129),(2167,140200014872726),(2171,815235654388318224),(2172,77078356079876674463203382),(2173,1157564200911634496),(2175,106115154198660),(2176,391858252256043027),(2181,70126147015732345095528584),(2182,1992356458997481521156),(2184,1148557008100057241),(2186,140200014872729),(2189,237713202851774116047855476780),(2190,141304358772860),(2191,1318976),(2192,1148544910854865062),(2193,141304358510688),(2195,454899300049502253),(2196,12953559217),(2198,391858251249393671),(2201,98966247743509),(2203,972865490711117847),(2206,1153061707239055513),(2214,139101174472881),(2221,88859885128367218314625047),(2222,7231862348606625349765),(2225,563009333223759925),(2229,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c5f083a30e75 0x36fc11081070216 0xe16126838497c3 0x22140de8be10291) (w 0xf342b88dbf1da6 0x2a1c5878316879b 0x902543c2e30572 0x6f45434b0f9c66)) (q (w 0x8843528ea7110a 0xa3e147825497c3 0x99c3478e39064e 0x18dc764823f1a0a) (w 0x1a945434da98442 0x36a444281bd0442 0xce417381eb17c2 0x14d21e6c4e1079a))) (q (q (w 0x388c41488ff1cc6 0x3414083868f061e 0x21f431b89b50886 0x1a9427083cd115e) (w 0xf36438885d0442 0x2d02221c72d1d4d 0x1a2c30f880d1502 0x88435286f11cfa)) (q (w 0x2f8622188c6950f 0x36a611086a51d3d 0x187a6dfc0651601 0xb47564cc99992) (w 0x3fc75181930de6 0x28ca74fc563039a 0x3fc6c24ec39cf2 0x1b9276fc0731da7)))) (q (q (q (w 0x21cc43386970c6e 0xf3602083cd17c2 0x8f25f0c72f1d4d 0x149c26d802918e6) (w 0x1a441678e371cb2 0x2ebc187812f11fe 0x884352898f071e 0x1045f0889509c2)) (q (w 0x1cbc3b8498f930e 0xf344c7887317c3 0x31ac1bd8dda879b 0x19cc25488e305c6) (w 0x287c62e8f3b0cf6 0x254c2dd498f8afe 0x30d44e185770572 0x41c4c788990d8a))) (q (q (w 0x223443c81bd0292 0x336a4a9c04110a6 0x263e1da814f0546 0x6f41d587031165) (w 0xa7463481070292 0x187c40686571682 0x15c43788e7d0d6e 0x3aa266dc2210d4a)) (q (w 0x8844a98cdb0d8a 0x203456e8a8699b7 0x15c43788e7d0d8a 0x254c66d82e30cf6) (w 0x1cc47f49538442 0x28cc1568a810482 0x263c0de81b91052 0xb8c17382b903d6))))) (q (q (q (q (w 0x217411089530672 0x3ff44c749539106 0x90413488d4931f 0xb3c172813d03d6) (w 0x1b1411082b90d1e 0x263a543c2211386 0x16c4498a870672 0x6f40a4814f020e)) (q (w 0x16c5434add8442 0x336e0a4814f020e 0x2a1c75a868f16ed 0x15c411086a51386) (w 0x2a1c76f88fe950f 0x336c0db81b91052 0x19ec6854a878ae2 0x28cc1718f111e1a))) (q (q (w 0x2b744468a870672 0x2a1e36282210082 0x2b762ec820115f5 0x1aa439d8a8710b9) (w 0x2b92543c3cd12a6 0xdc432b849f11ea 0x287c33988e30e02 0x317c50fc6a50afe)) (q (w 0xab45b04ae58442 0x2a1c572887c98bf 0x1a1c162495392a6 0x9bc0c786f3034a) (w 0xa8c120820904da 0x316c1b88e9f0766 0x73411086a5062e 0x7ac23d8b0e950f)))) (q (q (q (w 0x1a3c47a82e5101a 0x224a572c2210572 0x16c572856b150e 0x53c083898f0672) (w 0x263e11080410292 0x1bcc05a86871991 0x1a94120826f04da 0x3a136c2b30442)) (q (w 0x398c136806d135a 0x2a0441785350442 0x1a940208893062e 0x36a2136c56b0442) (w 0x1a943478ae516ee 0x2a04519826c84df 0x3972136c4e104de 0xbc0c7824102da))) (q (q (w 0x3c7318d8500f6 0x2b7474f426f904a 0x2a1e0978135001e 0x3c29a81f91c0d) (w 0x9ba572c135025e 0x4d42b58221150e 0xa4c519426f825e 0x13bc12083ef093e)) (q (w 0xb8c173867b03d6 0x52c02d826f0672 0x884020826d020e 0x9be74b8f9a84db) (w 0x263c0db81b904d9 0x254c441885d1e6a 0x35745b483ec84db 0xe64729868909ae)))))) (q (q (q (q (q (w 0x254e35283171502 0x1a2c3488bc11edd 0x1aa42b8873b12a6 0x357466886f292a7) (w 0xb8c19c857109ae 0x1b144e182b90d22 0x15c4769495392a6 0x6e402d800f1052)) (q (w 0x4bc0a4814b037a 0x8844a98107026a 0x1384293889310ba 0x2b24a9c6a90082) (w 0x5bc79985cb0346 0x414039807b031e 0xb441718339151e 0x68e0e682b90d16))) (q (q (w 0x66e03d81cd0335 0xce451982790ff5 0x17c03d819b031e 0x52c007805b00ca) (w 0x386c0838135025e 0x3a440e688250346 0x18d44478525213e 0x41d408b41a38ad6)) (q (w 0x171c058882e931f 0xfb40c78e170342 0x14d4134864f04ea 0x88418681cd0d22) (w 0x1bc474f8e910c6a 0x1a2c17183390de6 0x15ac31a8e1b0572 0xdec1d581168343)))) (q (q (q (w 0x20ac13c879084eb 0x3a7c6c283391466 0x4bc09a800f01fe 0x5240a5805b0372) (w 0x13840d181a1020e 0xf3431a856b0d52 0x17045c541a18082 0x3c66889551c2e)) (q (w 0x158c74f8f1d0de2 0x1a4476189ad03ae 0x68e31a8e1b0d16 0x52c007805b1da5) (w 0x68c0838135025e 0x214c748881f0ac6 0x18d44a980410342 0x14da0d0c3cd04da))) (q (q (w 0x68e2c184a90d7e 0x7c476883db1329 0xeae22283ec84db 0x2b6a0d0c1a11105) (w 0x8f40f582e70672 0x6dc02d8bc3070e 0x1a9471381490296 0x6860d0885d0442)) (q (w 0x2f621e6c0170bd1 0x1b1434e87230b3a 0x211c0d088708a6f 0xe6c16783168343) (w 0x214e15e82e28f23 0xdc4313868f1c71 0x252447183ef0cae 0x254e35284ed09e2))))) (q (q (q (q (w 0x238c32b8b4d09d5 0x17c0c349958e0e 0x3bb440d83190502 0xaec4b482ff0602) (w 0x17f442e89ad8222 0x2b6e2558f46950f 0x25220d0ca870341 0x1c965348e2d0e4a)) (q (w 0x1b92543c0ed1619 0xdfc56d46e58d2e 0x4447278e2d09da 0xd0485782e695b7) (w 0x15fc0888724961b 0xa8485e81b08e4b 0x2c3e24c847508e6 0x211a5a6c3411035))) (q (q (w 0x238c42b41a18342 0x10c27848578afe 0x2f6608a83011787 0x33266f48cff14a5) (w 0x126a507c571141d 0x334622284711e66 0x2a8421984750c4d 0x173c1b6844519a2)) (q (w 0x13740e68cd19d9a 0x1a1c34486c90d8e 0x33c2b185770cfe 0x158c2bb88f30bb6) (w 0x334426e4cdb8bb6 0xd6434386890d8e 0x158c2e78ecd15e2 0x21b43528cd1839a)))) (q (q (q (w 0x342e238843299ff 0x39146d480550589 0x21c4162c6350bb2 0x11ec2194ddb8dee) (w 0x2a841f186230c3e 0x1a2436486c709ba 0x381e31a85d90cfe 0x33fe67f81cd1bb5)) (q (w 0x15dc0d080cf09c2 0x205a66dc1a119b6 0x205e27085270ae2 0x18d456e88ff17dd) (w 0x336c4358571102e 0x3ed25f7c1a1019e 0x1a1c34586b7192e 0x23cc33f8cd0992f))) (q (q (w 0x31fc64b48f38ac6 0x325e4388c7f8d6e 0x1a440d2831710e1 0x13740cc818b0d06) (w 0x1bb440a844f08ae 0xdb41ac8aa1192e 0x158c47985c31d9a 0x176c2e1c0cf1032)) (q (w 0xfbc32b894a91e7 0x24024a5ce451f36 0x2b4c67f8e0715aa 0x170c31a85630bb2) (w 0x13840d080cf11e6 0x21ac4a588168b87 0x2fbc0d080cf0b86 0x23ce1f184328b87))))))) (q (q (q (q (q (q (w 0x112c7b781991501 0x3b345198f810892 0x164463f843315aa 0x13847be85770b36) (w 0x22342b58221039a 0x33c02085c310ce 0x88450f41998342 0x16bc06788168b87)) (q (w 0x1a445b186c2902f 0x149c2b8899d0d12 0x16bc06784e1102e 0xdb4494481790e2) (w 0x31fc4a986f1020e 0x24060de83b08de3 0x224c0cc88170341 0x2c9c21141998082))) (q (q (w 0x3ab240bc4870b8e 0x21c78e8a8187da 0x8d474f8ea30326 0x3a569c1cd1466) (w 0x2e2c09a812f1b0a 0x2c9e02d8067105e 0xa40dc8b2b105d 0x205c00784dd029a)) (q (w 0x2ed434882d1020e 0xe7c5b18b99164e 0x3c2c2b58ad3049e 0x13840e68577058a) (w 0xb1644180cf0dee 0xc34127826f15a5 0xb144a981071252 0x8842b586f7019e)))) (q (q (q (w 0x66437b873b10e2 0x3a0ccc8c70342 0x10444942c587d2 0x21840ccc199102f) (w 0x8840ce8bae90c3 0x223443583650ae2 0x1cc40d080cf0082 0x3dc2593c19910c2)) (q (w 0x2d3c46a838d0776 0xd942bf822118fe 0xeee43880cf0ae2 0x219a5a7c7c107c1) (w 0x10459383bb159e 0x6660cc88610342 0x220a1ddc437083d 0x2174430c1111bd2))) (q (q (w 0x28ac83e4acf8332 0x1cc42b585cf090e 0x28ac820888c9457 0x29a427881b70aee) (w 0xec02184a1029a 0x1042708f47225a 0xdfc15d81110602 0x34406b80cf1f32)) (q (w 0x2b6c0218a689457 0x2c9e2bf81111c5a 0x66456785fd1455 0x2f0c56d41998342) (w 0x2172567c1111c5a 0xa457241998332 0xa1c3478f391c72 0x3b2411088ff026a))))) (q (q (q (q (w 0x138443582879dae 0x21c2372c6370dca 0x1b9631b86e50b86 0x2b6e31b8ec91dad) (w 0x6640d080cf0dc9 0x287c44646e58ae2 0x1b9443384430442 0x110e0cc86370082)) (q (w 0x1cb428c8d9b1031 0x2f846f4887c8dcb 0x1b940cc84430222 0x20660d080cf0332) (w 0x206406b85fd164d 0x21e240cc4430342 0x4440cc8de917c2 0x66602088190886))) (q (q (w 0x2172221c3510865 0x3dec54e41998332 0x2a3c0408a809033 0x2a062b881931d36) (w 0x2a3e0a6805f1e8d 0x3e6418083771e8d 0x14dc4564b27970a 0x6840cc88cb1caa)) (q (w 0x1b147bd8a0e8a6f 0x5ce0b9843296c7 0x2f0e0a68fb71e8d 0x20ba5f7c1991195) (w 0x3c02d80671b0a 0x270c0838135029a 0x15c444181bd0442 0x2674348884f1a82)))) (q (q (q (w 0x33c2d784e10a4e 0x31fe0d0853717de 0x21c408882bb164d 0x128406880d71106) (w 0x33c2d78527133a 0xe941504b2789c2 0x199410e82ad0126 0x33460e490eb192f)) (q (w 0x35042fe8c7f164d 0x224c5f781a10a6e 0x117462b45378082 0x138431b8286964f) (w 0x68406785370ae2 0x2041b88b0e850f 0x2cac10e80ab1f32 0x43ac049824f055a))) (q (q (w 0x16c03388350392 0x22cc0de8111029a 0x15c43728be11112 0x21dc0d080cf0a6e) (w 0x3c620d0c199050e 0x2d8a143c6630b56 0x68629b81a10e42 0xa1c51986250885)) (q (w 0x226439086c51ef6 0x14dc0cc80410342 0x20ea0d0c85d0333 0x377c26e4287930e) (w 0x211a221c4450892 0x12a427645378342 0x1e643c68cc88dcb 0x1cfc3ad80e096c7)))))) (q (q (q (q (q (w 0x2fbc00e82e097df 0x33262558fba98ff 0x13b266dc1c921d5 0x33fe5f7910d0956) (w 0x2eba6c2c57119a1 0x2b26cdc1250442 0x3d47054ddb811a 0x389e29b851b1bbf)) (q (w 0x3a72cc731058d 0x12cc68781d31b42 0x14dc28d80f5174e 0x22b471385370246) (w 0x389e0678bc49b43 0x395a645c79f1915 0xe343df4e5d8442 0xaec63f881a9cc7))) (q (q (w 0x36866d0881698ff 0x3a5e07a85711d99 0x2d8a378caa10de1 0x9e443882bb224e) (w 0xd641b68a330de2 0x31742fe85711d2e 0xea439d857f116e 0xde442b43598b5e)) (q (w 0x18d42e186f190e2 0x12c426b435986b2 0x215e074800e8b87 0xc3a74bcd411105) (w 0x6ca753c6830d22 0x24c75b81ab0a76 0x3aa60fb82e88a77 0x3ad636283a51ca5)))) (q (q (q (w 0x35b269ccd39061d 0x28643114d6d8ae2 0x3b0e033902c9433 0x243440a844f09bd) (w 0x6dc57748158d8a 0xd7c5e28c82921b 0x234a577c9830d12 0x3edc3a54bc58952)) (q (w 0x2202641c0d101ae 0x2ed40074ec99cea 0x320c3ce4ecd8a6a 0x5240a6837706e6) (w 0xaec0888f99224e 0x21f46a088b29907 0x146c2588dc29da7 0x11b46f084329dbf))) (q (q (w 0x158c28d81e90ba6 0x146c0f48eae88db 0x146c0ef8eae9bc3 0x3bc636988709dd3) (w 0xba2369c6d310ed 0xd7c4c181ff0d16 0x297e0f28a5e9307 0x3f04524837121c1)) (q (w 0x37842364efd8222 0x147435a446d8ac6 0x158c0c0895c8d6b 0x37862bb84f08303) (w 0x1e7277ec1111dfa 0xbec4714f0986fa 0x3c565a28b6711a6 0x19ec78cd1271eb1))))) (q (q (q (q (w 0x30cc16e8c449e43 0x303216ec3b5022e 0x33245f74c0d86d6 0x3cc61158e389867) (w 0x306a79cc0fb09b9 0x3a8c0c988d50d12 0xd942b880f503ba 0x154e7a485529837)) (q (w 0x235279fc06b02b1 0x21727a4c5711d46 0x12ac2774f4da15a 0x1d963b287009eb7) (w 0x13b27aec67311c6 0x456c2784b17962e 0x3d9e46983f50cee 0x24c2c589190365))) (q (q (w 0x124c4178cdb074a 0x24660e3834f090e 0x23cc219864908b1 0x121c48c85ab0b46) (w 0x2e4a22cc0f50ae2 0x2e4e164867f174a 0x19dc2548e991dcd 0x2d165a288d3041a)) (q (w 0x2d125d2c1cf1655 0xa145b14b458912 0x294c1bc83410e0e 0x3aca5b1cc5d18fe) (w 0x3d9c254878b0fb6 0x40643e747db91a6 0x3d9c33984a90f1a 0x25cc06f4f6f91a6)))) (q (q (q (w 0x3d466d4f7b90ba 0x1dc0e78b2b1efb 0x16f42438493105e 0x2c5a7bfc5bb0a7e) (w 0x154c07a81db0952 0x1224249882f00ee 0x3c0918270962f 0x11cc03d817d069e)) (q (w 0x24c1568a7d0156 0x1dc66d8a811656 0x6fc2b880f5105e 0x5f60db85af1106) (w 0x3662138cc1b1efe 0x8745d54a7d9be2 0x2d8a540d10b048a 0xaec5ec8cc91e2a))) (q (q (w 0x31842b889dc96c7 0x3a4eec6d11106 0xcdc5438d999f72 0x15c407a8365033a) (w 0x6764418f7f036e 0x334477583f5117d 0x20bc2b880f508b2 0x4fc0208b631196)) (q (w 0x3dfc0ce81bf04e2 0x21742b8896c833b 0x6dc0ce8973066f 0x3baa0cec0411efe) (w 0x2d8e1fa8f6f091a 0x16f42dd8f3b162d 0x252c5b188be962f 0x21c44ee857101ea)))))))) (q (q (q (q (q (q (q (w 0x21da0cec19d04e2 0x3d453e4271925a 0x6fc417892d8ae2 0x1043688b17033a) (w 0x21744b98a1c833b 0xadc540494b90e2 0x41624eec63500ee 0x31841b14a7d8226)) (q (w 0x220a540c6d106c7 0x26144314b179836 0xdcc8214b639e26 0x3c4e485830106ee) (w 0x175420d8f2309d2 0x154c81383d30cee 0xaec2bc857d224e 0x10436888b70b7e))) (q (q (w 0x246258bcb17033a 0x15dc58b80f50ae2 0x6742bf88cb033a 0x1ea41428ce89233) (w 0x218a58bce7516f6 0x17c442e4ce98be2 0x220a48cc9191edf 0x5c1f04a819502)) (q (w 0x2e027bfc4210836 0x2e0610585d90c6a 0x22fa540c57f1501 0x13a41fa83011702) (w 0x154c21e841b07de 0x16fc15d85790afa 0x124c22c882e9703 0x1043688b8108b3)))) (q (q (q (w 0x15fc465819d1232 0x246c85b4b81833a 0x301c1f4800f0812 0x37c34286e91e22) (w 0x188436282ed1ad2 0x214444481ff01f6 0x1ba41fa89fc9f03 0x7fc7888d69117e)) (q (w 0x10442e89731ef6 0x15dc48c8b810d8a 0x43dc5d246e9833a 0x124c42e8f7b105e) (w 0x31dc43149fd890e 0x176c5c089fd0dd2 0x6742bf80411232 0x195c5838ec88dd3))) (q (q (w 0x21941d18aff1cae 0x246636290f9130a 0x82c1108b7b1189 0x21dc45e893b1cae) (w 0x15fc2bb89191112 0x39d445f4919833a 0x2bfc72b86570442 0x261643888b70746)) (q (w 0x26124fecf7d1041 0x1b14374819d0aee 0x26160ce857f1196 0x2e067bf87c31f0d) (w 0xb125d2c41b087a 0x263473485f914da 0xe8c35081fb0c96 0x26143628871222a))))) (q (q (q (q (w 0x2e942df42c58dd2 0xfbc1fa82708bf3 0x1ba62bf88ca84e3 0x2c5a162c19d058a) (w 0x3d6a4c2c3f5207a 0xf4c7c3874514fa 0xfd47f2841b07b6 0x2a041d4817c87b7)) (q (w 0x15b20bec19d058a 0x44022b6cb850076 0x3f945f78a6d8956 0x29b43a14b8587ea) (w 0x6723aac0690eaa 0x13a450c4a6d9502 0x3ac47154a1987de 0x108400b8b8500d2))) (q (q (w 0xaec1fa8fe50836 0x20bc0678d8480d3 0xf3c3ff81eb12d2 0x18d434e8a190836) (w 0x6fc03488bf0bb2 0x4fc02082bb14da 0x176c0ce82c50b6a 0x5c3aa4a1982fa)) (q (w 0xfd47f2841b0842 0x207c668885a8eab 0x25cc3aa857112da 0x28645b18f81037e) (w 0x4fc02084e102fa 0x16d40db857f0aee 0x22220bec19d058a 0x6742bf817d1836)))) (q (q (q (w 0x25b63438626903f 0x32c457884750cfe 0x87439d84430932 0x3d403b8cdb1656) (w 0xea40df88350ae2 0x22f41ed88c5103e 0x16d40db85af0d52 0x6742bf817d058a)) (q (w 0x1b441b1888887b7 0xd8e0ce857f02fa 0x12646588475093d 0x2cac10e873b0886) (w 0x231403b8cdb0c6a 0x1a441a857101ea 0x176c1b183a9037e 0x16bc354804107b6))) (q (q (w 0xb142da81b7027e 0x33a40ce857f02fa 0x1a60ce857f02fa 0x2f4461a8125153d) (w 0x15dc36889190f66 0x1a416281b7033a 0x37c485d417d8d8a 0x15c4888882113fa)) (q (w 0x6742bb817d037e 0x5f603482c5036e 0x39a41e183cf0149 0x24ec5d78bab0836) (w 0x16d448c888904e2 0x21dc2bb81251732 0x1a40ce857f02fa 0x20d2034c2c5036e)))))) (q (q (q (q (q (w 0x5f403481bf125a 0x1a6162819d0afe 0x29606b80d10e9d 0x3bb43d4801f0cbd) (w 0x3d1c10a80650f16 0x5f602183f507e2 0x15c460288f909bd 0x67646a85270202)) (q (w 0x3aca138c069108d 0x16f42dd84ed0952 0xfd43308a48858b 0x201c3ef82c50afa) (w 0x3edc7a387430e7e 0xc0406b80d106ee 0x4446b18f99029a 0x1bdc02086d104e2))) (q (q (w 0x2d12162ce970576 0x6fc37b8755091a 0x14dc16281bd108a 0xd8e0348e9705ae) (w 0x21141b185b50ea9 0x14dc16281bd037e 0xb160348e9705ae 0x20dc0cec36b0339)) (q (w 0x16bc35484e106c7 0xf6e16280690d8a 0x67427785371525 0x3edc00980e30956) (w 0xf6c0888d63029a 0x16bc354804109c2 0xb140348e970d8a 0x6740de8362833b)))) (q (q (q (w 0x13843628e97058a 0x67603485af0d52 0x14c479390a509d5 0x14dc42285530952) (w 0x10436882d70576 0x15fc79d85bb1d26 0xb16034819d109a 0xb141b1c5f1106d)) (q (w 0x12a459342c580d2 0x13b42de85bb1e76 0x31841e443db89e2 0x5b47cc8e3706e2) (w 0x2d6c0e5818d10c6 0x15fc444857106ca 0x33c7db801307b6 0xb140888149029a))) (q (q (w 0x2112162c19d0da2 0x15fc16b85371e2a 0xd8c034819d109a 0x4045ad436380d2) (w 0x5f21edc88910c6 0x13c427682810952 0x4447278e2d1992 0x112c587417d86c6)) (q (w 0x23410580b30156 0xc041b8806d12aa 0x3a6c15d8f99001e 0xd942b88a87056e) (w 0x15fc444883507b6 0xd8c08881bb02fa 0x6742d782c5036e 0x41d482783b482fb))))) (q (q (q (q (w 0xddc3a58f4719c2 0x3e6406883010abe 0x4440de82bb1906 0x218c39d8d7c858b) (w 0x5347db8013058a 0x6f40888d6313fe 0x6740be83a906c6 0x284a0bec5af0d52)) (q (w 0x1a8416483690fde 0x19dc2718608833b 0x10436887da858b 0xd8e2dd85bd02fa) (w 0xf3658081f10799 0x1a429b8363117d 0x543f9915a86c7 0x5240a784e91a8e))) (q (q (w 0x34483443db8f26 0x18321edc3db01ae 0x19dc27182c51c1a 0x1ea4215880707b6) (w 0xfd44c285f887b7 0x1042bc857d0afe 0x5f41ed848d06c6 0xd8c2bc857d0afe)) (q (w 0x14dc45f885d04e2 0x371a034c5f100d2 0x2a1c15b800f12aa 0x437441085711d36) (w 0x6f40db817d10ca 0x5f613880690376 0x6dc1b28ef7105d 0x1a40dd81bd1106)))) (q (q (q (w 0x18bc034c17d04e2 0x9c629b884482fb 0x124c78589dd105d 0x9c403488bf0b7a) (w 0xd8e6a086e902fa 0x220a1edc63110fd 0x28ac462436386c6 0x5f4437885b135a)) (q (w 0x4fc0d086a91a82 0x5f4440444386c6 0xd8c09f81a10886 0x110e726806886c7) (w 0x1a478584590b79 0x116678580688897 0x126422484450be5 0x71c2b88234888b))) (q (q (w 0x1de43628f1101ea 0x112c2bb84590bb2 0x9c422180690c52 0x1bc4465417d82fa) (w 0x5f41b180690c52 0x2f0c180417d8886 0x242c06b80d106ee 0x216c08882bb135a)) (q (w 0x4fc0d0862f10de 0x5f6034836302fa 0x686726892b1105 0x211c310892719f5) (w 0x23e434942358c52 0x1a7409e83570596 0x8d439288cb0d8a 0x176456e8e7f0bea))))))) (q (q (q (q (q (q (w 0x11640ff84430eba 0x5f443880690c52 0x1dc15b910a82fb 0x64c46a86490112) (w 0x15c407a83651c0e 0x2b7429b87791106 0x110c22c81a10bb2 0x5f40db80690c52)) (q (w 0x8d66c2882e8343 0x8d44658359066d 0x6fc0db86a901ea 0x1a40be81a11c9a) (w 0x5f40d081bd108e 0x68631788c482fb 0x14dc4c6839b04dd 0x1de42058055045e))) (q (q (w 0x3e6c72285d908f6 0x18a40be844308b2 0x3f02034c4e100d2 0x385a0bec3f506f2) (w 0x106c46983cf0942 0x174c2e684870aee 0xfd42b181e90a36 0x3ba476f8432846b)) (q (w 0x158c70c864904df 0x2bc40c085d284e3 0x158c3628723102a 0x1c8c75a8e4a8303) (w 0xd5e2588a26866f 0x9c66a082711075 0x22b21acc96f1099 0x1cc4236436380d2)))) (q (q (q (w 0x110e42383631106 0xdc4225c36514bd 0x3bf222cc5631f32 0x1cc422c446d9526) (w 0x243457744599de2 0x158c088885d15ee 0x2e4c00744e38e62 0x30447628dd901de)) (q (w 0x21c442e8c4b1392 0xd8c2b1845909c6 0xafc3a14459916e 0x1bf4109867d0f16) (w 0x116422142138c16 0x19f2221c8831e16 0x39d47f086f909ca 0x2ffc5ba44598baa))) (q (q (w 0x138c17c845889c7 0x29f466f42f996f6 0xdcc7b487990e96 0x13a61bc88ca88b3) (w 0x31fc34483391e91 0x13a45f480f5133a 0x146c0e98fe50082 0x41c64e815e8a63)) (q (w 0xd641fa84e31a1e 0x13a417c851b0082 0x146c22181810a62 0x2eb20c0c8b706c6) (w 0x211a17cc563039a 0x3a449341818302 0x49405b8b5302c2 0x21dc274c51b03a6))))) (q (q (q (q (w 0x17e627488708a63 0x3c2c1b18181108e 0xff433a8f188303 0xdd459e89250e02) (w 0x3194790460986f6 0x188630384f109d6 0x84c7ac80d7213d 0x2cf449282c507fa)) (q (w 0xdec1ba85d50dfe 0x31940858a088427 0x2b5c4e9865b224e 0x2b5c809870718ba) (w 0x11b62368862858b 0x240c25591271de9 0x10fc16e465f89da 0x7bc0a085e9188a))) (q (q (w 0x19f48259075131e 0x197c08584e70e96 0x1bec310860d07fa 0xdd42ea817d0c12) (w 0x35c13a42dd86f6 0x9d616e8001079a 0xb8a16ec0651929 0x1e543a1834101ae)) (q (w 0x3d9c087867b0f16 0x17a67708b6711a6 0x3d2a304c0d70e95 0x188659e892507fa) (w 0x3fe232fc4ab1de5 0x1882374c3f51dc2 0x34406b8b610cae 0x28cc08b8219055a)))) (q (q (q (w 0xbe446546f18672 0x84c13a42f986c6 0x20ba109c5d502fa 0x1bc41d882758372) (w 0x2fa378c8710672 0x1d2c05fc4ab0216 0xcec0f882d902d2 0x263c08b85e70eea)) (q (w 0x3d2446a80cf0c7a 0x28ca2f3c5d50de2 0x6e47a4882f18be 0xec0a5814d019e) (w 0x18845cd86570416 0x14000810f07fa 0x39d22f3c8710bce 0x5a405f46218cb6))) (q (q (w 0x1dd43a582df05b2 0xec419d90751472 0x20bc0dc83cd0766 0x4d4634853512aa) (w 0x3a7c543800f043e 0x21c42b185d50de2 0x2b4a05fc1cd0bce 0x33c0dc882f18be)) (q (w 0x82c01d814b029a 0x2fc08783fd1736 0x179c35b87030cae 0x5f443881cd0c42) (w 0x160c2c283630ac6 0x3dbc3688213058a 0x43c1fe8a48817f 0xbe405f88b682d3)))))) (q (q (q (q (q (w 0x2fe0c08f0b0886 0xf2a0bec0691da5 0x21340f48e59229a 0x5f42b182711112) (w 0x22ca0bec06921f6 0x21320c0c87d12f6 0x60413888890e3a 0x5f603490fb02fa)) (q (w 0x206c170801d1709 0x1044ae83390576 0x1bc4cd41818ac6 0x3d442789df001e) (w 0x158c0c0884d0a36 0x158c391826e8427 0x1c62137ce190c92 0x9bc41c86a1165e))) (q (q (w 0x1b1470c87230c92 0x9c4298884c84e3 0xd8c05f83710426 0x9c41cd88388427) (w 0x3864137864b0302 0x213c493815a8303 0x41c19c8d8901ea 0x3f9427181d3084a)) (q (w 0x158c2ed82bb17d2 0x60442685310a36 0x2fc0be83630426 0xbec307417d9c9a) (w 0x1cc411a41819492 0x84e1b182871106 0x3cb420d83d50e95 0x15dc2e5848720ea)))) (q (q (q (w 0xaec66e83f51fc2 0xd041bc8be91fca 0x2fa40e984250abe 0x8d61bc82bb1fca) (w 0x49405b8b5310ad 0xdc4438898d0a36 0x2dd40838160816f 0x16c1e78e170942)) (q (w 0x172c24384210836 0x158c1fa8fe10aee 0x8d40e980b70a36 0x5f42ed851b0ac6) (w 0x211c05f83630426 0x21746938882816f 0x5f61b1862f016e 0x218c5d381ff1cf5))) (q (q (w 0x382a109c51b06b2 0xde4271810712e6 0x5f413782131296 0x18bc05b80410a36) (w 0x260a05bc0bf06c6 0xda4766417d8e62 0x2874608802301de 0x2de05b88468427)) (q (w 0x8d67cc8f551035 0x3c10f88ff1279 0x6760ce802284df 0x3bf41b8844b1111) (w 0x350483c42719f32 0x1b4c444428780d2 0x1a487d8271050e 0x2922138c3630ac6))))) (q (q (q (q (w 0x3e64143cb670dfe 0x220a162c3f50222 0xfd413882c51de2 0x5f4444427186c6) (w 0xb161fa8efd08da 0x158c6a0817d10c5 0x674162886485b3 0x43ec16c88511112)) (q (w 0x9c41b1856300d2 0x3f020cec0bf016e 0x2aaa143c111050e 0x84c432417d82fa) (w 0xfd4143817d10a2 0x67413883630ac6 0x5f672680bf016e 0x35c25484690fd9))) (q (q (w 0x3f945618b671492 0x3b841fa8111046a 0x84e2cc858e833b 0x386439190e90c92) (w 0x157a11ac5631196 0x67411a4271857a 0x2dc0be836300d2 0x2e2c417419d817e)) (q (w 0x1c041a08f250aee 0x41c33882711eb2 0x292477381690c1e 0x93c4388ee107ea) (w 0xd047ac416984f2 0x107a11ac271084a 0x8d402f814b1c4e 0x128433b865b0c1a)))) (q (q (q (w 0x2dd452486ff0cf6 0x3b841fa8deb16ce 0x3f841bd85e8846b 0xdc463442c59bd6) (w 0x19c410586c30e06 0x176c773860f02d2 0x42fa0b4c87107ea 0x1ba47ac80d703da)) (q (w 0x107a16cc3f50c1a 0x1d2c17cc3d500ca 0x10941a090751686 0x196c37f82d90cf2) (w 0x9c4162858302d2 0x73411a8107021e 0x176c2b183f51dc2 0x2fc1b1819d1bd6))) (q (q (w 0x1d0a05bc0b702fa 0x162477c87eb05f2 0x292427884a908d2 0xfd40888fe51586) (w 0x2dc7b740bf9dc2 0x10ca05bc8bf1c9a 0x289c38d85cf08ea 0x5f615b8ae882d3)) (q (w 0x17c40348da1016d 0x2de22786f280d3 0x67611086a51f91 0x3f8211ac0b917dd) (w 0x72c75142c586f2 0xb662b88365122e 0xbe615487490f41 0xd66360837d0e09))))))))) (q (q (q (q (q (q (q (q (w 0x7c43ca833b05c1 0x449c10a8f470f16 0x28c45f482ff022a 0x11ec33643638576) (w 0x142c14c861b0797 0x1c6438d868918d2 0x41c47ab43cd8d42 0x143428044438c6e)) (q (w 0x18f450b444b895e 0x1d1486f8bee88db 0x12562cd84948a63 0x157e2cd8d770b95) (w 0x24e221fc43f0c89 0x2cf22b1cce308be 0x11404f4589841a 0x54c0d789610902))) (q (q (w 0x54e3918bf6808b 0x16661eb862d18a1 0x179e0a68cb70841 0xe403282bb2041) (w 0x17a60a4814f05c6 0x209202bc057062d 0x28fa310c14f00ce 0xce437a84cb0c7a)) (q (w 0x1a7c76a466da00a 0x1bc633f8bde8da7 0xd5a37cc4750931 0x100471d43578aba) (w 0x1d5c27546fb8cc6 0x4c0a446fd928e 0xff4535471d829a 0x30f43cc43fd8422)))) (q (q (q (w 0x165483347319872 0xe462347578d3e 0x1ece6798149029e 0x1bd437986c50e75) (w 0x1f7e1c789448fb7 0x5d6364835302e9 0x10aa1a9cc3319fd 0x5c5e647eb8a86)) (q (w 0x53c26684c90072 0xf430647ed8292 0x1fbe632814d0076 0xeca3f9c1011a9d) (w 0xec5044815986e 0xc0c38e814d0582 0x20565f5881505fe 0x207e434804110cd))) (q (q (w 0xef241ac01b10f5 0x93c11387bf053a 0x29245f184f0906f 0x215e1c78d3890a3) (w 0x7ac33a846d0bf5 0x11b61a182e705c6 0x2ff20c2cabb0309 0x1c84478485b8b4a)) (q (w 0x125c6f248638d2a 0x24362b284d691f3 0x2466254852d09d5 0x3dd2495c43d18a9) (w 0x9442c3492d8882 0x1b4a49ccc9104a3 0xde479546d38b2a 0x1e6e3cd84de928b))))) (q (q (q (q (w 0x19524a5c57f1ee9 0x178c3cd495d87c6 0x338c66b479b879e 0x1bcc3248ea292df) (w 0x3745f3497b8ae6 0x25d24c1c2bb01aa 0x120c742498588c6 0x26360d9869f08fa)) (q (w 0x272606a84a70991 0x23a24e9c4710819 0x1b5417149dd8672 0x159426f46d58cea) (w 0x27f62ca8b6c93bf 0x1fca504c5550b99 0x160c19147f38aca 0x3442a7874b0952))) (q (q (w 0xc8e3f080d701b6 0x2e2a50cc38f1c71 0x49c4dd4a278272 0x3643a549bb8a2a) (w 0xa643374a2b81a6 0x354214cc6230c3a 0x1fc0c44a398ce6 0x297e0678b54947f)) (q (w 0x189a486c5191219 0x146c4ef4a6b8442 0x16362c68daa93bf 0x2da536c67309dd) (w 0x373205bc687089a 0x3443a14a8181e6 0x17543058c429527 0x2aae3938db6953f)))) (q (q (q (w 0x17be6cf85ef09b5 0x15244684ad385e2 0x24fe49f84c695d3 0x1ba6032805f0dd1) (w 0x2bbe246854b0b7d 0x2aa019c0331af5 0x78423bc0b508ee 0x2bde2be84f095e3)) (q (w 0x29c653891290fed 0x23ca587c4f302f9 0x293485a4b278b4e 0x187423f8500949b) (w 0xfc0a64b2f8d46 0x11c42854b3d80be 0x2d560998c14968b 0x15bc2ae8af10865))) (q (q (w 0x1a8c20085928adf 0x2bc611090028b27 0x2d86131825d0769 0x2d8e02f810d0299) (w 0x202a5bdc3711215 0xaec6f94b858bb2 0x43c02e82a89727 0x1e743ca874b0f46)) (q (w 0x2e661da83b104fa 0x64a1a7c1c7069d 0xbfa1b7c18b06de 0x1cd41e34b5796ae) (w 0xf8621b83e0974b 0x13625d3c5a111e5 0xfa48ae4bab8aba 0x277e07a89de975b)))))) (q (q (q (q (q (w 0x48c5d7c51f1bbd 0x3a607c80e9001e 0x4740e98dff02c5 0x3a628f80e9175e) (w 0x58c26c8029177d 0x77c2b289df1a46 0x277e32b8d7e81f3 0xef25d7c5171695)) (q (w 0x20de27d88371682 0x8225dfcc271985 0x49c28542098562 0x17dc2278ac69787) (w 0x3552563c2010bea 0x93c3fe4bdf880e 0xcd619a8a108ffb 0x1032508c2d30199))) (q (q (w 0x142a5f1ccef1bde 0x1d125f3c1390d4e 0x34625f7c06500be 0xf442664bf78d4e) (w 0x11c447d88ea97fb 0x6f437148fb88ea 0x28c00c814e97ff 0x12bc280401980c2)) (q (w 0x15d4051c6990a1e 0x111e2238cb10862 0x142a2bacc4119bd 0x54a183c691060e) (w 0xf4456c41538b2a 0x1d963b2870495b3 0x122438084650835 0xf41ff47018b02)))) (q (q (q (w 0x289a602c41b0846 0x12242dc4a278392 0x251a60dc581182b 0x278c18c86d90692) (w 0x90a1a4c6b911b6 0x3e0a104c2450412 0x131a619c5d90c6a 0x35e261ac0d9179a)) (q (w 0x6f46ce4c37880e 0xd260de83489883 0x1a9c16881330625 0x311e03a89d69887) (w 0x2f5a625c6a30a09 0x3fc4824c558e72 0x36c47828d96920b 0x319609b8c3698bf))) (q (q (w 0x6b21a4c3490b75 0x2344aa8059217a 0x3e8a02cc1c9026e 0x96c1d9455d8aba) (w 0xde440a8c4118ef 0x6ec47e4c83837a 0x32560b68e5e91fb 0x2a8a658c08d0161)) (q (w 0xabe15782b509e6 0x319a551c6cb1b71 0x96c40a4cd187d2 0x394c14e8a0499af) (w 0x329a66fc6c50e32 0x12bc2878d5d18be 0x33a609b8dc099c7 0x13e627a84f90e3d))))) (q (q (q (q (w 0xfaa677c29d0cdd 0x2a4a1f5c02d08a2 0x49c4914a9381ae 0x158e22e85629247) (w 0xa3e1938267051d 0x33ee6ca8d130a0d 0x2c0406b801512d1 0xad41c4908a99ff)) (q (w 0xa2454242b58392 0x3c9c46d87652196 0x32ba687c6b90b06 0xc5a23cc40b08f2) (w 0x1a941138b47053a 0xb2419382ea968f 0xc9c0638b94864f 0x3045ca40c5818a))) (q (q (w 0x1a4c19583311342 0xb242ec86a5018a 0xbbc07780308183 0x95410285f504e6) (w 0x30416485d9044e 0x3141648942818b 0x9cc17740c58d4a 0x2d1a063c2050bea)) (q (w 0x3140638255025e 0x30616485d90182 0x31610380311719 0x1764352822b0641) (w 0x314060800f0592 0x3a062c2c90bb2 0x81e007820715f6 0x3042ec861f0456)))) (q (q (q (w 0x17da113c6a5018a 0x1a4c10280c7099e 0xc5c5a087130736 0x8ac4058055168e) (w 0x30416485d9040e 0x30611386a5018a 0x31635284072161 0x31e0b785911e51)) (q (w 0x2e22103c6cd1665 0x10441f42278252 0x8148644321907a 0x30631a80c0840b) (w 0xc5e3498713062d 0x952193c8f30be5 0x1ffc5bc81fb0f22 0x228a195c6a50c6a))) (q (q (w 0xcaa198c8950082 0x7ec09e44cf91e6 0xc5c22782cf0bea 0x18d42ec86a50656) (w 0x15426784bb1f36 0x8ae219822b080e 0x11446994317801e 0xf5c520432b88ae)) (q (w 0x11a429689f888af 0xebc382870304fe 0x278c35c8a170882 0xb3c4d244bb8686) (w 0x247422089f6899f 0x14b435c89e30db6 0x236c23486b90dba 0x1b3409e4791929e))))))) (q (q (q (q (q (q (w 0x48c79f47ff8d0e 0x2e6c70689249017 0x250e34f89fc923b 0x16ec2de85431e79) (w 0xcbc18049f79e76 0x1c8c66f432f85fe 0x30d426649fd8ad6 0x34c06c874495f7)) (q (w 0x369c38f40d3a1be 0x2a125a3c6b70ce2 0x24da542cf891816 0x24ac3a58a5107aa) (w 0xf5632d8b430f3a 0xd141d7825d0db5 0x307c30182fc926f 0x160c1ea84e50582))) (q (q (w 0xfd446d8be909c6 0x12a41ea44e39fca 0xdf437f8cc911a6 0xf561fa8fe509c6) (w 0x24ac528843b1d05 0x236c144894689c7 0x1bfe31a8adc89cb 0x2b2a56ec5972091)) (q (w 0xd6c7544acb83b6 0x2e260eb8ea486b7 0x5d23efc1390fbd 0x12d42c641758712) (w 0x23ee2d288fa8b1b 0x2da25c6c6a71901 0x18c468845738ae6 0x16ae2d5898c96d3)))) (q (q (q (w 0x2cba4c6c0ff1759 0x11cc2234b2f8802 0x81e3438206888f 0x25ea239c1c91715) (w 0xfc457b497b8d8a 0x24fe1eb893e95ef 0x132157c1e1055d 0x1a94535404d81a2)) (q (w 0x1fbe31587ee94d7 0x230a336c0db0cd9 0x40dc2364b8b8c5e 0x37da5cac01b0c52) (w 0x13148b18a590c7a 0xdba5cdc343079e 0x3c925d6cdd51ee2 0x341154c35868a))) (q (q (w 0x10b42ec8e451b52 0xe2c38c422b885e 0x77c5d6438ba246 0x220c5ca80cf2266) (w 0x17cc32687ff0716 0x232434e85d90b5e 0x1d7442e86290ad2 0x6c0208f0b1c9a)) (q (w 0xaec89689908717 0x4f412b836710ba 0x62c0c983390652 0x128c4a680cf039a) (w 0x3c2c2ec85db0c52 0x113400d88711c9a 0x12f41c583cf07d6 0x18a47858e4d0456))))) (q (q (q (q (w 0x8ae2ce84e10036 0x2532194cbfb1c89 0x10440b785591bc6 0x167411588470866) (w 0x18a41f78e3b0cc6 0x6c7268f0b0bb2 0x3b6427588dd020e 0x3c2c726832910e2)) (q (w 0x282a194c01b0946 0xe2e2ec8da90012 0x102c2198051139d 0xae407e8cf080a3) (w 0x28c417e800f10ba 0x187c0d6820b02d6 0x144331847d080a 0xdc442c83a503f6))) (q (q (w 0x2c9408381cd1642 0x21c434e85d907de 0x8ac19485770716 0x1043148f0b1c9a) (w 0x14600d84e1097a 0xae4202cbdd19e1 0xdc451882fd10ba 0x4f40fd8aed035e)) (q (w 0x3c2c2ec8629126a 0x7fc202413d9c9a 0x3c2c15c82bb10ba 0x734083813c880b) (w 0x87433184050602 0x188c71d820b0446 0x15dc1c5887100a2 0x176434e822b0652)))) (q (q (q (w 0x12f42708f0b1c9a 0x14600d86290082 0x1f2c86f81650345 0xdf42eb87d50eea) (w 0x3bfc20282fd0cfa 0x176c251820b043a 0x36a443886b90bfa 0x3c2c2ec862909c2)) (q (w 0x6c02088c91c9a 0x596868867c827b 0x93c3ae81ff1cc1 0x59415d840510ba) (w 0x21c409e86fd0b06 0x176c31484e11b52 0x39342fe8f0b0bb2 0x232483786b9209a))) (q (q (w 0x4f6251801b0082 0x17643ae81ff163d 0x21c409a8c5a8347 0x21740b282b90576) (w 0x88c37e85830346 0x4134837813d0012 0x232c2ed85fd0d72 0x12f47858e4d1192)) (q (w 0x6c31484a30082 0x160c3b2405180a2 0x4f686088110856 0xd1c7f782611435) (w 0x1aec29686dc82cb 0xca6020888e8457 0x53c0a6810d1741 0x1016246903e8717)))))) (q (q (q (q (q (w 0x17c6098c571ac5 0x1f3c215838b00ca 0x151c2a08549037a 0x1d3c5d0900e8823) (w 0x13ae1c5806500be 0x15a62b5836b0325 0x221443c805110f5 0x17ce095800e8baf)) (q (w 0xc6e18d831905fd 0x19362b285191555 0x1aee34f85951b55 0x2242076c0ed1ba5) (w 0x94237ec04100d2 0xa7433547759aae 0x4dc20181b3090a 0x118e231906c8807))) (q (q (w 0x1186230845f128d 0x183a335ca3311a9 0x107a447c2810512 0x28221f0c42107c2) (w 0x65c38c494d8b22 0x5be0b7853c9323 0x2a8229ec6071291 0x2cca25cc2450972)) (q (w 0x1544fa447988f2 0x11ec04c829d0816 0x337422c49cf9682 0x1b2c2d1871888b3) (w 0xfac0fd836e8b47 0x17645d68d330bea 0x282609f852293eb 0x3f822b6c0390ad9)))) (q (q (q (w 0x2a861fa857f1a52 0x3e4a405c1cf1015 0x133426484a5094e 0x48425b8b969557) (w 0x33fc4f94b1f8a2a 0x1e4c4088f8893e7 0x3b948158aa9042a 0x2a12590c34d063a)) (q (w 0x1ae44a7833d1552 0x96c590825b06f2 0x302c641810d13e6 0x31041bc8beb1372) (w 0x15c463e49f3837a 0x2c863158c50950b 0x13346a884411799 0x2e843e44b2587ae))) (q (q (w 0x19047e78fee8f93 0x13962bf84e4972b 0x1ea45f783bb0841 0xeee33088071012) (w 0x108a330c40d1669 0xbfa403c3d3187e 0xf9426f4afd95fa 0x2e5e515879c966b)) (q (w 0x10aa2e2c5c50db1 0x13ec7224bfb89d6 0x110e37b82f30886 0x3f9a61fcccd0e9d) (w 0x3146402842b0c8a 0x291262bcb611fdd 0x1c7a522c25514c6 0x1cf262dc50b0c36))))) (q (q (q (q (w 0xfac13b4c818d8a 0x32be24485bc9907 0x183a038c0f100e1 0x223c1d9827b04fe) (w 0x16e421d86d89993 0x32dc306443b8a96 0x19ec25086770602 0x32de1bb87488c1b)) (q (w 0x108a678d0bd031d 0x4346c94d1180ca 0x2a8e2188aa29a27 0x161c2d68ba10fe9) (w 0x74c6fc47f59892 0x34665e684ca9743 0x217223ec47d2011 0x10f4545435f86be))) (q (q (w 0x349e03488c89517 0x2cca694c10919c1 0x377426b4d41880e 0x1b2c38c4d4f8ac2) (w 0xdf419246cb8d3a 0xbc26aac6c10582 0x290a26acb7f09aa 0xddc82d4d578d06)) (q (w 0x1e0c3b180e117d2 0x1d8e00e81f50f0a 0xca21a9cbd906a5 0xabc6e8432980d2) (w 0x6f40a742af89e6 0x35de0de814c9ad3 0x3a057c07b015d 0x158459a4c37986e)))) (q (q (q (w 0x35e61648e1c8ac3 0x2a8a6bdc60714d1 0xa541164aa38b3e 0x5be2c8816e845b) (w 0x59446d843b1c7d 0x28bc14542958d72 0xdfc141865b041a 0x361667f8c129aff)) (q (w 0xe0a6c4c069102d 0x1d4c3dd80d71f62 0x12a41fd843b0f96 0x13b432f84f10ce6) (w 0x444180820d1f32 0xcfc610465f8576 0xc6c1408ee28ea7 0x1c7a3ddc30105fe))) (q (q (w 0x167c701496d92da 0x326c3d94c218d3e 0x326e6c488c88f67 0x25c62158f8712e1) (w 0x12060d784810355 0x1d1a6c9c133001d 0x14444c474781b6 0x11c1864d97914e)) (q (w 0x1444484d9d8092 0x9841734da1913e 0x22326d3c3471fde 0x227a6d4c89b0036) (w 0xca444e46fd8dfa 0x36de2a58ffa8653 0x217a6e0c7290cdd 0x9ce46f85f504e6)))))))) (q (q (q (q (q (q (q (w 0x239a42fc0550365 0x114c69948df8676 0x2b6e6828ada91cf 0x34164648fe31125) (w 0x211a532c1bd14c9 0x15248b14d059a0a 0x2b6c22188369a67 0x17641108f5f1c8a)) (q (w 0xf9c21944438c66 0x226c29b873887cf 0x110e2218870906f 0x1a3c40684fb15b5) (w 0x408c387830f15b7 0x3b5c70482210d2e 0x2b6c1864dcd8c6e 0x38241108697061e))) (q (q (w 0x8846a44adb8c6e 0xa745a08cef08fe 0x22826a4cdcd15b6 0x194a6e8c7390a6e) (w 0x37c17484d304ca 0x37e29187391ba2 0xa3c17482650a69 0xa745a0880d0d1e)) (q (w 0x99631b8adb1b9a 0x23241518fd715b5 0x217431b8ed70e5a 0x37c132888309a7) (w 0x88434b8387051e 0x33bc2168e091dae 0x2d04406868f0d0e 0x110c6e68adb053a)))) (q (q (q (w 0x104a06fcd490c6e 0x37c7b68245008e 0x20343478e1b0442 0x373456d829d1682) (w 0x1a3c70d81250c6e 0x373414e8b41101a 0x20fa06fcadb0c6e 0x1ce441b85371fb6)) (q (w 0x94564888309a6 0x4bc5728535167e 0x3b5c11082a3070e 0x2b6c27d812506e2) (w 0x99634b86371c12 0x8841328f6d0825 0x8fa132c0550c6e 0x992135c26704d6))) (q (q (w 0x26bc1de88f50746 0x18dc1108adb01be 0x99610e8f0c81bf 0x30fa1c3c7290ee1) (w 0x10ac0a480d701a2 0x6ec2de43bd95ee 0x134e7a081168887 0x174a06fc0df10e1)) (q (w 0xd143cf4653892e 0x23d65aa8c36906f 0x142a56dc571194d 0x357261bc4010b4e) (w 0x2ddc0074c3f933e 0x10457088c89a93 0x374606d908c9b9b 0x374e0208e8d1191))))) (q (q (q (q (w 0x1fc2560cac10489 0x68c3ae8df50052 0x18cc2ec86970d5e 0xb3407782ee8347) (w 0x1c4035800e8ebb 0x15e4372407182b6 0x874155823e8dcb 0x10042d380a28fe3)) (q (w 0x12bc28784d68147 0x21740808cbc89af 0x37662878b4a997b 0x40422a8b830c25) (w 0x377661f8c988c27 0x2cd6219899f1669 0x3e641bb8a8f0601 0x34415d81bd0222))) (q (q (w 0x220c06f85fd01ae 0x220c06f81111ac6 0x377e7ea80de951f 0x1422321c6430dbd) (w 0xfbc6f04de386e6 0x9941d287ff0e3e 0x184c22a81f70cca 0x37c08886370d2e)) (q (w 0x16bc6ef80cf0a46 0x21745a5813f09c2 0xe1c4658883151e 0x288445b42659196) (w 0x21523ffc4a30c27 0x2a3e06788559a46 0x11344734d23838e 0x17644fa8ac71416)))) (q (q (q (w 0x71c0678a21116e 0x18dc16b83431626 0x113644184bd0da2 0x113442e811f0c25) (w 0x12f42518549108e 0x211a226c3870da2 0x1a5c22686139532 0xfdc278444d8c6e)) (q (w 0x1bac07048e7822a 0xd8e13d836293eb 0x184a54cc5a9177d 0x1d2a309c6370d2e) (w 0x449c7b48115003a 0xc0477f82e105c6 0x1d426efc2bb1462 0x339e399875199ce))) (q (q (w 0x232a690cd211159 0x184c06f82f7089a 0x2282226c8a11a42 0xfc4c14d218082) (w 0x37a452982e51307 0x23226f0c2bb06f2 0x184c2268d219a42 0xbfc4c182fc889b)) (q (w 0x186c3fe46138576 0x392230dcb411c66 0x186c14c47fd8672 0x11345d788468c37) (w 0x17ce2f98cc2889b 0x17ce2f981211985 0x2eaa4c1cbcf10b9 0x1ff45e74b418962)))))) (q (q (q (q (q (w 0x1c8466f47fd8a92 0x24c1d281b09757 0x24241aa8a3e975f 0x28fe075816b175e) (w 0x2ebc0c4807f1211 0x19bc14f80b08313 0x101c24f40b19c66 0x40c0198e7a853f)) (q (w 0x78c32940339812 0x62c03d849a8ca7 0x10443d449b95da 0x1cb408f4aed90f2) (w 0x113409f85230ee2 0x21740d18b4b10ba 0x68e5e98704823f 0x2f3e5a585131159))) (q (q (w 0x11325e9c6370d5d 0x28265e78b4b1412 0x128c7f980d31441 0x13bc22683f707e2) (w 0x37c22684a30222 0x1cb45e940d39142 0x22dc34b80d31192 0x224c5e7811f1412)) (q (w 0x21f4289887a81a7 0x198c2d28a04823f 0xd561aa885c87e3 0x2d2c06985191159) (w 0x188c4e7861e81a7 0x3bc111800e89df 0x2dfc0c28e250206 0x38da077c7f11576)))) (q (q (q (w 0x72c49083c315a2 0x1a1c347835b139f 0x25f446c800f1f06 0x113409f852306ba) (w 0x18dc06985af1696 0x2ddc25c435b90ba 0x3c12982ab0d1e 0x4044be818505d6)) (q (w 0xe1c07781fd06ba 0x21741ad86970c6e 0x99437b873881df 0x3bc34b86370d5e) (w 0x4fc27085230be2 0x2d2c06985af089a 0x1014215418590ba 0x88c14f435b89d6))) (q (q (w 0x2b0214fc637001e 0x3e0c29144b98446 0x1ce22f8c10117ba 0x39b40074a0986d6) (w 0x9147cf8739080e 0x199c3328f6d0c46 0x17c422a821d0526 0xbac3328a088be3)) (q (w 0x4dc7404a0988aa 0x16bc39c870d1577 0xde454684b89583 0x148c56087211196) (w 0x2824067810117ba 0x17c4343868f0d1a 0x16bc5a5813f01be 0x1a5c42e86af01de))))) (q (q (q (q (w 0x113406981bd0c6e 0x3ac14f85228973 0x113409f810101fa 0x34c2d78b4b10ba) (w 0x1ce427c88a0853f 0xbac1298f7306d6 0x1a3c14f84551592 0x2d2c25c80a90d0e)) (q (w 0x61407780d30b5e 0x18dc34b885d0d5e 0x2aea0c2c0ef1106 0x1c3c3378bdd08fe) (w 0x1a3c343829d1412 0x40429144b98d1a 0xa742f884550972 0xdac1d287388973))) (q (q (w 0xa7c347845505d6 0x18dc35784b90152 0x2174226813f0d2e 0x3bc06985af1696) (w 0x66445040d3830a 0x113409f80d305ae 0x6162b5866c81df 0x224a0ccce010a15)) (q (w 0x1156077829f8a1e 0x4343a28bef1601 0x1e6432e87068973 0x6f425c8ca30f9e) (w 0x2ff225cc10906f2 0xcec1a084b90a8e 0xde41718315137a 0x220c06d82bb037a)))) (q (q (q (w 0x1134069845517c2 0x3bc28988ad01be 0x12e62d48cde88ab 0x12e44ee86251389) (w 0xfc422680df01a6 0x3bc22a88cb0e42 0xfc451a44b98d2e 0x1a5c22a88cb0e42)) (q (w 0x329466f452381de 0x232c39084b90a46 0x1a5c077850f08aa 0x410c13c8e2481df) (w 0x2d2a22ac5fd0416 0x28c61f40ef81de 0x2322051c4af0a1e 0x3f8c44144b981de))) (q (q (w 0x148e25c80d3089a 0x17c62918dd910f1 0x232c28780a31531 0x224c81c80df06f2) (w 0x12e422685230be2 0x72c0d840a381a6 0x2c540da41b1962a 0xc04518810706e2)) (q (w 0x120c33386230416 0x4fc30d89fb08fe 0x148e2d782bb05ae 0x41c17f83710361) (w 0x11fc24186671972 0x356c3f841b18576 0x3704719824f0907 0x148c30a86170362))))))) (q (q (q (q (w 0xb5c22680df0d2e 0x18dc5a58dd901a6 0x87415584828363 0x2b344494483849e) (w 0x1e415b823f03d6 0xaec16b813f0412 0xee41e08d2480f3 0x101c03c8f6d056e)) (q (w 0x120c24f84fb09ea 0x114c7b8407985ae 0x91c13b80250ca2 0x68a012c1f90106) (w 0xf0c00783710262 0x72c4e782b1004a 0x1e430c822309e6 0x1a1c16b84830d72))) (q (q (w 0x662012c68d0d1e 0x82c34682bb0b4e 0x2a401289fb093e 0x16bc09f86970362) (w 0x37c06986371696 0x376422688cb0972 0x961c3877101de 0x6dc0a780671805)) (q (w 0x20e1e180798752 0xa6405884f51a05 0x72c098816b088a 0x3c505842d0656) (w 0x30cc5a58387158e 0x37642d780ef0d2e 0x946a186330bb2 0x1dc2012cbcf0146)))) (w 0x9445040a38e66 0x2a60688148804b 0x58c7a7169d 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,1026939476591943827),(12,2951623180726640427013),(13,66527433515093),(17,125906699346101),(18,16711999574),(24,8560320698774942154901),(25,990910679572979845),(32,16979255381),(34,537323407446474332455985873033),(38,29139474259987),(39,113260906021007),(40,123703179010133),(41,9076770979996205637767),(43,74356280566225577106915463),(44,8191322751508308623495),(46,144128933447737351),(52,139102516093015),(56,65287897906426778783727761),(60,106113676812308),(65,7121298999746991693844),(76,9076838540038198648975),(81,136904701649089),(82,1842001386330562566),(83,140754602696857),(84,238708374114582547),(87,7674638247921714266245),(88,30226466282644251840389124),(91,1139535514053419196),(94,155037179535383),(95,38085000704551694606196761),(96,127008962437301),(98,8560329705974398378119),(99,1013430322749120654),(100,100067639189659),(101,959364587232329875),(105,16711999540),(111,16711999542),(113,3099287203109908037636),(116,136904298897561),(118,120960776315027),(124,1013428677709602964),(139,30527775292244086690578438),(141,3173083187703512612868),(143,9187455935386055524416),(158,15053115177380602298444),(168,79171347513376),(169,9408979014756534509774),(178,572025875844210733),(180,5192928275965131871069693434904736),(183,137454054760658),(185,9224371956932157210771),(186,1139516821147631763),(190,106115624304785),(191,549712177088217122676359151752),(192,33249297426088228964261943),(194,5192923324200620761950114122473497),(195,30829859164184106292781062),(196,631416522355323563336361214097),(202,1035933475532513344),(205,8301732974134400450693),(206,127006345191605),(207,563003285842878496),(208,1144040757646008425),(225,1107991623890297013),(257,12148121733),(258,9335083949869669720237),(259,9408970008105223291046),(263,1315106070867517444),(265,140202833862860),(267,7674633752568625463432),(274,855784546259615879),(275,1040432131183157383),(277,68725852823612),(278,1035932929870848134),(279,127005875413142),(282,3099161103420054618116),(294,220455974060076),(296,3542202753600629358668),(306,9187518949497022111769),(309,127556033814694),(310,468429890140667909),(311,140200014659716),(312,3689641581156839342086),(313,70126147164342885387813012),(314,79169199546393),(321,30239925592079),(323,38387232159450402956697625),(327,12819341489),(330,314474552489441285133971152949),(333,84023517582450822507331602),(335,136903762042964),(339,292766964148076561),(343,66498041373285356730941576),(346,869292044929081486),(354,4685936917166730780727),(355,9445872497404247769248),(362,633902377916805766566206816407),(364,9445872501803636498580),(365,1148557009912299708),(366,468429891281559557),(379,4686035998007800537143),(380,261235719509737488),(386,999917329071923353),(387,74357129229051205103542439),(390,104465886920854),(394,382835107532316694),(395,5172586446448372684998147017162884),(397,33539064520726),(399,972878135564640407),(400,1139528367697231896),(401,8214690355266556165292223898001429),(403,71335183677961896652873934),(404,1139536064412590180),(406,4649007398023202455628),(407,10847144912743133528070),(408,1139547059529613432),(409,136904768676053),(410,76776087812551869449257115),(411,1148557008301686995),(420,38388006895683750760710169),(422,4575067281746565644332),(423,122060555886739),(424,1153060609606770876),(425,232759024621528839717696741380),(426,12685000756),(427,17114554581),(428,69825297080375),(429,29319771922436878177140761),(431,139101174472756),(433,2069055869756940962659333069742119),(439,623988277804270929959900577932),(450,4648863265240792809516),(453,15089819488501457166344),(454,106115691372716),(461,140200551833772),(467,628940642424331268322118254734),(469,125358352932996),(470,314467903286734918135088365612),(475,100617327526020),(477,2555858464184223903071264458350610),(478,240187571662380874023208951830),(479,33551491892913852274630695),(482,3136266277794537988117),(485,131407076188334),(486,77380661294731186580938902),(490,314474553005995162341541863468),(493,1026926276277772352),(494,139103322218702),(496,97926828761958441661038596),(499,1031444175261311109),(501,14228693133),(504,77380661434359820211380431),(510,463918594066161671),(513,5152301558848911588035202412298375),(514,53332018831392),(519,77380661434362018496241847),(520,29319882602901321105727513),(521,100615448477828),(524,472924695621173257),(530,247607655189311302961954177030),(533,224306412503116),(541,563017030140936269),(543,1639370194458026028),(545,436900846270357521),(547,76171514123198172359172303),(549,9076811516241478590662),(550,16711999512),(554,5152341175953073646033802717618182),(555,486445941139406933),(556,2089303610390326816050881071562756),(560,69827377635407),(561,69827377619015),(563,38387453479846891496267846),(565,14905541204448148553760),(566,70126147029208501911461908),(567,161084493905996),(569,999899734134145169),(571,7637744768020833730696),(572,347129557624270270462335984005355933057158),(574,15436669071),(576,932349587209011350),(586,8302025743848468381841),(589,66498631745681099364401285),(590,15034097808),(598,14351972260597132320786),(605,4686036000755103023157),(615,860288146155643045),(617,250090184470570408414202241044),(618,70126147123832480853303460),(619,1121517267924459716),(625,572025879132741702),(626,572025878663061551),(628,123709353812121),(629,1842018980529963033),(631,5152341175953073646125073592271008),(633,12953559214),(636,77078245444445487419154622),(641,999917878962077846),(644,562985691710447648),(664,309513120224451282288920018948),(666,12819292332),(667,1139537711398584407),(669,42207532655818064223487422742362464392),(670,38387195225429858958237718),(681,4575211414528975290444),(685,139103053717710),(686,986405427121127564),(687,68010194893606654997430422),(688,8302007727800557142149),(689,468430991934496847),(692,9335065910729732423820),(694,47832446869511),(695,66801010715975157009186952),(697,1153060606586601646),(698,3837386691972967055367),(708,4058752127208975163439),(709,936832844864536709),(710,9076811514592278274183),(711,1148541615004565708),(713,8523409190731657134287),(716,59380540940373),(721,1153061708849963198),(725,9408807865323961450646),(726,37480242588286357860892692),(737,990912329042010308),(738,309521886043722883689045409836),(747,9150598488138068787264),(750,1044961021859954869),(751,37782953708079925550268453),(752,3726688205987186515988),(755,4990022472863264538348699038982152),(756,3173110225794890932244),(758,139104932864213),(759,8597155632980245651604),(761,8523395679932774555780),(764,123709353566262),(768,1067410293070004260),(772,14942101404230292226054),(773,468430992672546863),(774,609133602643964089856338354214),(777,25995041347460474903658517),(784,7822068051780827291668),(786,1148557009912176828),(801,563000536124063789),(806,140204444491989),(809,9445746396616225038481),(815,20937876489857849469331680205572841497),(816,609136020865056176677292982406),(821,1139548160517644462),(822,5192923322689463487431827654090777),(858,1153058409375506585),(861,9408852906269715611783),(865,9335178527112722571438),(869,9445881510652762874046),(871,720660063086346386),(873,1148557009174143191),(874,563017579627978772),(881,563003285440167968),(882,53332421566486),(884,31435871780660138572193801),(885,1324114371378864147),(888,1130522268155822230),(892,131406673617100),(893,9408884439714182652111),(894,1139537163924217958),(895,127008962683013),(896,4686022491057880162372),(900,136902151168150),(901,118761685459092),(909,1153061708313116862),(910,17593863946245),(914,70126220505421030774726681),(920,14610384306913283522592),(927,213856219611140),(928,999903581619536019),(929,216055242866692),(930,218254266122244),(931,414377898519330841),(932,213858904293420),(933,222652312633348),(934,572010485164728400),(935,224851335888900),(936,17181712577),(937,68725651234869),(938,31435871731116694447521808),(939,1148557008301646014),(940,3350799),(942,959370086870974611),(943,3252501),(944,1004420927289540672),(945,2028456387321843234921523731169301),(946,13503588686185123004494),(947,3186967),(949,3252503),(950,4686035998007800537120),(951,3318039),(954,29017724939481407440912404),(955,3350811),(956,1139538264443338925),(957,3318049),(958,314473646016437503046470606892),(960,3219749),(961,3252517),(963,3350821),(964,3186983),(966,3252519),(967,1148557009912430812),(968,4686036000755103023164),(969,3350823),(970,216057927548972),(971,14646976032994075500562),(972,217707194990636),(973,534854477731978009061391564837),(974,222105241501740),(975,224854020571180),(980,216060075294796),(981,220458121805900),(983,4575080794195117850668),(985,30528956027997583424299028),(986,138554371514557),(988,9076798001594171441302),(989,37479061866044756433608726),(990,3350847),(991,1040435979809554582),(993,3252549),(995,3252551),(996,252565763055637102942576877574),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,14757823148216879308818),(1001,15052948535398095282194),(1002,218259904036963),(1003,224307217989731),(1004,9445881521098123124919),(1005,76473708738658527365038268),(1006,490925348289396781),(1007,118210453495986),(1008,3318109),(1011,3318111),(1013,15053106167432971141196),(1014,27808430148951556166459412),(1015,36573806527539157284364295),(1017,123709488275637),(1018,1382787776889336104761167875889102554633805830),(1019,17181450428),(1020,567041827846159126976353247292),(1021,18135842856281024290144260),(1022,54708505492010290637348932),(1023,125350500294741),(1024,2990429),(1027,563007134804582408),(1029,84122572824711),(1030,1044962122311188663),(1033,1153061709319733421),(1034,19647332212725034982252566),(1035,16980279383),(1036,9445881522747994841308),(1037,32989040254996),(1039,1139528367697477686),(1049,4612140935321771057205),(1050,7896071221203576725568),(1051,15089999637986056552494),(1063,139102718173331),(1064,5192928283521803164900275335512086),(1065,32989308690452),(1066,118757994471572),(1067,74356059173768741388066903),(1068,17114325164),(1069,140202699579596),(1071,8191250689517230866567),(1072,7084121729289591103513),(1073,9408979025202230313134),(1095,468430990793498671),(1129,56631157776466),(1130,1139548160517644476),(1131,1107989974220185750),(1132,12617949317),(1133,69827377741886),(1134,51682885672982),(1135,382841706414252057),(1136,563009333223923780),(1137,69825297276990),(1138,108313439240333),(1139,51682885427207),(1140,382838957366747161),(1141,9408812373322977894598),(1142,1747451633954234372),(1143,3689546993467687747588),(1144,77380661434359820144066734),(1145,1031444175731146949),(1146,69823436044574058253271172),(1147,391843406298685460),(1148,1013431976446238865),(1149,9445881502405955821775),(1150,53327991848977),(1151,12282159236),(1152,436884902144081945),(1153,51682885394454),(1154,14295408774),(1155,990910679573217414),(1156,140199880671404),(1157,34088551882774),(1158,1121520016569286852),(1159,9371810785588281720979),(1160,50583374045204),(1161,9408839395470833500310),(1162,140202162692249),(1163,1153060608667197633),(1164,51133398310982),(1165,10268893316),(1166,906210194384796718875747663942),(1167,8302007728898592415880),(1168,12953575596),(1169,972895729965277320),(1170,495453140528439366),(1171,84122438541444),(1172,127005875339414),(1173,57180846399558),(1174,4021822604766240997454),(1175,53332488495121),(1176,8191178623127905370262),(1177,1153060608197533870),(1178,1148539963320828054),(1179,563017027993190445),(1180,309515538740493089512981381196),(1181,106115690905654),(1182,140200014823574),(1183,468429892758446116),(1184,140200014921878),(1185,1148541614467752086),(1186,572017630178107414),(1187,69827377872990),(1188,572017632124526614),(1189,314465485398202206778110361676),(1190,9445746396066469290144),(1191,69827377872958),(1192,9445881522749269713084),(1193,69822218338743175975985174),(1194,11611021447),(1195,572024229194113079),(1196,572025878461554743),(1197,127008022601863),(1198,9298226492169678004396),(1199,104465886920836),(1200,855768601864618126),(1201,135802303979668),(1202,84122707067016),(1203,106115355779246),(1204,30240126828564),(1205,999883789940473998),(1206,631423777755140872551546732710),(1207,468430992672677956),(1208,1010278759292085874705953980433),(1209,84122639433780),(1210,3320765255823988736044),(1211,136904298913985),(1212,1107986125593690247),(1213,9408979001010155683988),(1214,12617949331),(1215,117110606307475),(1216,117110136283270),(1217,56823350899569048402034740),(1218,28715308972093318854197292),(1219,16980385985),(1220,990910129817165977),(1221,1148522370866495638),(1222,8449568142649289932933),(1223,122105234316143551899140102),(1224,77380661420849020724846743),(1225,7305734894393693896839),(1226,609136323133165828765366542398),(1227,1153060609606779061),(1228,9445872497403912134830),(1229,972861642084778119),(1230,1139529467276443796),(1231,14832804046),(1232,103366375415956),(1233,972865490711134354),(1234,105015844151461),(1235,10402971780),(1236,945853788350218387),(1237,945856537129287827),(1238,3763527634444456501268),(1239,1071984270166769847),(1240,139100503318676),(1241,104465886994582),(1242,140204713124072),(1243,9445881522749001294014),(1244,571992890495336480),(1245,123709488152729),(1246,69825498669118),(1247,116010759012502),(1248,9335052421375286984858),(1249,1148518522240155798),(1251,46733808001044),(1252,50583239565331),(1253,9445881507353825247385),(1254,1153060609606820021),(1256,1076464776828543126),(1257,126457864577158),(1258,968358042658717828),(1259,118207768879236),(1260,131407076245671),(1261,100615582834820),(1263,1153061707440439407),(1264,6493974569610265034885),(1265,69827377725500),(1266,571992890495352870),(1267,116556621946973),(1268,84122639843460),(1269,10268876934),(1270,572025878327337013),(1271,972865490711019653),(1272,53198639719287136334233736),(1273,4685932415214894374937),(1274,5963711797206095146526712491319300),(1275,37782510954677715259981856),(1276,4095636601008770613294),(1278,1148557009711014110),(1279,4685909891719199383577),(1280,10268893321),(1281,972865490711142548),(1282,9445881522749001547998),(1283,10403127433),(1286,130307698565256),(1287,1153060609606721710),(1288,7748474768760792842387),(1289,139100905971886),(1290,999903580948406414),(1291,563017030878896181),(1292,1040437629077045414),(1293,32989040255012),(1294,125906363785364),(1295,70126220757660545743331415),(1296,55531511914578),(1297,53332622712849),(1298,16980336855),(1299,999917327058567313),(1300,9335097462319832735908),(1301,1824004580007124998),(1302,9335160511064274591891),(1303,468430989786751023),(1304,34088551882790),(1305,16980091054),(1306,16980353230),(1307,71333560125763488272449669),(1308,67626743799828),(1309,81919790981188),(1310,130300517498972),(1311,9408839376225688510609),(1312,3984965149814021595204),(1313,1107986125795016852),(1314,77077544414123640489361580),(1315,124807321936022),(1316,4058752127208035762198),(1317,9798975495),(1318,9076667379610174193814),(1319,139100503318661),(1320,69827377856604),(1321,571992890495377446),(1322,9113736533434378395812),(1323,140750441848848),(1324,563000534983155748),(1325,9445881521099734106327),(1326,1026926273861558336),(1327,972894630654484501),(1328,972894631594008597),(1329,140204578291884),(1330,4612122903328927907865),(1331,423386198426705945),(1332,4685909891719534927897),(1333,1071983720075411639),(1334,67625804152854),(1335,12953575613),(1336,2097345),(1337,83015275585544),(1338,55531511914516),(1339,70126147164337935236415580),(1340,4612068860133533720601),(1341,4686035998007666155573),(1342,1787976884513071108),(1343,140202229555353),(1344,1013409432229560456),(1345,123710025187532),(1346,1139528917520515253),(1347,990909028627644563),(1348,1026920776303419446),(1349,68727664648261),(1351,118757994471445),(1352,9076653868811292082326),(1353,1769943792292634630),(1354,88255274563518880117104644),(1355,103366375415972),(1356,1148544913069760644),(1357,572010485164728352),(1358,1153060608197492910),(1359,3837386693622905561120),(1360,6752080345311889596503),(1361,9445881518899636953303),(1362,382836208453320729),(1363,15101305038),(1364,572024229395554366),(1365,414377900196921350),(1366,125350500278292),(1367,141304358969468),(1368,141303955308668),(1369,77379997225459182223335584),(1370,136905708314840),(1371,4612100396326712680473),(1372,4612172464368527114300),(1374,68725651431484),(1375,563000536661000252),(1377,391858252256043033),(1378,8560320698774472466596),(1380,99517749108884),(1381,990895282383364229),(1382,382835108740366361),(1383,38387158331941710465277956),(1384,1126004373065261234),(1385,70427898945374173921714324),(1386,1153060609606852813),(1387,69825297104947),(1388,53332018872397),(1389,1139547609352544404),(1390,123709488275639),(1391,414379000178581529),(1392,4612122915425703338009),(1393,572010484829167686),(1394,8560329686730797146248),(1395,563003286044188704),(1396,9372080965826292457557),(1397,1121500773102297238),(1398,1139528367697559616),(1399,68725986926624),(1400,127008022995127),(1401,38387896237737305700835372),(1402,30240126844950),(1403,53332153065494),(1404,572010484829044758),(1405,27808430148951558582378502),(1406,391851654649405462),(1407,1148555359906676919),(1408,238708374114467845),(1409,968391031027835033),(1410,14295687315),(1411,1040437078246555702),(1412,1153060604975915181),(1413,4021840609816753848364),(1414,292763115857379348),(1415,106115624190097),(1416,7674638263316085088398),(1417,563000534983155732),(1419,38084963802053049397657676),(1420,1121531562716471449),(1421,136904768675993),(1422,563017030140862524),(1423,1148541614467260563),(1424,544994935452770372),(1425,1121531562716569753),(1426,32946955209650384962371588),(1427,8449613208337075839173),(1428,972895731307806868),(1429,936844940499099784),(1430,1153058410315129045),(1431,70126220951342823417462991),(1432,8117414164280642797713),(1433,77077544414117043620905126),(1434,8043753310768690528389),(1435,9408965501208202059959),(1436,9445881521099733999806),(1437,8412580035474758303764),(1438,21442624430087),(1439,9076694401208206639236),(1440,120411020501140),(1441,38387490413869084560539692),(1442,74357129229057803918368918),(1443,631423777164660360175984369734),(1444,1153027619761291424),(1446,292764215905984532),(1448,105011884302430),(1449,972865490711134341),(1450,118209782145156),(1451,38083524775852071021019158),(1452,139100368961689),(1453,12953493652),(1454,563003284902903825),(1455,17181450385),(1456,59927746158624),(1457,30238717452295),(1458,3837386685926659637270),(1459,56631157776406),(1460,544991085953859592),(1461,1148544911525994674),(1462,9076811516241478590614),(1463,103366240837765),(1464,99517480599705),(1465,14362140743),(1466,56630687973398),(1467,9076843046387410083975),(1468,9408884439714383716527),(1469,105007051874326),(1470,9335178527112722612397),(1471,124807187701924),(1472,2109618216107587199033608698953798),(1473,124806717800596),(1474,8560329707622524969126),(1475,1153027618216861757),(1476,1013423728363749521),(1477,1135033558257049705),(1478,968378385771675814),(1479,572024227247915055),(1480,1107986125795221654),(1481,562985691240636452),(1482,4686036001857030864941),(1483,25691813696313194063241222),(1484,1764730585858829741027113144827908),(1485,574473393843658247406673633301),(1486,1787976885586771972),(1487,6494006103054195196039),(1488,8302007728896579109000),(1489,56630687997974),(1490,628949711434202874278854492320),(1491,8449613206687674122437),(1492,1153061707440644289),(1493,9408979025203304317148),(1494,76171071383310059552637076),(1495,9408839372927153684625),(1496,8264952076524132671509),(1497,9445881518899099713708),(1498,12752183431),(1499,100617461858437),(1500,1026937271394050132),(1501,100616522317956),(1502,950360136756641924),(1503,1040453574210543748),(1504,5192923331761314540496532849467602),(1505,9076798001593970114713),(1506,56631157809239),(1507,9408839372378203226262),(1508,7047444454062500708488),(1509,103366241173637),(1510,3136320334185749331972),(1512,77078245408419437031456921),(1514,382843355748802580),(1515,140754200223957),(1516,423386197420032007),(1517,14646962506250328260612),(1518,12147925126),(1519,8523368657785120546951),(1521,631423777459952433327488295118),(1522,14429888659),(1523,999917328870719671),(1524,47832917008403),(1525,34088551653395),(1526,6457081081462845964424),(1527,218254735982601),(1528,53332421550148),(1529,572010485097603104),(1530,1153061709319692478),(1531,8191327264458147291289),(1532,414377897445457925),(1533,27203967239144243122667545),(1535,4612122914325856264217),(1536,140204712845505),(1538,98531291680774055686422596),(1539,1148555360443424943),(1541,69822679752751),(1542,139100905013300),(1543,1148538315932745878),(1544,117110270763141),(1545,1787959290313760772),(1546,53332622934095),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,69825498677327),(1550,68916889244808477129744544),(1551,563003834994483255),(1552,1148538315999994006),(1553,9408965508355497582782),(1554,9408965508355497582785),(1555,14429642884),(1556,69827176046639),(1557,4575283472122610548780),(1558,4575283472122811891761),(1559,109408386940936),(1560,4575283473772683313201),(1562,562985690569318417),(1563,9076838533990616522902),(1564,563000535318634528),(1565,563007134804648013),(1566,68725651284027),(1568,4685909879624235933721),(1569,118209782268051),(1570,544994935452770340),(1571,118207768879241),(1572,468430992672809039),(1573,8523395679932775022742),(1574,1153061709319692471),(1575,1135029716073300092),(1576,123315045737117300424278060),(1577,1139516820879220900),(1578,76776087826061569155571904),(1579,4686035980413802225696),(1580,77380587498732848476881044),(1581,42374213577181429352227435052864430230),(1582,69825297129531),(1583,9187478466036428349572),(1584,141295700901952),(1585,3837377684776262672452),(1586,1040450275608510599),(1587,990910129817288852),(1588,1130507972356915350),(1589,572024229395554336),(1590,572025876515348512),(1591,1004420926618452022),(1592,3099363781346339233798),(1593,108312969494662),(1594,468427692124086289),(1595,292768064733552672),(1596,5172638446277990141194655717916862),(1597,122604070346814),(1598,990910129817288885),(1599,25389656068923175989297158),(1600,9482775009797043126464),(1601,71334445664062866655125668),(1602,69826370846779),(1603,68725181653069),(1604,4021840617514677665836),(1605,4095636594410358423596),(1606,9371981942711529709673),(1607,571992890025566240),(1608,68726255476821),(1609,1139540462862188716),(1610,11879538833),(1611,140203236122769),(1612,8412688192243149996164),(1613,8322490455),(1614,108311090102342),(1615,8043753310768959438996),(1616,1824027674583752780),(1617,1783495277937418316),(1619,1121517267924459668),(1620,140202162446514),(1621,9408979025202096079020),(1622,139104932864215),(1623,53332622827552),(1624,7674638256168252833927),(1625,1031424932129742981),(1626,138000857333908),(1627,14351859657960319279148),(1628,70126220933327874010955926),(1629,6678284371163511226453),(1630,117110941712436),(1631,131407076245695),(1632,572013784035156050),(1634,117110136520878),(1635,6493974569610130817159),(1636,3837386676580475330592),(1637,468427692862636064),(1638,47830903496711),(1639,563007134804754509),(1640,8449599695888791535749),(1641,468430992874135631),(1642,3837386691975785865248),(1643,160950945708053964401347338262),(1644,68726255427661),(1645,1139531663681945745),(1646,463906499438460975),(1647,9445881522749001416924),(1648,2089231806845254059076751080964100),(1649,1121518367771648213),(1650,9799082121),(1651,16711950529),(1652,9076798001593970188423),(1653,1107989974220161199),(1654,68725584339004),(1655,139654017433791),(1656,8117414164831204016268),(1657,454914145603756037),(1658,131407076188294),(1659,1013431426489106636),(1660,140754200223897),(1661,74357424381469331744276617),(1662,53332622385169),(1663,247727118711201797),(1664,103366241173657),(1666,9298113859840010362933),(1667,1139547611433017560),(1668,140204444491992),(1669,119860794851527),(1670,1837537925454864445),(1671,314474552673895213422917165100),(1672,468418346275250181),(1673,30238247649287),(1674,972865490711134357),(1675,1067410293070250052),(1676,25692551701197325070286852),(1677,1139547611432943809),(1678,609136020532996765652402487430),(1679,9187514495383337353363),(1680,14362312789),(1681,14496768021),(1683,117106310848599),(1684,2089231806845254059076751081005060),(1685,55313042283380487756718167),(1686,1148555360443572417),(1687,123709488275664),(1688,720660063086321797),(1689,4612172460519162650677),(1690,6457112614906776092808),(1691,9076770979996407218326),(1692,74355948493304299130757207),(1693,9408965508355497320620),(1694,1121500773102297223),(1695,9187514498681872752846),(1696,631419243840523382536120090759),(1698,4575283472122610548773),(1699,1842020078028251140),(1700,74357498236005664011919492),(1701,468429893161099300),(1702,869299194305134737),(1703,77379554463064068074348704),(1704,55531042127892),(1705,77379554490089513927573649),(1706,571990141984759834),(1707,950360138837049492),(1708,9224480049372071608498),(1710,990910679573217413),(1711,8191327264456335212694),(1712,68916889258320926755881157),(1713,436884899660742676),(1714,8117526774614507036806),(1715,549493036112338997),(1716,436884899660726280),(1717,9445881505701805949078),(1718,1153060609606721729),(1719,127008694263961),(1720,441397847553171511),(1721,75323526398020),(1722,534838459649448171793478631492),(1723,436884899660742664),(1724,959367338091905177),(1725,314470321470447071964445335577),(1726,140754468642997),(1727,4685941425712012869679),(1728,1130504121851306078),(1729,3689610048812018343940),(1730,14646962521644095184919),(1731,118757524668552),(1732,16979533911),(1733,571992890830938160),(1734,69826370822199),(1735,17593863929873),(1736,633901772789642017670159401105),(1737,968374535333134468),(1738,9076770979996205965462),(1739,9371959417022582866041),(1740,720660063086329990),(1741,127006546518169),(1742,104465886683271),(1743,972894631594926228),(1744,8486515701484524347494),(1745,9408879927867479834831),(1746,562985691710398496),(1747,572025875709927444),(1748,8265105231898489978976),(1749,9076798002144061571207),(1750,130307430326444),(1751,999917878962151559),(1752,1121518367436087431),(1753,628947897455209185317934907527),(1754,9076838537839242788999),(1755,314474553005990655443782287404),(1756,77380661420849021262217422),(1757,4686035998007800373303),(1758,567041827846159105529970335794),(1759,29139205824517),(1761,1139529467276443801),(1762,139102651064473),(1763,869298093988085920),(1764,1153060607593439420),(1765,1130525566757953671),(1766,436896998315434009),(1767,37480722235160220412788773),(1768,391859900382388246),(1769,53332153114644),(1770,16913375373),(1771,126449676361750),(1773,7674566190327542120583),(1774,8412688192243150471316),(1775,30528586971505176942649382),(1776,314462765019847561098163421208),(1777,562985691509088288),(1778,1013431976446263501),(1779,571992890495352854),(1780,571992890495377430),(1781,4685864843627626668057),(1782,138554371571901),(1783,9076798003793396162695),(1784,1139531662272684177),(1789,609136020754362200886062203014),(1790,139104261497021),(1791,10268852361),(1794,1107986124788383891),(1799,1013428673683030148),(1800,140204713124056),(1801,1153058410315030681),(1802,1148524020133838998),(1807,103915861745684),(1808,923346238124064922),(1809,35735805804561),(1810,76775866388575340004229286),(1812,1148533915738488982),(1813,88255274473445787856699396),(1814,423386197419933718),(1815,84122639941766),(1816,2089249138005804045390101610545156),(1817,139654017433777),(1818,118757994471575),(1819,12953534641),(1820,1040435979809603750),(1822,1153060607929073880),(1823,38386715538020300621275180),(1824,9445854497302006997205),(1825,140754200338648),(1826,127008962560183),(1827,1842018980395655174),(1828,563003285440069692),(1830,15436030057),(1832,67103352950413652806238343),(1833,9445872513898734149806),(1834,1139532205316579349),(1837,563017029805056045),(1838,127006345191577),(1840,76170886956420411942076580),(1841,1040437629076996246),(1842,563000534513369133),(1843,16040902799),(1845,140754200477925),(1846,16980025491),(1847,8486529178192438960152),(1848,140204444491929),(1849,121504558719036),(1850,60480052568151),(1851,118209782366343),(1852,12282355862),(1853,116010624778388),(1854,1153060608063275196),(1859,140204444491991),(1860,126451958079573),(1861,572025879535558743),(1863,68726724984891),(1864,35735805788177),(1866,869298093988085913),(1868,4649079455616703496238),(1869,8117526762517664243845),(1870,557139514502138156813596590216),(1872,8191286718314249896081),(1873,8744783632612264771732),(1875,116011228913830),(1877,4685936918815998140441),(1878,1130524467044843668),(1879,9445746396616225054880),(1883,62568921720526574835605640),(1884,436884902009765913),(1885,972865490711117957),(1886,1139534415213011092),(1887,125357547167876),(1888,972894631594336349),(1889,468427692258304017),(1891,1837521980522930254),(1893,968379483134885942),(1895,1035875748755726361),(1896,454892702778163205),(1898,9408979023553500029150),(1901,114905944997896),(1902,463918596079673369),(1904,56630687506451),(1905,4575080794195117850661),(1906,33539064520742),(1907,495453140528414807),(1909,544757998046166471821327204422),(1911,54432000286740),(1916,4649011904371877331020),(1917,121502545084448),(1920,563017029335531597),(1921,468430992873914404),(1923,8301994206003069091976),(1924,14905541203348301398060),(1925,15301812329),(1927,9664471121),(1928,1148555359436914863),(1929,252559415088166880182555295750),(1930,4685941425714630418487),(1931,110016824845891427021455428),(1933,563009331411722260),(1934,1139548160517742780),(1935,9408852905719624155286),(1937,468422195505823751),(1942,38386900045993434027507756),(1943,544991085618315332),(1944,1040435979809603719),(1945,123709689569425),(1946,140204712927415),(1947,3136216737647807332357),(1948,8117526774614708363417),(1953,126452360929359),(1954,136903760969752),(1955,3763342978061292322820),(1956,76473782489599975722582164),(1958,140198000640052),(1959,1108016365720871095),(1960,17114603713),(1961,9408915964910768808070),(1966,13503588675189469765710),(1967,136904567357623),(1968,562985691240636436),(1969,972878135564640402),(1970,819738700769886261),(1971,10847153946333620658230),(1972,1819489987813892140),(1973,572013781216305199),(1975,16980287540),(1978,3542193746401240399948),(1979,30225359338372845508116486),(1980,9445800424966601416864),(1985,1044962122311327879),(1987,1783478785128718412),(1989,100617327837351),(1992,8560325178182092259462),(1994,1022421581635739802),(1995,631424986976103888759909777558),(1996,391847256133115929),(1998,572025878663061566),(1999,117661570228361),(2000,9076870068535266394247),(2003,9076766458802244731033),(2004,382835107062530056),(2006,9408965514403885097150),(2007,8301994206003068993669),(2009,423386197419933721),(2014,7969961814378463568008),(2016,391851654649405465),(2019,454910295165779973),(2022,1315079681447600149),(2024,968361891083747464),(2025,968378385771577497),(2028,140200014823577),(2029,436884902143983641),(2030,118210252169382),(2031,1842007985816510510),(2032,572013783833829438),(2033,4612122914324849532953),(2034,468430991934283783),(2037,135802303979684),(2038,126457663250599),(2039,69827377856572),(2040,454910297111961625),(2047,486445941139456085),(2048,495453140528382039),(2050,382843355748802585),(2051,972894628239057046),(2053,3099363781346204991494),(2056,6678284371163511267413),(2058,88255422209552704338296836),(2059,68723436593188),(2060,572024229798355023),(2061,454910295635566617),(2063,69825901322327),(2066,468427692728123400),(2068,14811038588906117376638985),(2069,69826370871355),(2072,68726724976693),(2073,463918595878346759),(2074,1787940598146211846),(2076,4612122903329531928601),(2077,4575224926977527496780),(2081,3763397025106856566790),(2082,57180980633668),(2083,108308875436111),(2085,1819524072808636460),(2088,860257354729111639),(2090,554003234286264358),(2091,240189082819664412155060797484),(2095,869299194305052825),(2096,50583239294981),(2097,972894630453649558),(2098,31435797966661147397955637),(2100,123616465476733266517180420),(2101,441403896880578610),(2105,1567320846489067599),(2106,1819489987679658030),(2107,563017030409134125),(2111,572024230267854903),(2113,100615448576132),(2119,4095641094161963606038),(2121,4612176961917619044372),(2122,6752310062980900307046),(2126,436899746759057433),(2127,454899300049461268),(2131,83568588398613),(2132,68726725025851),(2133,1837528578062385196),(2149,69825297096763),(2157,9408695262138332397718),(2161,1139532214645293120),(2167,140200014872726),(2175,106115154198660),(2189,237713202851774116047855476780),(2190,141304358772860),(2191,1318976),(2192,1148544910854865062),(2195,454899300049502253),(2198,391858251249393671),(2203,972865490711117847),(2206,1153061707239055513),(2225,563009333223759925),(2229,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722154 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c2e68eaf0b1d 0xd1c3ee86da81df 0x37c31b87248333 0x21820d1c025089a) (w 0x37c06988ad0146 0x113401288cb0346 0x28c37b82648147 0x224a0d1c025089a)) (q (w 0x22b43938e411ba2 0x44434b86370346 0x34c06f844d004a 0xf3c23640258146) (w 0x34e2aa85c28147 0x141206fc56501d9 0x38f20d1c4b70262 0xdcc65b41b18e5a))) (q (q (w 0x99618d834c8413 0x2b4214cc35d10b9 0xcae1ae82cb0712 0x28121aec12720c5) (w 0x1a7c2d288eb08f6 0x16a40988740870f 0x21721c4c1cb072e 0x35c0a543c19796)) (q (w 0x8445cb406580ca 0x17845664445841a 0x113606d86790cee 0x2c44055804b13a5) (w 0x412a229c47d00fe 0x1574219446d98ae 0x267c03d8c6707ca 0x1fcc42e44838392)))) (q (q (q (w 0x406080885c893f 0x217225cc57d195d 0xd0c58940f381e6 0x148e575885c89eb) (w 0x1556218859f17c5 0x16ea166c2cd10b9 0x3b845f7455d8a86 0x6c03488928b1f)) (q (w 0xfd431782868b4b 0x285c12c916a850f 0x170e1a08b61076a 0x21722eec6350bb9) (w 0x7dc42e436786ce 0xba6174885c83ef 0x2172176c2ed10b9 0x235c42e42038406))) (q (q (w 0xbae175885c8bc3 0x217207dc0fb10b9 0xbc442e42ef85de 0x17c646c885c85e3) (w 0x2172082c2d70209 0x3ac42e40fd81fa 0x39e073885c81d7 0x217207bc0f710b9)) (q (w 0x7f442e41038206 0xb26164885c83fb 0x2172165c2cb10b9 0xdac42e41ff83fe) (w 0xda61b4885c86d7 0x217230ac9b110b9 0x2a5c42e4617932e 0x186e521885c8c33))))) (q (q (q (q (w 0x322319ca4f10b9 0x2dbc42e40c985ae 0x1946581885c8c6f 0x2172329cb0910b9) (w 0x284c42e465d9592 0x19e65c8885c8cdf 0x217234bcb7f10b9 0x2f9442e470f9706)) (q (w 0x1cb6629885c8e4b 0x21723a0cc7d10b9 0x268442e4771983a 0x2e005885c8f4f) (w 0x21723eecc5910b9 0x273442e47f1998a 0x218669e885c8fe7 0x217246bca5710b9))) (q (q (w 0x287442e48d99aca 0x26264c4885c932f 0x21724b1c96310b9 0x32ec42e49a19a02) (w 0x27166be885c9363 0x21724c0c98110b9 0x3fac42e49cd9822 0x2776659885c939f)) (q (w 0x2ec24fdd01110b9 0x70c42e4a0585ae 0x28265ee885c8387 0x2172117c22f10b9) (w 0x25f442e49099212 0x8e011885c92fb 0x2172505cb5b10b9 0x295442e4a1396e2)))) (q (q (q (w 0x290e5ac885c943b 0x2172527ce6d10b9 0xb5c29b419d833a 0x2956540885c8a6f) (w 0x21721b7c2d706dd 0x3ce442e4a5795a6 0x25fe4bf885c9503 0x2172102c20510b9)) (q (w 0xb5c5d640c18182 0x15a62b4885c85af 0x2172546ccb510b9 0x39ec42e4a85950a) (w 0x2aee5db885c952f 0x2172560cd7910b9 0x135442e4ac79aae 0x1d763ae885c89ab))) (q (q (w 0x21723fec7fd10b9 0x62442e4a3f947e 0xce019885c8313 0x2172195c32b10b9) (w 0x271c76845dd8bba 0x19ec56643df87be 0x217600b80150996 0x271e44a80251121)) (q (w 0x1c0c46d846904a1 0x118c2104ac98d72 0x304c0a54ad188c2 0x37479b82e695a7) (w 0x278604a89e095d7 0x1a7438f8c810e35 0x100433189ae9607 0x271c020889e935f)))))) (q (q (q (q (q (w 0x1b3416586929613 0xd545988908962b 0xa3414b80b29663 0x17da14bc35503c6) (w 0x146c07c4b4b8e1e 0x1ee634f87b881f3 0xd5241bc33d106d 0x18da0c4c189175e)) (q (w 0x14d4572800f04d6 0x8bc0ce812f026a 0x38fc4a7419d8442 0x18de02088c884d7) (w 0x142a572c68505d9 0x622e0c5070b82 0x66154808b0922 0xde41d88de904c9))) (q (q (w 0x285c22086448117 0x27da132c3430dba 0x31ac4ba4b4f9942 0x1ac657286b096b3) (w 0x1ad435886830bdd 0x23b2358c0fb1c26 0x184c50d86b58412 0x33c53a48ed81ba)) (q (w 0x28d46038a3296b7 0x1bbe36286ed0dde 0x13d41a18b9b1c91 0xdac4d04b618a92) (w 0xa141448a309343 0x2cce1658b328513 0x58a065c2cd0195 0x2f347f84b6f81e6)))) (q (q (q (w 0x2dfe0dd882696e3 0x15a5c1c4b10865 0x14f4567405780aa 0x15fc0888fb314d2) (w 0xbc2567c0d70a7b 0x15fc4a44b919bda 0x1b14388840e9293 0x11b623683b0881f)) (q (w 0xe0224ac1e30929 0x12a43de84ed0222 0x1d3a09ec9f9027a 0x20dc153403d807a) (w 0x9746368b58854f 0x2e3c1da854b0a86 0xd0c4f18a17037a 0x15ec2ae43818d72))) (q (q (w 0x1c46144870289db 0x214a3dec6951755 0x36c7484b598676 0x36c0519004972f) (w 0x2fbc0a740a38686 0x1ec07e81929737 0x2eb612c8a1a9757 0x1d1a5d7c51517ed)) (q (w 0x5625d8c0db2126 0x184a5dbc06b0256 0xb0c33e4bcb81b6 0x31dc1d842c3894e) (w 0x108c1fc9034979f 0x131c64384e3094e 0x294421f8645099a 0x11a481543f98c5e))))) (q (q (q (q (w 0x4152322cc891616 0x6ca5e9cc2904f6 0x196c4a74bdd88fa 0x12dc099850a97c3) (w 0xf4423741338d4e 0x133401081f5094a 0xf4606d87470992 0x11be518803f1215)) (q (w 0x13d415d8e6511d9 0x1e1c85547478686 0x296456c916303ea 0xd0c2ed8b1d0ce6) (w 0x3992476c4f501ba 0xd0c58e88ed0cea 0x133421b87ec91db 0x1fb66dd8636886f))) (q (q (w 0xcaa51dca3b05dd 0x1c043e7432b8d92 0x1d5c6fe86f48d93 0x1b4e2b587230da6) (w 0x3c0a06ec0dd07bd 0x411460a43df83d6 0x19c468b86f28eaf 0xffc5b44a598d6e)) (q (w 0x1f1480a8001002a 0x129421587a90f0e 0x2da21ffc6771a96 0x133222ec42308ba) (w 0x116c21947a98dae 0x159c2ab8aab0f8b 0x166c6a945578a7e 0x41946318b708b37)))) (q (q (q (w 0x2b661eb844d03e2 0x159e2b38ab30de9 0x10ca559c1fd05e1 0x17b44634be38c92) (w 0x2f9440b88a097cb 0x2a944b78ad8902f 0x17542ba83d72036 0x1a244ce4ad98576)) (q (w 0xec0218b6897cb 0x180630086f297ef 0x3c4a5fec46f2085 0x2e615d80050172) (w 0xbec255c4ab16e9 0x18c42d2445988b2 0x169640b83291142 0x1c4240bc6291f05))) (q (q (w 0xbdc31b471186fe 0x25f41e0800e85ef 0x2ed41648e7906aa 0x23fc07e8aba96eb) (w 0x120a5bacb751577 0x2994464448381fe 0x29964418847115a 0x1e9a5dace771b25)) (q (w 0x302619c8c038202 0x3baa3d3c3390f4d 0x3cb4579846108c6 0x1e4429f863f06ea) (w 0x4043d389e31fde 0x41dc00d883d0bfa 0x20ec35c80c11086 0x2bcc6048b8e95e7))))))) (q (q (q (q (q (q (w 0x1ae441d801b107a 0x2bcc314819c95e7 0x19644a5877c833b 0x1df635c8e7520ee) (w 0x24643be89971085 0x20ec1fa84e313c6 0x1e9c0ce88450c5e 0x119a3bec4bd0202)) (q (w 0x119e23086590b0a 0x2c723bec77d1095 0x39bc42080230672 0x1df441e801b00a2) (w 0x213442586b9033a 0x6740348320833b 0x27345da419d89c2 0x24e2190c2c9045e))) (q (q (w 0x253c52884690c7e 0x8ba3bec84100a2 0x2c7441f83430272 0x236c35c877d0afe) (w 0x8be1c7883b06e2 0x19f43cb80bb0991 0xcf43cc8b430a66 0x196c31f86410686)) (q (w 0x236c4a78a5113c6 0xdc411788450baa 0x1ae41c7883b05e6 0x21040288ac88177) (w 0x2ec2a4854d0a8a 0x12ec06040bb86e2 0x42a42e240c18bfa 0x1e6440283f8845f)))) (q (q (q (w 0xfe619e86d7106e 0x278c115854d1911 0x196432d822f07f2 0x1ae449b87050e06) (w 0x2ec42180c1108a 0x2ee1c7883b06e2 0x300a060c4e31941 0x20ec36e83390686)) (q (w 0x2ec41e86b9071e 0x20fc24f8840845f 0xd0c19e819d1b6e 0x3dd21fcc6f71076) (w 0xec47f784410b66 0x1964117852d07f2 0xdc446d894f126e 0x20f435c838f1076))) (q (q (w 0xc8441f422f8176 0x1bdc41d84bb033a 0x2ec41e822f108a 0x1b7205dc38f06e2) (w 0xe8c426422f94c2 0x4c01e40bb8176 0x20ea009c4230836 0xd845758a1b0d6a)) (q (w 0x12ea01ec2570672 0x13f486d432186f2 0x424086873e87f3 0x3ea401d832e8993) (w 0x1dfc3c484c915ea 0x59478444fd952a 0x15244e3453386fe 0x17162fe8025119a))))) (q (q (q (q (w 0x188e30f8f530c45 0x21a236bcd051105 0x1df6435886700a2 0x258227ec2bb09f9) (w 0x13e0e38481009e 0x12064128041104d 0x26dc2d18ad50865 0x168e39086950d8a)) (q (w 0x3a823c4c09317d9 0x30a46474797839e 0x1f2c215846d106e 0x1ae40df8b5d09da) (w 0x13b634782ea88db 0xbaa1efc3d707bd 0xb3417647a78d22 0x4b443840e781ce))) (q (q (w 0x79e78781e702b2 0x952421c1d11fa1 0x288444c49399792 0x252e4f18abd117a) (w 0x249a4b0c0f31415 0x3dc55949cd96a6 0x12c3d385069417 0xbaa283c12b02be)) (q (w 0xbdc43647a78d16 0x6a530c8a9117a 0x89a559c8cf0342 0x1ca405342278592) (w 0x232c66088be814f 0x29e05384a3004a 0x29c405387331159 0x248c68f89cc814f)))) (q (q (q (w 0x145c01281d1024e 0x940908d1e9247 0x248c45049cd8a2e 0x2f0437640a7814e) (w 0x29e05388928ddb 0x3a117c22f1035 0x3d450149239d76 0x744053851d20c6)) (q (w 0x3e607a80f8814f 0x28c2260c4c10bbd 0xc64642436386c6 0x1b1434f8a5a8633) (w 0x296e2348c8a9407 0x19d633a8ad720fe 0x11bc11ac01d0469 0x8641aa4abd9216))) (q (q (w 0x64a56bc2c9061e 0xb244a04af39412 0x2b5c2f8800e96a7 0x4d409783a30d42) (w 0x14441245f196a6 0x264a5a9c8271062 0x197429a4993811a 0x284a5dac2c91b3a)) (q (w 0x5640138ae50cf2 0x3de09281b701ee 0x2b1c5da89ab001d 0x186a563c0f302b2) (w 0x6dc5634bb58d36 0x39da07bc0f7024a 0x4d41124ac78592 0x1374572839f18e6)))))) (q (q (q (q (q (w 0x159408087f1160a 0x85a112c6830592 0x2094799807b004e 0x67402881b9001e) (w 0x3dc2f881b70752 0x2d4a10bc12f026a 0x6e4013802b1d3a 0x4bc10b883f001e)) (q (w 0x1aa407b81b7026a 0xd5429a89b31ce6 0x2b9432e88c90672 0x5bc164861512c6) (w 0x8946cb86830cfe 0x20fa015c6a70be2 0x125c6ed419d833a 0x2e240d5843302f6))) (q (q (w 0x19fc0b7830b0092 0x14d20b7c08d0d06 0x5bc186821792aa 0x28240ce81b916a6) (w 0x89401580fd11fe 0x17c40db83a90d4e 0x2282015c6a901ee 0xc2e449822580a2)) (q (w 0x1fc4175839f15ad 0xac164830b0202 0x2cfc5de8be68617 0x1c942f085350406) (w 0xac18581390b2e 0x6f4414402b8592 0x6fc420430b903a 0x39dc00744978372)))) (q (q (q (w 0x1c942f085350406 0x185616486a70272 0x14ee186828d0a75 0xea40ce81bd1159) (w 0x17c401580f70c2a 0x18644d28b9e8057 0x3ac1aa807f001e 0x19e429a839901fa)) (q (w 0x1a6c2918bb50626 0x28220cec2c9115e 0x148c5da853512aa 0x6dc0ce81bd1092) (w 0x3dc24b830b0056 0x9c69a830e833b 0xbb403d853506aa 0x1a6c013c65d05d6))) (q (q (w 0xb244248a09001e 0x1a6c07e80268733 0xe640de88af11fe 0xc2c0ce8135025e) (w 0x3dc0db82c9092e 0x3ac5dd40278056 0x1a6c5da831301fa 0xb240dc883101d7)) (q (w 0x21220cecabb0056 0x3dc164819d01d6 0x3a015cabb0056 0x14d41aa820312fa) (w 0x258a075cb75073e 0xc346ce816f052e 0x31c79982170bc2 0x2aec01580eb011a))))) (q (q (q (q (w 0x1862013c1b7004e 0x109c2c3402b83ee 0x18fc5458b20818f 0x3de362895081d7) (w 0x5be4348069103d 0x2f220cec2990bb9 0x62c51989eb00d6 0x2040ed81a5031e)) (q (w 0x2ac64a81aa834b 0x49c0ed806b011a 0x169c21981a50102 0x76c69841a5944a) (w 0x62c4d381270357 0x2040ed81a513d6 0x69651285a70866 0x25540b6817b1271))) (q (q (w 0x207c0d2896b0366 0x1ac09181db01ea 0x204685417b811a 0x69402c87891656) (w 0x336c03581db144a 0x1474439405982f6 0x266c02c881f02de 0x1c202cc06b02f6)) (q (w 0x21cc28e80ed1be2 0x76c40f816f01ea 0x1ec3c48cda80d7 0xd3c007807701e2) (w 0x76c02c806b034a 0x184c2378aaa80b3 0x1c6115855c80d7 0x13720bdcb250b31)))) (q (q (q (w 0x132a0d2c0cf0ae2 0x17ac78b83b105be 0x1f2c61588031ed2 0xf5c5f884051996) (w 0x5d210bc2bb224e 0x1464069417585a6 0xa5e2d38dae81a7 0x34fa185c6fd1611)) (q (w 0x944314399804a 0xc1e3428306884f 0x26aa24bc69f1545 0x1db431b412f825e) (w 0x157607f8b348a47 0x15521f8c69d07e1 0x75c2cd45558d3e 0x166e0128c788b0f))) (q (q (w 0x115a2c4c65b0b11 0x1ec2b744578c62 0x3be0f180ee8adf 0x2c0a2eec27f17a5) (w 0x1a7431145e1804a 0x1160ab80448bd7 0x316a0abc62b1239 0x1ae45c745f18d3a)) (q (w 0xabe0ea82ae8c27 0x62230ac90f1351 0x72459841898392 0x1176318845c8c47) (w 0xf521fdc3fb08cd 0x18c440343d58c5e 0x100e04d840288cf 0x217212ec25d1911)))))))) (q (q (q (q (q (q (q (w 0x17543f7465d81b2 0x10a62148d0e8edb 0xec2054c1090151 0x17da3c4c3b319ae) (w 0xb7c53a47ef83fe 0xf5c2a4893f1c92 0x16643d4901a85bf 0x4012401c0db07ae)) (q (w 0x36c5d885e30f52 0x13ca3d4c44d1ffe 0xe3c18683c30432 0x30d423548078272) (w 0x152c321446b8372 0xaa42a589708c87 0x1d143a787a30e62 0x45c06b80d11526))) (q (q (w 0x9f40de834300e2 0x30a417c4117a072 0xb041428674903b 0x1cc233ac2ff0606) (w 0x1cc63b68a9f0e8a 0x55c25490691021 0x1db677083f5162e 0x10ec1ac84650279)) (q (w 0x3e742728e8b14d2 0x4f635c857f1b76 0xde483f90770ce9 0x1947a344658d72) (w 0x90233ac04307ea 0x310c007424183f6 0x1a9c7d3481f80ea 0x218e15b880690bb)))) (q (q (q (w 0x2d2457c4c90f75 0x243e03e82b300e6 0x27a48ec2211279 0x101c00781b3121e) (w 0x2f9c2e4847b0b8e 0x2ce438f8a450a0a 0x1a441688f110b36 0x1a9486d8c690d1e)) (q (w 0x178204fc2210746 0x24222cdc3a50cca 0x3f41018a8d180e 0x1b1c1b283508b93) (w 0x1dfc00181f486a3 0xd043b787490232 0xb8c17290750676 0xbf45e582ff0422))) (q (q (w 0x11f45e146c78576 0x16a47cb81b30d12 0x1dbe0e381270d3e 0x1bc11b8e05001d) (w 0x1543df423780ea 0xe36406838d0816 0x2bd23dfc21f12bd 0x19dc0888ac30c0a)) (q (w 0x176431a85f48c0b 0x24e603a8fae8cef 0x254642580691079 0x138429b80690615) (w 0xdc434789948617 0x254c083830d0626 0x7d229bc6a50442 0x405c1718953803a))))) (q (q (q (q (w 0x1e043ca833f057a 0x1e56100823e8f03 0xc324aac1f90479 0x324a09dc21f0276) (w 0x257e3248a2903f6 0x2842097c4b7025d 0x18e458d417182e2 0x25ae07f8c5e92c7)) (q (w 0x38524b8c1fd1581 0x34da094c129043e 0xfa459449959a3a 0x26965ee85029337) (w 0x410a328c3e90ca1 0x7fc17649a7850a 0x26ae07f800e9353 0x26524d9cadb109e))) (q (q (w 0x12c69b4995895e 0x88440f4a11808e 0x2c16689a8903f 0x2a4e68a815c9353) (w 0x133c1224aa39c6a 0x2eea267c30d0626 0x2aee4a0893d05a2 0x2fa466e83630849)) (q (w 0xddc15d846f075e 0xac403a895486c7 0x1a441688a45001e 0x2dac09482210d1e) (w 0x8400f8968884b 0x8619f8852803f 0x94c345868f08f1 0x2dac0948221049e)))) (q (q (q (w 0x4a61c8869d084a 0x1d411d80e7001d 0xbd422c423b80de 0xbd68238ef884a7) (w 0x7dc007839b10c1 0x1b4663445983fa 0x133e267824288f3 0x1fea429c37b17c1)) (q (w 0x2612002c00501a2 0x1c0c49289470c16 0x1fee35c85d51686 0x140a430c2b70791) (w 0x255620687b90a52 0x1664781896f1a89 0x101c10349858baa 0xf6447742078452))) (q (q (w 0x9540fb82468453 0x244a024c21b0092 0x19b2477c51113ae 0x19b643688391512) (w 0x337a436c98710f1 0x165434f83f107ba 0x165435d8dfa87bb 0x158c3b649d78d3e)) (q (w 0x1ba466782dd0842 0x1ba62ea862f07ea 0x212c43a8ad91175 0x259a3b6c8c3112e) (w 0x1c6c1e486cd0cca 0x7ec56249678e32 0x1b34219866504aa 0x176438c86cb0e36)))))) (q (q (q (q (q (w 0x13646cf8cf68d97 0x1a2c69649819302 0x8fa544c69d16d6 0x163433040498092) (w 0x19864a68a828b1b 0x9da4a6c5a917a1 0x2a0e0fd807f0566 0x1aa439e86c51299)) (q (w 0x3c3c77d494d90e2 0x25360e3894c9583 0x5ba11bc23702c1 0x1cf44a6852114fe) (w 0x15c4aa494d8d52 0x2bfc281869108f6 0x1a842d483a30a0a 0x1aa429486c500af))) (q (q (w 0x21c4354873d0272 0x3624450494d929a 0x1aa439e894d12ab 0xae1b4802a929b) (w 0x43bc12783a311e1 0x1a7c438812d06d3 0x4941b448f1929a 0x2534478816f0d42)) (q (w 0x21c42d4913c86d3 0x23b444e48f1929a 0x224c00d85491066 0x20d443c48ed9c9a) (w 0x20d447688c8906b 0xda447888ad1c9a 0x6c45043699e9a 0xe8c09c83cc91db)))) (q (q (q (w 0x21c44a683cd8b52 0x36a44aa86d691e3 0xda61b48e4d11e2 0x41c1fa820b16c9) (w 0x2504448888b061e 0x393435088ed0746 0x21c41b482c911e2 0x1dbc1b886c686d3)) (q (w 0x4fc66e821711e3 0x22fc72684e10576 0x3744b7817a9283 0x337436385d507ae) (w 0x22fc06ecbcb0576 0x6dc7cb837108de 0x4fc09385a91282 0x1b44726869f09c2))) (q (q (w 0x4a0bdc8930d8a 0x220a009c0d5098a 0x1d1a0bdc36902f6 0x23243a3c8330a92) (w 0x2536270813f1283 0x3d8455e83710edd 0x4fc4a688971726 0x5ee1b4817b1106)) (q (w 0x1dbc1b8846f01b9 0x393445584e1027e 0xda40bd888d10fa 0x253672688ec82f7) (w 0x18ea0bdc17b1126 0x91611e824503fe 0x1dbc42c81f71485 0x7dc50949559192))))) (q (q (q (q (w 0x73c6b58a1292df 0x20bc09385a903fe 0x27ec39e892f116e 0x1aa44aa86d10a92) (w 0x224c726801b1142 0x5ee456888302f6 0x33745868bdb0f31 0x237c5b18cff062a)) (q (w 0xaec42388bf214e 0xc540de8846862b 0x22bc3bf43159126 0xc5444148af952a) (w 0xc56456836902f6 0x3c15c81fd05dd 0x41c09b82ff1412 0x131474849558e4a))) (q (q (w 0x6f40a8882f18ea 0x1ec37c80ac82a3 0x2824007805b12f6 0x399c0838137029a) (w 0x1a7c362871f1f2e 0x7242d4872506d6 0xacc2298502898b 0x13141b8885912aa)) (q (w 0xdac2d481510392 0x232442388a1037a 0x5ec18a86a90a52 0x546726801b06d2) (w 0x117c57d83d718a1 0x2b9c5ff84051872 0x211c0de84eb16c6 0xda40bd81510a92)))) (q (q (q (w 0x14020a8c8831126 0x1c6c3448dcb19ea 0x22b20bdc69f0e32 0x2fc44c2415182a2) (w 0x208451a8058862b 0xc561eb831486d3 0x41aa22fcb0d1a51 0x131615d85530a5e)) (q (w 0x1ad44fb8cd312e9 0x170c577807106e6 0xaec66e83431b4a 0x18bc7b08b93003a) (w 0x37fc0aa812e8a5f 0x145448f8874825f 0x272a0aacb1f1bfe 0x54e391815311f6))) (q (q (w 0x84a0aac51502aa 0x1b1439189fd15aa 0x1df479a88c88427 0x5560a885af02aa) (w 0x4fc02885db11e1 0x54a2a9c2bb19ba 0xdc406e41538a2a 0x22ec2ea85750ede)) (q (w 0x144726855302a6 0x5a20a9c2bb027e 0x2b5419b83a50b3a 0x16942b581df1266) (w 0x54c46487230d8a 0x337a0a9c15102aa 0x165434f872321c6 0x1aa40a985d7110e))))))) (q (q (q (q (q (q (w 0x54e45f81510b5e 0x14540ef8fbd10e1 0x2e820aacb1f1bfe 0x37fc0aa8f61019e) (w 0x1444508b1f0a2a 0x54e441815302a2 0x1c8c2b582130cd9 0x23220aac69f10ea)) (q (w 0xcde34f81698426 0x1b4c31e8599116d 0xcde0a883371192 0x55419b8f351185) (w 0x556726815302a2 0x16540b489fd0ed9 0x55472682f30d3e 0x3ba0aac15302a2))) (q (q (w 0x2e5c5a987230ad6 0x554292883f1192 0x54c0a880510d52 0x1e1c402826481df) (w 0xb9c130815583ea 0x36c55b8f1b0daa 0x5a61a18aeb108e 0x22fc0b48803108d)) (q (w 0x3be441815301de 0x232439186c50fe5 0x248a0a9c0ef02a2 0x145407981df1ca2) (w 0x5442ca80ef163e 0x204048843282d3 0x3ccc048ccb10166 0x1a2423e8f1e83eb)))) (q (q (q (w 0x1a7c2ca8f970366 0x1fc047825484cb 0x16342e38cb10166 0x1b40fa8431092e) (w 0x1cc0cd408f8d3e 0x165409b800f0312 0x4dc13241898e4a 0x7d650481cd0337)) (q (w 0x20ba19bc18904c9 0x41c5048e230312 0x6260e682650336 0x3c2ac8f33121d) (w 0x1fc047819b95e6 0xd9c0dc82a3105e 0x21641ce83b1075e 0x734392818906e2))) (q (q (w 0x7d419b4265908e 0x1fc0cd41f5839a 0x66c159808e8337 0x1c940fa8859073a) (w 0xf7c178408f839a 0x2b1c0118a09116e 0xce472688bf10e2 0x1e645158b9a8337)) (q (w 0x111418141f58f3a 0x28bc0fa43378282 0x7d65f58b630766 0x7d40dc808f105d) (w 0x66c45f818906e2 0x99419c8345067a 0x39340a88169108e 0x144450815301de))))) (q (q (q (q (w 0x23e449888302a2 0x602077c96f1211 0x36620a8c37113be 0xe5c3b74153825a) (w 0x30044254169811e 0x4e434580568313 0x14a404788710fbe 0x2f720cdc6a902d2)) (q (w 0x1bdc6278503072e 0x1eec03c81071802 0x23a455280db0752 0xaac48441f58576) (w 0xe5c0e583c30562 0x6240fa82658532 0x5a4294808f0336 0x31242dc41898d52))) (q (q (w 0x36c1e88eef0912 0x152416f8e65108e 0x22fc13288ad0576 0x39340b481890336) (w 0x16a40bd4169811e 0xaec4574189872e 0x2ea20cdcaa511d2 0x1b3471b41f58e56)) (q (w 0x1e41cb87190792 0x7d40b440798672 0x27ba047c893011e 0x23c4a6416983ba) (w 0x19a45f1408f9126 0x5e40bb86c30fb6 0x1b142d48aff144a 0x5e66c2814882ef)))) (q (q (q (w 0x3c6a1cec73d0799 0x405a1d7c0211616 0x35c1c286bd02aa 0x1e8c1548b5d075e) (w 0x3ae41d8827d0f02 0xe161a181bd0b86 0x22b44508b610c6d 0xf363258a82875f)) (q (w 0xf462e185b31cc9 0xd4a1efc63f22c5 0x7415d876307a2 0x28ea1e8cf611726) (w 0x17ec2fa83cf0d1e 0x2dba222c63d0863 0xa3c11e449783be 0xce422243098612))) (q (q (w 0x841a38d82888b 0x27a2292c81b12d2 0x6ac03f815908f2 0x85a2a9c1c700ee) (w 0x220c45b882f037e 0x24d412a85530ab3 0x49c2d48f11038e 0x1aa439e86c50da2)) (q (w 0x112424c4553915a 0x1fc05a847704ee 0x18d431485528893 0x10cc19c80f68aeb) (w 0x18445e58c0f1036 0xfc45fa8a0306e2 0x221a07bc12709c2 0x3dc4a0887f05be)))))) (q (q (q (q (q (w 0x3de314863509c2 0x2f1a1f8c575115a 0x1b442ac81db0566 0x49c2d4873d0b36) (w 0x211c1f886a901ee 0x21c445686290c6a 0x3c444af843281ef 0x28d436285a9144a)) (q (w 0x1bec4418b611192 0x3de04780f70bb2 0x15ca1f8c1f9001d 0x24d451284330aa6) (w 0x3c2c4238127038e 0x1fc23b85a90b36 0x24d403b82550566 0x1d1c0e388c90ab2))) (q (q (w 0x49c2d4859b1106 0x138407b8f0b108e 0x3de456808f10e2 0x343448984a11acd) (w 0x1ecc083810d0e9e 0x1bdc0de8d630152 0x4454c40a981b6 0x23a42d480a88aa7)) (q (w 0x14a42a984fd089a 0x23c2fe86a9027e 0x3dc4388883115a 0x23c31a83ae8153) (w 0x3c2c47640f78152 0x220c05480f7075f 0x4b440f84ce8153 0x18d42ec80c50442)))) (q (q (q (w 0x211c096893c81ef 0x154e054808f0442 0x10cc6828a3512bd 0x4fc0a481071842) (w 0x18d44d78b7901b6 0x15660de808f0bb2 0xe6c522869107f1 0x2e145bc85d90ef2)) (q (w 0x22c21fcc2210c6a 0x18d41fc85590146 0x1aa409f8529011e 0x1566159844887f3) (w 0x10141eb8ccb16e1 0x52432e8039116e 0x3c2c06d81bd029e 0x14121fcc8ad07f2))) (q (q (w 0xfe43b08ecb1c52 0x1aa42a9813f0a52 0x884179869d0dee 0x133a1fcc08f0152) (w 0x2e142f58b7700aa 0x88434e85d90c6a 0x6c7ec883e8aa7 0x154e11085531e16)) (q (w 0x154c4568fe31a41 0x23c05483f91106 0x30841f385f68153 0xf7639183dc87cf) (w 0x17cc100812707cd 0x11bc7bb43e78a2a 0xdbc0c98257007a 0x7ac16b85fb07d6))))) (q (q (q (q (w 0x2e4c1a180cf01aa 0x2a9c42581cd1ec2 0x1a7441c82bb0426 0x23c31a85db0152) (w 0x1bec054859507ce 0xf604785d90c6a 0xd0c55c84c1157d 0xf5c4648f611726)) (q (w 0x21c445b82bb07ba 0x2a4047803d1e16 0x23242ab8818807b 0x13f40518001223a) (w 0x17f42ed863510e2 0x61446440d581b6 0x22dc53c83d7223a 0xf406a8f0b10e2))) (q (q (w 0x228444180a9011e 0x27a01ec0a900a2 0x23c2ca8f350272 0x14445080a9007a) (w 0x8847ee403d8152 0x13fc0b0409f8722 0x8cc531871f09f2 0x87427983c30562)) (q (w 0x77434e861f0c3a 0x23c04f88708153 0x3004464409f807a 0x49c49a40d5807a) (w 0xf1c158870d04aa 0x2a433284f30786 0x2a62ec839703ba 0x2fe427e41858c6a)))) (q (q (q (w 0x84e42390a7159a 0x17f416f88b7030a 0x84a0c2c5490576 0x18a478586310152) (w 0xf404785fd030a 0x3542a4809f0576 0x1a3c406409f915a 0x27c69040a996d6)) (q (w 0x2a402a85ea81ab 0x1a3c1108391061a 0x18a4476405596d6 0xf4047887100aa) (w 0x7445474055813e 0x1aa429088a11ba6 0x2b8442340a9915a 0x26b444d41859142))) (q (q (w 0x2a40c28841140a 0x17f404f80d500aa 0x2cda02ac03d011e 0x8944388b6b0d16) (w 0x27e047803d00aa 0x211c06d807911d1 0x1a743958595013e 0xf402a82251ade)) (q (w 0x3504007403d811e 0x13b416581f70462 0x26845278a431416 0xf4047836b01e6) (w 0x9543328fa080ab 0x13b416581f7001e 0x26845278a431416 0x15434e836b01e6))))))))) (q (q (q (q (q (q (q (q (w 0x15601e808f1192 0x2e4203cc2030735 0x17d42fb8031089e 0x27e2ec863503fe) (w 0x2b1c71c8079001d 0x21c416482211886 0x238203cc03d011e 0x17d42fb863d079e)) (q (w 0xba2054c5d903fe 0x332c1ad40d58596 0x211c1eb81bd17e2 0x18d43148185916e) (w 0x952109c8ad1106 0x167c25a8b150b36 0x1de437d8a290866 0x8c634e85d903fe))) (q (q (w 0x22b44418f0b0309 0x1e402a82130462 0x156464808f007a 0xe2c7b480a10765) (w 0x6f4245842b0f96 0x1fc15980b480f3 0x124403c40a18392 0x2a631a80a880f3)) (q (w 0x28841eb875707fd 0x138478588b71876 0x23c2fe80a90a92 0x22b402a8549007a) (w 0xeba0c2cd2100ab 0x4482054c5490152 0x2a40c242138442 0x22b402a803d011e)))) (q (q (q (w 0x242202ac03d04ca 0xbc43d381f71e22 0x3a444ad882e8153 0x3a0c2c0cf1412) (w 0x3c44546820703fa 0x614054836706aa 0x165444188470e4a 0x15401e808f1ade)) (q (w 0xf602a80511142 0x15401e81f50449 0x2af4104875a807b 0x15605c801d01c2) (w 0x4a2054c3d103de 0x3861c882211fa6 0x4a63c686eb0e89 0x2a65c980a91ec1))) (q (q (w 0x34ea01ec03d1125 0x61612783a113a2 0x262c61183cb060d 0x1a2c0c2c185061a) (w 0x24f434885f083eb 0x81e65481390d16 0x36aa02bc13900ad 0xc2104c00f0a52)) (q (w 0x258441c42258d2e 0x10fc36f423190ca 0x2112119c5491c92 0x21d21adc86f175e) (w 0x4246b143af8746 0x1e621e5c74b1456 0x41c5bd43dd95a6 0x12bc34f817b0a0a))))) (q (q (q (q (w 0x2af45c943e7807a 0xffe48a803c87f3 0x388c0678cdb105d 0x50c1f0443f9ac6) (w 0x1f041f781571c56 0x132428588090efe 0x301c21f81071826 0x15c41ab843308b6)) (q (w 0x22fc42381bd19fe 0xaec36284af0dee 0x55e34f803d097a 0xaec66e845f1ac5) (w 0x449c45b445f837a 0x3440d28ce111e6 0x122e15d8cdd08be 0x122c1b9833b1201))) (q (q (w 0x22fc42381bd19fe 0x12bc0ab842d085e 0x16a44568e4d007a 0x55e1ff88711106) (w 0x235422786690865 0x4041b5862306ae 0x20bc216c6c5150a 0x16fc2f3853f00ce)) (q (w 0x393401e84af0d3e 0x10b62b8842c885f 0xfbc20a8a730f71 0x10bc2168f0e882b) (w 0x1b1434f83710e3e 0x40a2216c1bd007a 0x402c20f442f80ce 0x142c1f7842f029e)))) (q (q (q (w 0x28bc40a8107021a 0x10b45f58fdb179e 0x12f442381bd117e 0x55c01e84af0d3e) (w 0xffc354873d10e2 0x220c45685a91c9a 0x332c1e78740885b 0xfe47b0432d865a)) (q (w 0x21641598b1087f3 0x1c6438a809508ea 0xffc42344759b72 0x55c29788c88917) (w 0x21c445f848b037a 0x12464e2803c82af 0x16f429f852d0659 0x138401e86f70b7e))) (q (q (w 0x97436d432d95de 0xbbc19c8eb900e2 0xbec0ff8d63019e 0x195c492860f116e) (w 0x1c6438d868b0d6e 0xbe212ec1bd06e2 0x33247ed8bcf0a12 0x124c244841504ba)) (q (w 0x12444648aef065a 0x22fc43885a902ae 0x1a7c01e848b037a 0x15620abce4d085a) (w 0xe9442c835503ee 0x220c0ab88ac84bb 0x24940bb88b682af 0xfbc23e8657036a)))))) (q (q (q (q (q (w 0x4e45f38aff1f2e 0x1aa436288bf0746 0x55c01e84af0d3e 0x55c354839d1c9a) (w 0x20423c41578b52 0x5de2418433001e 0x179c00b8005085d 0x117a002c4891996)) (q (w 0x6f467f881b0676 0x308c35b822e802f 0xd0c438890b06e2 0x250c083850d095e) (w 0xf434f844b08f6 0x6d448a884a836b 0xf4225847b1daa 0x3b0436e41b58d3e))) (q (q (w 0x212c05d8343168e 0xbcc1828b5506b6 0x14344a184af036a 0x112c23d8ed507de) (w 0x3934441869f007a 0xf428684af13ae 0x2ec24f803c8177 0x1d40b440bb82ae)) (q (w 0x3a0dac51111de 0x6d20b4cdff02d2 0x2ec423803d095e 0x3fb402582448177) (w 0x11c4697404b881a 0x12bc4eb869f0896 0x55e01e81570a1a 0x6d623e885f0819)))) (q (q (q (w 0x21403982af1d35 0x4dc47e800f105e 0x6d4219850b020e 0xe5c0e583570712) (w 0x12bc34f88ad133e 0x91605d8157007a 0x20bc15b8ce513c1 0x16ac007810711fa)) (q (w 0x72c1c4839719d2 0x2ec257869f115a 0x2ee01e8157048a 0x1cac0bd83e71275) (w 0xf437b80bb0a1a 0x7d418840bb82ae 0x8044c6417b8d3e 0x5ee09c817a83eb))) (q (q (w 0x2ee0ab80bb04c9 0x17cc6d1855b1ab9 0x363a0abc4af0a22 0x28b44d542458376) (w 0x319c203816d1f2a 0x113c285885904aa 0x19ac21981070c9e 0x3c441ab843f1466)) (q (w 0x1b14257869f1106 0xbe601e855b0176 0xdc4083890b10e1 0x198c20085e10a16) (w 0x211c257869f05f2 0x22b405d803d02ae 0x2ecc12b805482af 0x2e4c1a1881b0b36))))) (q (q (q (q (w 0x12f442588391076 0x1aa439e85fd007a 0xdcc002897480ab 0x9f412c807115de) (w 0x6f45c990390686 0x1a7c44188c914ca 0x154438803d095e 0x55c1ff869f0176)) (q (w 0x19241934005915a 0x356406489c10866 0x1562ec86c50ab6 0x7ec2fa8269047d) (w 0x3c6ac82d304aa 0x187c20386650e26 0x28c4083820b0a16 0x1bfc257869f1216))) (q (q (w 0x1b2c1b885d9007a 0x176437d80550e7a 0x1431488711e16 0x2ec257869f0d52) (w 0x82c4b64005807a 0x41c4858af506e2 0x1a7c33184010a16 0x3ab202ac03d095e)) (q (w 0xe2400780ff07ca 0x64c78884f280e3 0x3c07f808500e2 0x267c1ab83890866) (w 0x21c402a8db5223e 0x141d484af0d3e 0x1572002c03d0176 0x164c01e8a9906ae)))) (q (q (q (w 0x1405d84af0a1a 0x101c1db4005807a 0x1a7c5aa850b21b6 0xd5c21940558442) (w 0x1c607f8c6707ca 0x19ac007864f02e5 0x142c1d0839b080e 0x12bc34f8b5500aa)) (q (w 0x156c038855b0d8a 0xe7401e80050176 0x2f9a02ac0050d52 0x2ec25780550802) (w 0x81a02ac005007a 0x1405d80550722 0x1601e800515ba 0x1d0400783e50865))) (q (q (w 0x36d43928357133e 0x1405d84af0d3e 0xacc0554055807a 0x3c24e807300fa) (w 0x69c42c8131090a 0x142c3318ce9032e 0x198c2f0869f0802 0xf405d84af00aa)) (q (w 0x88c2038b3280ab 0x23640fb82eb09da 0x32f414c8101133e 0x198c6124071895e) (w 0xa6408080710f4e 0x15400280bb007a 0x1aec2c9898080ab 0x1402a84af0a1a))))))) (q (q (q (q (q (q (w 0x2bd2002c03d0176 0x16a400240559826 0x144407d8d9e800b 0x28944644071895e) (w 0x294472d8c88810b 0xb7c2a486b91836 0x21457788931196 0x4ca042c52b000a)) (q (w 0x16c6ff842107de 0xad44f881ac8157 0x3c201809b093a 0x189a04dc84301e2) (w 0x26fc347850b08fe 0x1a8c096822110ba 0x17747ef40bb8802 0x2c3482583b10766))) (q (q (w 0x55c04d888282af 0x4c29f834f1bfe 0x10ac3e585af0b7e 0x22fc22d8bf3080a) (w 0x232c09381c70aee 0xe9c059409b800a 0x28404a892108e6 0x121c78780770f2e)) (q (w 0x15dc0e381270136 0x162c007409b800a 0xd3c2018173812a 0x65e0ed80050b4e) (w 0x12dc09080e502e1 0x121c0cb8f0e82e3 0x26c2dd85bd0a7e 0x35441ec820e8137)))) (q (q (q (w 0x4c60289691036 0x256c0b941978b7e 0x12dc0cb84871e1e 0x15dc093850b0942) (w 0x1f2c3c2842b09c2 0x2fcc20287cf0f8e 0x17f422d80051196 0x2ec43884010d46)) (q (w 0x169c31a8cb882e7 0x294c45b81070416 0x1446582171bd2 0x5c412a41a78802) (w 0x2b2c04b807f001e 0xd9404880b3016a 0x76c0d38883056e 0x121c78788c900ee))) (q (q (w 0x16ec2de82950a7e 0x26c05d887102e6 0x224c42388cb17e6 0x214219845b000a) (w 0x25e00288ca810b 0x1e0c5f7820f0099 0x19742c08ca316e2 0x105c68c404d80be)) (q (w 0x17c02685bd0912 0x1360a785e90cba 0x25c44990a7080a 0x216042813f09c2) (w 0xb0a04dc38f0275 0x4643608ee50c06 0x1eec12f834b0632 0x21c415d89691036))))) (q (q (q (q (w 0x210c4f580370136 0x211c27081571106 0x2ce3d880051196 0x65c45b80f710e1) (w 0x301435184bf07ae 0xd3c6ff80b3117e 0x16fc29f85490026 0x32842bb884709c2)) (q (w 0x1dac5f985810856 0x232c65187c70f06 0x21c2009c435000a 0xadc51388831372) (w 0x20405a80a10546 0x4c2438f0f00ee 0x232c4238577038e 0x28cc6784013800a))) (q (q (w 0x2d446482ad0566 0x152403b808103b6 0x16ec2438f0f0a7e 0x224c42380130b7a) (w 0x429c0264013810a 0x4c09f88931196 0x21421a800509c2 0x13609681588027)) (q (w 0x107a042c37900d5 0x3b8c40d403b8076 0x11b440e40b392d2 0x193c13b411998da) (w 0x21d402c882082af 0x4ec1cf8e5280b3 0x6ac4f4804c82e3 0x6dc0b8882f00ee)))) (q (q (q (w 0x1cec02c81271b02 0x16cc2d786a90752 0x6fc53d853f000a 0x206a0b8ca7b1192) (w 0x2f2c06e8289030e 0x294c1bc803f0e0e 0x317415d8de71bc2 0xc441688152807f)) (q (w 0x5c206ec6a70276 0xfe27085b3007e 0x1dc04a83a702fd 0x21d4410836900b2) (w 0x3c45258aaa80b3 0x16204ac0cf01ca 0x49c43a83690b4e 0x134097815c80b3))) (q (q (w 0x214093809500b2 0xea40db800509c2 0x29ec01f8c1b037e 0xfe0098097108e) (w 0x1664218a070319 0x21c406e838f1105 0x4c01f81b7024e 0xdfc1448706810b)) (q (w 0xd9402c80cf0166 0x2141ac88c91106 0x152429f803f036e 0x16600980970b66) (w 0x142a042c0ab0099 0x5ac1f780cd0d0a 0x16c6ff8421096e 0x2144328843024e)))))) (q (q (q (q (q (w 0x2160db85770b6a 0x3c3c441807703cd 0x306c04a80850b72 0x281c0d74085812e) (w 0x220c09388430157 0x13842bb806b06e2 0x1ae60d8095036e 0x5645db807b13a9)) (q (w 0x220c03b82b7016a 0x1ac2dc84871e1e 0x306c04a8085036e 0x5ac367406b812e) (w 0x4c02c806a80ef 0x4e4526403f807e 0x211a02cc2b10556 0xe3c06e403f807e))) (q (q (w 0x133400f874280d7 0x11bc14d8bcb0ed2 0x220a042c9c90576 0x218c43840b5837a) (w 0x6dc01f81bb105e 0xfc00980b50026 0xf641eb819a816b 0x15243dd81450846)) (q (w 0x23a415d81bd0b6e 0x29d411440cd954a 0x97c06689c9099a 0x2d44748aa51a26) (w 0x224c01f80db0026 0x13410f89ea8027 0x185201fc6a7099e 0x1bc6ff89eb096e)))) (q (q (q (w 0x21c406e803f073e 0x18a400281c7024e 0xfe42383a90026 0x1a9c1ed80f70329) (w 0x1340ee806a809b 0x211c0098871025a 0x129c20c403f807e 0x53c01c865d0236)) (q (w 0x138400981bd0292 0x393201cc03f01b6 0xe4438888315e2 0x1a8c22a40398026) (w 0x1cec72688c91cfa 0xcec31480050d52 0x14fc40d825f0672 0x11bc0428bcb1bc2))) (q (q (w 0x25c1bc8a7b14a6 0xe400985af09c2 0x18c454a403f8752 0x33fc08683cb0f0a) (w 0xfc06d81bd1ac6 0x220c01fc0390026 0x9540b6804e809b 0x248415b82ab1c4a)) (q (w 0x17641b287791d2a 0x278c5c38084809f 0x13c46487350a92 0x3c2c0ee86a3024e) (w 0x138435488471c9a 0x13431485af000a 0x13601c8013012e 0x19cc1ac87110f5d))))) (q (q (q (q (w 0x133426585b30a92 0x97c06d801f19fe 0x13e47482bb159a 0x13c318862f09f9) (w 0x1401f804d1196 0x4e44980390026 0x21243de84f71c21 0x193c42d4039825a)) (q (w 0x88421387db030a 0x43bc12786c5061a 0xe4877836d0746 0x43ba01cc3a90b5e) (w 0xb6c708836d09ee 0x4e448e403f8f7a 0x1b1401f852900ae 0x12f42d78039027e))) (q (q (w 0x28dc08240398a7e 0x336c327818f0186 0x7241cf85351466 0x95c7c5403f8102) (w 0x232a026c311061a 0x31bc3de40398072 0x14fc01c887310ee 0xebc627817a8073)) (q (w 0xe42e2887511a2 0xeb201cc549097a 0x6f45ac83b10682 0x4cc6728476809f) (w 0xfc03f84530866 0x25d4152882f0392 0xa8c512853504ae 0x2854152882e807f)))) (q (q (q (w 0xc1c171847d20ea 0xfc188830d0572 0x3f6c5ac81390d4e 0x13c2bb85811942) (w 0x36c09f88bf097a 0x25d432787c4807f 0x95451982570de6 0xc3434582cf0432)) (q (w 0xdc41ba837b0622 0x27340e38f6280af 0x15c01f88470a2e 0x943538139144a) (w 0x151c2a0853f118e 0x1ef201cc2f30072 0x27344d1403f8b52 0x15e0e381270a2e))) (q (q (w 0x13c2c084eb1d8d 0x151c2a080db037a 0x15c423406b86f2 0x22fc01f88cb00d6) (w 0x14fc43888c7004a 0x196438340398072 0x1a2c379403f8b02 0x2d663a883080d7)) (q (w 0x224a061c27f1915 0x2b5437640398072 0x232c55886c510b6 0x143c67184af0da2) (w 0x13e4de804e819b 0xdc41bc830d10e1 0x15dc21a8137009e 0x12bc34c850f00a6)))))))) (q (q (q (q (q (q (q (w 0x2c9a027c025117e 0x211c02783ed144a 0x12bc6ae80cd1b8a 0x33c26b8ce30a1e) (w 0x143c4d9804f994e 0xe629f88c70072 0x3152029c06d1325 0x338c1d485af0b52)) (q (w 0xe446389e70a7e 0x412a01cc0391192 0x2a42026c371009a 0x169c5d340cd8a6a) (w 0x202c0d5800e81bb 0x3c61d2876e81cb 0x3de01c8cad1159 0x41667185971159))) (q (q (w 0x46e2af81b50a05 0x172c281821f13a5 0x224a097c1391abe 0x41601c853f020a) (w 0x112209dc36d0799 0x5ac672800f005e 0x72466d818f08f2 0x1fc159836d049e)) (q (w 0xe601c88ac805f 0x4ba03fc3d902a9 0x4be2898597004a 0x73409783431ec9) (w 0x58c0958e2e825f 0x77c4e68dff02c2 0x232401c8513025e 0xe629f810501ee)))) (q (q (q (w 0xc343bc82190199 0xe446340f7948e 0x114c0998ce48073 0x41651382b30142) (w 0x221a097c3791591 0x4ce43c887d0a92 0x2b20a2c6991569 0x1212056c47d13a6)) (q (w 0x12742d381b309f6 0x364421982910526 0x1bd41c986490792 0xd941a88a9d0396) (w 0xd940e582c682a7 0xe4441872f0a7e 0x5863978e6a82ab 0x20ba0b6c0391105))) (q (q (w 0x22b44238f0f0886 0xfb422881cb1bb6 0x24145088ab50756 0x143c6538d5d0aee) (w 0x14fc2578ce309ae 0x23220b6c16d0d32 0x1b4116417193ce 0x7ac0be823f048e)) (q (w 0xadc4748aa50672 0x5b40b888ac80db 0x2ba444c415582aa 0x1a2c4ec871682db) (w 0x3a0b9c98b061a 0x5da0bdc90519a2 0x339401789211d6e 0xd945438a25056e))))) (q (q (q (q (w 0x554463417f8396 0x2a1c53781ae82ab 0x3140bd418582d6 0x6120c3c6350bb2) (w 0x3a0c2c1cb0262 0x12bc3518db50dfe 0x1ec03982ae831f 0x201a039c1cb1d36)) (q (w 0x1a8c6da41978396 0x3c71987948337 0x314621861f0802 0x1a9c2ec8221101a) (w 0x69e1ec8d10818b 0x231a062c6350189 0x5120aac15512ee 0x55444141458a26))) (q (q (w 0x15c46340398072 0x1640cb40398072 0x32842dd40578d4e 0xd1c3cc40598f3a) (w 0x12346514155867e 0x2d8c3a285bb0b7e 0xab45198998832f 0xbc51385a702ee)) (q (w 0x6ae0e48571144a 0x156a0d6c597144d 0x1c2a0edc6ed070e 0x1d4c60b41e781ea) (w 0xd9439787f6840f 0x231a107c8830417 0x4e407b4217853e 0x18e434c80f78a6a)))) (q (q (q (w 0x8b61bc8bca8453 0xde427589bd0855 0x3dc4384277837a 0x4274246848904ee) (w 0x22dc41786390276 0x211c8538a751d22 0x231c34c8039042e 0x2fac46f8ce081ef)) (q (w 0x294c5a6820d0576 0x36c114886b06f2 0x22ac287888d1082 0x418428988a9004a) (w 0x20a406d88a90276 0x143c4468841172e 0x223406d8a750a26 0x143c01c80f71082))) (q (q (w 0x83c46588c70a26 0x1aac03640f7918e 0x20bc02b8b5f10e2 0x162036c0250376) (w 0x206c7b5833f068e 0x83e02b887080b3 0x1b4371848d00b2 0x22fc44190a71192)) (q (w 0x9401c8893108e 0x143c68288c70a1e 0x144c45680f7118e 0x208a02cc8cb118e) (w 0x6f4600876108ea 0x1a6401281b70376 0x1b639086c50dee 0x280c65f845b1555)))))) (q (q (q (q (q (w 0x943908b6317ea 0x3dc626887081ef 0x1b603687211126 0x164463850f0072) (w 0x1ca47358aac81ef 0xe444980f70dae 0x164463850f0d32 0x85e3948e6a81ef)) (q (w 0x3dc114c0db1125 0x3de42388c70a1e 0x2fd442c864b0ddd 0x22a213bc7210d32) (w 0x2234502827714ea 0x47a13bc5130a1e 0x29d44548217156e 0x223450282771162))) (q (q (w 0xe427080f71082 0x231c289850f0d32 0x9445f405980b2 0x326467280ae81ef) (w 0xe640d1844708fa 0x94671850112d6 0x12bc34c8ab51a36 0x3b40bb40af856e)) (q (w 0x2bc2d385a1133e 0x5e40aa40ed856e 0x265208fc81b0b12 0x26e438809b0272) (w 0xccc3148025023e 0x23244658ab5116e 0x20ba08fc6991a36 0x47c0db81bb01da)))) (q (q (q (w 0x65c04d40ed8b5e 0x2ba04dc0d701a2 0x26c0dd882f0b4e 0x3b406788cb1bba) (w 0x9407b8893095e 0x26e34c8ab50b5e 0xe404d80db1559 0x231c34c8059156a)) (q (w 0x15c4027409b908e 0x22da027c8c71366 0x224c06d8a75156a 0x26c34c8883009e) (w 0x13e01c88c700b2 0x1b5a057c6390d59 0x231c027873917ae 0x13e423809b0b5e))) (q (q (w 0x26e36284af03b5 0x2bc04d822900d9 0x231c34c80390e42 0x622036c04f00b2) (w 0x266a04dc0250e52 0x68c6d8800f01fe 0x1a6410b86d70b52 0x20bc0e480ac815f)) (q (w 0x23ac6ca81071c46 0x327c014802d0012 0x2c4c06784db1932 0x1b5c44184af0686) (w 0x1b446480af0136 0x13c2aa86990072 0x211c463802500b2 0x1a6468388ac8053))))) (q (q (q (q (w 0x13e0148059118e 0x25dc02cc9ed1105 0x1b646488ad1196 0x13c0368e871159) (w 0xa646380390052 0xa428b84af1b85 0x2d6c0af404f918e 0x13c44988b7024e)) (q (w 0x37fc4b185170072 0x13e4638029139a 0x232c4498a7b1105 0x13c39c8bd71192) (w 0x22b44638029014e 0x220c41988b6809f 0x29c48a88c91126 0x22b428b8e1112c6))) (q (q (w 0x13e01488c7009e 0x232405380591195 0x39c428b86991a0e 0xa44638039009e) (w 0x3c0958d948053 0x13e06483348073 0x187c12786670719 0x18d435282211c4a)) (q (w 0x199427940598bb2 0x1cac0f289670e36 0x325c587406d8d3a 0x163c210409b8722) (w 0x2fbc0528d68815b 0x67c2be8f870856 0x102c72240a5837a 0x6ec02e40af9e62)))) (q (q (q (w 0xef46df8d4680bb 0x2a6c80c854b0856 0x292076c1bd0d72 0x24b436d40f795de) (w 0x1fa08fc6b913c6 0x2f5480d82e704c2 0x251a03fc3431e36 0x1cd4538417793f2)) (q (w 0x1b440cbc6f70313 0x3c4434380988347 0xd8447240998d3a 0x12cc54384dd0316) (w 0x16bc0c4418b82d6 0x19243258088836f 0xb47568f488113 0x1b3a016c1930dfe))) (q (q (w 0x3d409281c7160a 0x8a62b88cda83b7 0x11dc01a83e50931 0xacc487807d03f2) (w 0x1f6500815c806b 0x1952055c0ab02b5 0x7e612385f50562 0x214213bcf0f0b79)) (q (w 0x41c0b9427f8222 0x1f647d6847f09e2 0x1a540128d390d16 0x5ce1c8872907ea) (w 0x220c053c0a7108d 0x220c10588c88523 0xd41b74293918e 0x215201ac0ff00f6))))))) (q (q (q (w 0x128446940ff838e 0x33c2d18dad09ba 0x15dc7cc814906e2 0x2ac43de878f1026) (w 0x22fc4ff81111196 0x232431b8893004a 0x3a9c0d24295837a 0x103c6d682190292)) (q (w 0x1e3c4098e6b141e 0x232c55886c50f7a 0x21c434d81bd15f2 0x224c4648571052a) (w 0x14d429d41a58c6e 0x33940e4802f019a 0x1bdc2bf85bd1e1e 0x2ac440990ee805f))) (q (w 0x41c582802f1196 0x9445f8b73034a 0xa54438869b037a 0x232431b88930ae2) (w 0xa44508293115a 0x2f918e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(3,220453289377796),(5,1026939476591665204),(9,968390476238168117),(11,31133418816191216807518228),(12,3390080791251400998552736499807778050679029765),(13,66527433515093),(15,37936842579973),(16,68723436593172),(17,125906699345972),(18,2040039),(19,100609676443681),(20,14429388853),(21,139100503253044),(22,626467483462011926451460407429),(23,1008874494305411097),(24,8560320698774942154901),(25,990910679572586548),(26,41875225671734067640377066510854692917),(28,609131789255712106652380577924),(29,468412848717225991),(30,17114497145),(31,572013784035090494),(32,16979255381),(34,65591236260552650184065161),(36,8560127016499953066036),(37,9150621001737286582324),(38,122110584403403015448961087),(39,628949711360424914528582721589),(40,123703179010133),(41,891813341600817287),(42,14646962521644497838084),(43,14429986999),(44,9371986446866819063991),(46,436862909226819591),(50,29138736037893),(52,139102516093015),(53,1139540462862303411),(54,9408879932815751782590),(56,968391031631585332),(57,990909028963065989),(59,720661162799317140),(60,1967616586453945731687391428812817),(62,972865490711117961),(63,37783433251352852851531796),(65,7121298999746991693844),(66,27808467073957205939494936),(68,9335119980312466137220),(69,314474249077219096182261022742),(71,140203169316985),(72,65894131807253458274287751),(74,689132662778667086),(75,14429438073),(76,9408879931165947322511),(77,1148544911525994641),(79,1135034115060039732),(80,114360820310152),(81,70126146709430938135601177),(82,20771155063105769131149840934005522438),(83,16711688216),(84,2535553769544134258031175299145752),(85,67103352837823662121992340),(86,119989724983437872920576025),(87,69823915655414176521052338),(88,30226466282644251840389124),(89,37479061852533957752897556),(90,74958714018889373581869081),(91,1139535514053419196),(92,30830006724629745713192979),(93,1040449725315604633),(94,155037179535383),(95,38085000704551694606196761),(96,122408425271983060701405254),(97,4095636594410358448172),(98,1144041314314805431),(99,12913153249393488019533),(100,100067571884085),(101,959349193935314996),(102,1107986125325435030),(105,1121520016971964612),(106,103366643712052),(110,1031446924644491461),(111,123709555384467),(112,1148544911525994649),(113,3099287203109908037636),(114,689133216293077137),(115,90170222338100),(116,136904298897561),(117,4612235524109293625421),(118,2576175535807002417708826177740825),(119,140199410737204),(120,1148544363246510233),(121,10268876852),(123,20771155063105768725267416571994849286),(124,15101239449),(125,117108257234996),(126,10000310324),(127,14496768148),(128,14295408692),(129,117107988668468),(130,69521425950598185962700945),(139,20771236197695943489090642807720452102),(140,2576175541549400006823023527428128),(141,4665511348961063147531653564596374),(143,38388006891177951573426236),(148,14647174209519822618628),(151,314474552452529780388885176375),(153,9298167936027263213632),(157,139103590260881),(158,38388006918203397829484569),(162,136904567431383),(168,5192928275960777912479512619638839),(169,633901773121823039080000839873),(170,1783494176009527342),(171,76472122102469014796402828),(176,1139547611433050305),(178,572025875844210733),(180,972883632652959878),(182,9372081013107238641757),(183,1139528365683712054),(184,138552692973661),(185,631424682789082378680002134103),(186,139101174456467),(187,314474552673908725871066841134),(188,14646962521644095184916),(189,8449599695888791519366),(190,106115624304785),(191,626465367841836621795769368721),(192,33249297426088228964261943),(194,8191345278856858181779),(195,69823915682440723631104146),(196,1144052860462039233),(197,66498779261062703823872144),(199,8523427208428701524114),(202,1035933475532513344),(203,1135043460573175935),(204,563017027187785773),(205,1040453574143393927),(206,1040457422232625204),(207,563003285842878496),(208,1144040757646008425),(209,1117015865843245181),(211,468421095859625989),(213,633901772937315062095686025361),(214,1013428125940678801),(216,1139547610023706840),(218,8486502186286723874976),(219,1144052860461785185),(225,1107991623890296884),(237,14295687321),(243,118761685950617),(250,1031441422388101253),(251,11611185204),(252,623991905946996018479191326856),(254,11074052148),(255,15369281588),(257,11610923060),(258,9335083949869669654580),(259,311998672226267961013171503148),(260,41211057896759131286836115241543286916),(261,16980582593),(263,14429986870),(265,140203236188338),(267,1148554810687791297),(274,70126147101300737210228788),(275,1040432129505288244),(276,1139527815391248529),(277,68725852823612),(278,38386567995586860485615637),(279,534854480019374285745644036149),(280,819690320177823768),(281,110016861721362977041907756),(282,3099219650765100589062),(283,74357535061916178460123286),(285,128103373414452),(288,8560320671284534231176),(290,53327991832593),(294,220455974060076),(296,3542202753600629358668),(297,255041944627725441412058374148),(302,77077286002053131256528948),(306,17114341428),(309,314474552969038610054706028588),(310,468429890140667909),(311,140200014659716),(312,3689641581156839342086),(313,70126147164342885387813012),(314,79169199546393),(315,79171347529760),(319,42540468498610611526863055548515278873),(321,30239925592079),(323,4686017986907825692697),(324,61026586763311),(327,12819341489),(328,16710631448),(331,118761685901447),(332,12953559092),(333,84023517582450822507331602),(339,123617277034373528068292625),(353,549493036313665555),(354,4685936917166730780727),(356,12282388532),(357,12550823988),(358,12013690932),(362,633902377916805766566206816407),(363,76171071383310058210361397),(364,9445872501803636498580),(366,468429891281559557),(372,103366039732276),(373,103366039601204),(374,97867541938228),(375,846774597487591476),(376,103365100077108),(378,59544245663954205842030668),(379,572010484829167671),(388,7047507517102942773384),(389,9334737114967692730421),(390,104465886920854),(394,37480537794747129469247564),(395,5172586446448372684998147017162884),(396,69826370838587),(397,33539064520726),(399,972878135564640407),(400,4686036000755102965813),(401,8214690355266556165292223898001429),(404,1139536064412590180),(405,139101174456372),(407,10847144912743133528070),(408,1139547059529613432),(409,136904768676053),(411,2089298657723290842374773225496597),(420,38388006895683750760710169),(422,4575067281746565644332),(425,232759024621528839717696741380),(426,12685000756),(427,17114554581),(428,69825297080375),(430,972895731307782297),(431,139101174472756),(433,3210026235790281318447),(435,12684992564),(437,16980090932),(439,623988277804234894565006475317),(448,4686035998006323879961),(450,311998672521564486079806349337),(453,15089819488501457166344),(461,140200551833772),(467,628940642424331268322118254734),(469,125358352932996),(477,2555858464184223903071264458350610),(479,33551491892913852274630695),(480,103366039478324),(482,3136266277794537988117),(488,2535548817783977116510075702648856),(490,314474553374961569013124489260),(493,1026926276277772352),(494,143617668984422439949571260420),(495,4612140932572455116853),(496,97926828761958441661038596),(501,14228693133),(504,95118829961350),(508,37782031208729609245204504),(509,572025879065714767),(510,463918594066161671),(514,53332018831392),(520,29319882602901321105727513),(521,100615448477828),(530,9408879915220948336793),(532,38388006918200099294650412),(533,224306412503116),(535,1807988108997328781321),(536,584377824689692690899568074804),(539,27808430162463454560198676),(541,563017030140936269),(546,574473395282612384192801513524),(550,454917993894682649),(554,5152341175953073646033802717618182),(555,544994935318478933),(556,9408960974515474677812),(558,4464566976134622248968),(560,69827377635407),(561,69827377619015),(562,38388006918205595376345110),(563,563016480653418504),(565,122106193817057960447385617),(566,4686035998007196393489),(567,34088551882759),(572,792721505079361671),(576,1139528367697166352),(586,1013430876934627473),(587,1013428673682931764),(589,66498631745681099364401285),(591,123709488275508),(597,56630687481875),(598,14351972260597132320786),(604,53332153065504),(605,4686036000755103023157),(610,307038751856827609554493038645),(612,1751930493294796804),(617,250090184470570408414202241044),(618,70126147123832480853164084),(625,572025879132741702),(626,572025878663061551),(628,123709353812121),(631,5152341175953073646125073592271008),(633,12953559214),(634,563000535318700052),(641,999917878962077846),(643,609131789255612997773428842548),(644,562985691710447648),(657,572010484829167648),(658,37782621459499023270576132),(664,309513120224451282288920018948),(665,14905541237433698803765),(666,12819292332),(667,1040432127760121943),(670,4685909891718528049156),(682,1148544363515281623),(686,981903480318443653),(688,8302007727800557142149),(689,468430991934496847),(691,77380587521269539922215072),(692,9335065899184054960180),(694,47832446869511),(695,66801010715975157009154181),(707,1153045214430617745),(708,4685941425715099918383),(711,1787985682753593353),(713,8523409190731657134287),(717,9408879932265995960495),(722,139103523578070),(726,37480242588286357860892692),(736,77682560721752317327098006),(737,562985691106353184),(740,9408947476910664884276),(747,9150598488138068787264),(751,37782953708079925550268453),(755,4990022472863264538348699038982152),(757,77077581330138584218648710),(758,139104932864213),(759,8597155632980245651604),(764,123709353566262),(768,626473225859542459765907554340),(770,3800475183379724541977),(772,14942101404230292226054),(773,468430992672546863),(774,609133602643964089856338354214),(777,572025876515356719),(779,1153060609606778932),(780,103366375276596),(781,1107986123714625588),(784,7822068051780827291668),(785,9408830365177337749556),(786,1148557009912176828),(793,139100502925364),(795,8322211925),(801,563003284903133229),(802,2576135920818977133846715372519468),(806,140204444491989),(808,8449577176787116400692),(809,1153060604707446836),(815,20937876489857849469331680205572841497),(816,77379554494590914934702240),(823,139100905914420),(826,215423027224516386338524807186),(827,129757876101284),(828,1107986125392363572),(843,124807187562548),(856,9445854480808056922164),(867,17115838899642535859787111778115502104),(868,980486899010267923875134799940),(871,720660063086346386),(882,53332421566486),(884,311998673296354778566795640857),(888,1130522268155822230),(894,1139537163924217958),(895,127008962683013),(896,4686022491057880162372),(900,136902151168150),(901,118761685459092),(903,124805576818740),(904,572024226576769071),(910,17593863946245),(914,14429610036),(918,1139516820879081524),(920,170161290143531123540902925155333061099524),(927,213856219611140),(929,216055242866692),(930,218254266122244),(932,213858904293420),(933,222652312633348),(934,572010485164728400),(935,224851335888900),(936,17181712577),(937,68725651234869),(938,31435871731116694447521808),(940,3350799),(942,959370085729984564),(943,3252501),(946,13503588686185123004494),(947,3186967),(952,68916889244808477129572404),(954,29017724939481407440912404),(955,3350811),(956,1139538264443338925),(957,3318049),(958,7896161326732369723446),(961,3252517),(964,2398355982997856133142),(966,3252519),(968,4686036000755103023164),(969,3350823),(972,217707194990636),(973,534854477731978009061391564837),(974,222105241501740),(975,224854020571180),(979,138001326964788),(980,4612154448319676325913),(981,220458121805900),(986,138554371514557),(989,37479061866044756433608726),(991,104465886666884),(993,3252549),(996,252565763055637102942576877574),(997,222657145061452),(998,14647120165776485146642),(999,217709342736460),(1000,14757823148216879308818),(1001,15052948535398095282194),(1002,218259904036963),(1003,224307217989731),(1005,76473708738658527365038268),(1006,77380587498732847335899188),(1008,3318109),(1011,3318111),(1013,15053106167432971141196),(1014,4685909891720541642807),(1015,1044961022799544372),(1016,117109935161396),(1018,1382787776889336104761167875889102554633805830),(1020,567041827846159126976353247292),(1021,2576175536109455283082613892792364),(1022,37782769240641387679481908),(1023,125350500294741),(1024,2990429),(1025,4612149944720048955417),(1035,1040455773166035049),(1037,32989040254996),(1038,4686022465765891211280),(1049,4612140935321771057205),(1050,7896161332229927927872),(1051,1842040971433844782),(1063,139102718173331),(1065,572025879065534511),(1067,74356059173768741388066903),(1069,140202699579596),(1070,968374537145335961),(1072,9445602264933595349137),(1078,1139534415010627648),(1095,468430990793498671),(1129,56631157776466),(1131,140750440792080),(1133,69827377741886),(1134,51682885672982),(1137,69825297276990),(1138,108313439240333),(1139,51682885427207),(1140,382838957366747161),(1145,1031444175731146949),(1146,69823436044574058253271172),(1147,391843406298685460),(1148,1013431976446238865),(1150,53327991848977),(1151,12282159236),(1153,51682885394454),(1154,14295408774),(1155,990910679573217414),(1156,140199410892852),(1157,34088551882774),(1158,1121520016569286852),(1160,50583374045204),(1163,1153060608667197633),(1164,51133398310982),(1165,10268893316),(1166,140203236188310),(1168,12953575596),(1171,84122438541444),(1172,127005875339414),(1173,57180846399558),(1175,53332488495121),(1176,8191178623127905370262),(1179,563017027993190445),(1180,1013427027099984005),(1181,106115690905654),(1183,468429892758446116),(1186,572017630178107414),(1188,572017632325853206),(1189,9371972926716114599996),(1191,69827377872958),(1192,5608368711287790272536),(1193,1315106069726666773),(1194,7932946711442341945396),(1195,572024229194113079),(1196,572025878461554743),(1198,9298226492169678004396),(1200,12953264180),(1201,136904567349401),(1202,84122707067016),(1204,30240126828564),(1208,959367336212602932),(1209,84122639433780),(1210,3320765255823988736044),(1211,136904298913985),(1212,1107986125593690247),(1214,12617670708),(1215,117110606028852),(1217,56823350899569048402034740),(1218,307040565614568480763785347140),(1219,16980385985),(1220,990910129816936500),(1223,122105234316143551899140102),(1224,77380661420849020724846743),(1227,125906363514932),(1230,1139529467276443796),(1231,14832804046),(1234,69521425955105634350530710),(1235,4095636583414302564358),(1236,972894627433701428),(1238,3763527634444456501268),(1240,4612231009513811648564),(1242,140204713124072),(1243,9445881522749001294014),(1244,571992890495336480),(1245,123709488152729),(1246,69825498669118),(1249,1148518522240155798),(1250,140754468642868),(1251,116556286443604),(1255,135802303840308),(1261,100615582834820),(1262,1031424930250530868),(1265,69827377725500),(1266,571992890495352870),(1269,10268876934),(1273,4685932415214894374937),(1274,5963711797206095146526712491319300),(1275,37782510954677715259981856),(1276,4095636601008770613294),(1277,4612231009514147192884),(1284,10000318516),(1285,103364361756724),(1286,130307698565256),(1289,95668518723636),(1291,563017030878896181),(1292,1040437629077045414),(1293,32989040255012),(1294,9113736533434378256436),(1295,70126220757660545743331415),(1296,55531511914578),(1297,53332622712849),(1298,16980336855),(1301,1824004580007124998),(1303,468430989786751023),(1304,34088551882790),(1305,16980091054),(1306,16980353230),(1308,67626743799828),(1310,130300517498972),(1311,9408839364679943987252),(1312,3984965149814021595204),(1313,139099228020788),(1314,77077544414123640489361580),(1316,4058752127208035762198),(1319,16979746868),(1320,69827377856604),(1321,571992890495377446),(1322,1013394038865330228),(1323,70427898945374173921443892),(1324,76472675504762084393787460),(1325,4095636603756207259692),(1326,1026926273861558336),(1327,972894630654484501),(1328,76775202269732942950096981),(1330,9298167925029462253616),(1331,423386198426705945),(1332,4685909891719534927897),(1333,1071983720075411639),(1334,67625804152854),(1336,2097345),(1339,70126147164337935236415580),(1341,4686035998007666155573),(1342,1787976884513071108),(1344,8117526774614708133940),(1346,1139528917520515124),(1347,990909028627644563),(1348,1148544913673560247),(1349,68727664648261),(1350,137999716352052),(1353,118757994471574),(1355,116009483796532),(1358,1153060608197492910),(1359,3837386693622905561120),(1360,6752080345311889596503),(1361,14496825497),(1364,572024229395554366),(1365,414377900196921350),(1367,141304358969468),(1368,141303955308668),(1369,9372063008604333727829),(1370,136905708314840),(1373,140200014692484),(1376,121505699340320),(1379,118209782014004),(1380,38388006891177951707627582),(1383,38386973832958183657906197),(1384,572025879132758024),(1390,123709488275639),(1391,414379000178581529),(1393,572010484829167686),(1394,135800693096500),(1398,1139528367697559616),(1399,68725986926624),(1400,127008022995127),(1402,30240126844950),(1403,53332153065494),(1406,391851654649405462),(1408,238708374114467845),(1410,14295687315),(1411,1040437078246555702),(1413,4021840609816753848364),(1419,38084963802053049397657676),(1420,1121531562716471449),(1421,136904768675993),(1422,563017030140862524),(1425,1121531562716569753),(1429,936844940499099784),(1430,1153058410315129045),(1431,70126220951342823417462991),(1437,8412580035474758303764),(1438,21442624430087),(1440,120411020501140),(1441,38387490413869084560539692),(1442,74357129229057803918368918),(1443,631423777164660360175984369734),(1444,1153027619761291424),(1445,8560320682279046381620),(1447,8214690364031415881901383115702304),(1448,105011884302430),(1451,38083524775852071021019158),(1454,563003284902903825),(1456,70126146709437536547643445),(1457,30238717452295),(1459,56631157776406),(1460,544991085953859592),(1461,1148544911525994674),(1462,9076811516241478590614),(1465,14362140743),(1468,9408884439714383716527),(1470,9335178527112722612397),(1471,7895855035226115022873),(1472,2109618216107587199033608698953798),(1473,117112150016204),(1477,1135033558257049705),(1478,968378385771675814),(1481,562985691240636452),(1482,4686036001857030864941),(1484,1764730585858829741027113144827908),(1486,1787976885586771972),(1489,56630687997974),(1490,628949711434202874278854492320),(1493,8117414157132810461236),(1494,270246217769164845),(1500,1026937271394050132),(1503,1040453574210543748),(1506,56631157809239),(1509,3173222820734921252885),(1510,3136320334185749331972),(1511,35738289020960),(1515,140754200223957),(1516,423386197420032007),(1519,8523368657785120546951),(1521,1139541013222342862),(1522,1139548708931281044),(1524,47832917008403),(1525,34088551653395),(1527,218254735982601),(1528,53332421550148),(1529,572010485097603104),(1531,544991085953605639),(1533,27203967239144243122667545),(1534,252558508504491642501588156455),(1539,1148555360443424943),(1541,69822679752751),(1542,139100905013300),(1545,1787959290313760772),(1547,4648867771589467684908),(1548,4648867771589669011500),(1549,69825498677327),(1551,563003834994483255),(1555,14429642884),(1558,4575283472122811891761),(1559,109408386940936),(1560,4575283473772683313201),(1562,562985690569318417),(1563,9076838533990616522902),(1564,563000535318634528),(1566,68725651284027),(1568,4685909879624235933721),(1569,118209782268051),(1570,544994935452770340),(1571,118207768879241),(1573,8523395679932775022742),(1576,123315045737117300424278060),(1583,9187478466036428349572),(1584,141295700901952),(1586,1040450275608510599),(1587,990910129817288852),(1589,572024229395554336),(1590,572025876515348512),(1592,3099363781346339233798),(1594,468427692124086289),(1597,122604070346814),(1599,25389656068923175989297158),(1601,71334445664062866655125668),(1603,68725181653069),(1606,9371981942711529709673),(1608,68726255476821),(1611,140203236122769),(1612,8412688192243149996164),(1613,8322490455),(1614,108311090102342),(1615,8043753310768959438996),(1616,1824027674583752780),(1617,1783495277937418316),(1621,9408979025202096079020),(1622,139104932864215),(1628,70126220933327874010955926),(1630,117110941712436),(1637,468427692862636064),(1638,47830903496711),(1639,563007134804754509),(1640,8449599695888791535749),(1642,3837386691975785865248),(1644,68726255427661),(1646,463906499438460975),(1648,2089231806845254059076751080964100),(1650,9799082121),(1651,16711950529),(1652,9076798001593970188423),(1653,1107989974220161199),(1654,68725584339004),(1655,139654017433791),(1657,454914145603756037),(1660,140754200223897),(1661,74357424381469331744276617),(1662,53332622385169),(1663,247727118711201797),(1666,9298113859840010362933),(1668,140204444491992),(1673,30238247649287),(1680,14362312789),(1681,14496768021),(1683,117106310848599),(1685,55313042283380487756718167),(1687,123709488275664),(1689,4612172460519162650677),(1692,74355948493304299130757207),(1699,1842020078028251140),(1700,74357498236005664011919492),(1702,869299194305134737),(1703,77379554463064068074348704),(1704,55531042127892),(1706,571990141984759834),(1710,990910679573217413),(1712,68916889258320926755881157),(1713,436884899660742676),(1718,1153060609606721729),(1719,127008694263961),(1720,441397847553171511),(1721,75323526398020),(1722,534838459649448171793478631492),(1723,436884899660742664),(1725,314470321470447071964445335577),(1727,4685941425712012869679),(1731,118757524668552),(1732,16979533911),(1733,571992890830938160),(1734,69826370822199),(1741,127006546518169),(1742,104465886683271),(1744,8486515701484524347494),(1747,572025875709927444),(1753,628947897455209185317934907527),(1757,4686035998007800373303),(1758,567041827846159105529970335794),(1762,139102651064473),(1763,869298093988085920),(1764,1153060607593439420),(1766,436896998315434009),(1767,37480722235160220412788773),(1769,53332153114644),(1770,16913375373),(1771,126449676361750),(1775,30528586971505176942649382),(1777,562985691509088288),(1778,1013431976446263501),(1779,571992890495352854),(1780,571992890495377430),(1781,4685864843627626668057),(1782,138554371571901),(1783,9076798003793396162695),(1791,10268852361),(1799,1013428673683030148),(1807,103915861745684),(1808,923346238124064922),(1809,35735805804561),(1810,76775866388575340004229286),(1814,423386197419933718),(1816,2089249138005804045390101610545156),(1819,12953534641),(1820,1040435979809603750),(1825,140754200338648),(1826,127008962560183),(1827,1842018980395655174),(1828,563003285440069692),(1830,15436030057),(1833,9445872513898734149806),(1834,1139532205316579349),(1838,127006345191577),(1840,76170886956420411942076580),(1841,1040437629076996246),(1842,563000534513369133),(1845,140754200477925),(1848,140204444491929),(1852,12282355862),(1859,140204444491991),(1860,126451958079573),(1861,572025879535558743),(1863,68726724984891),(1864,35735805788177),(1868,4649079455616703496238),(1873,8744783632612264771732),(1877,4685936918815998140441),(1886,1139534415213011092),(1887,125357547167876),(1889,468427692258304017),(1891,1837521980522930254),(1895,1035875748755726361),(1896,454892702778163205),(1901,114905944997896),(1902,463918596079673369),(1904,56630687506451),(1905,4575080794195117850661),(1906,33539064520742),(1907,495453140528414807),(1920,563017029335531597),(1923,8301994206003069091976),(1925,15301812329),(1927,9664471121),(1930,4685941425714630418487),(1933,563009331411722260),(1934,1139548160517742780),(1937,468422195505823751),(1942,38386900045993434027507756),(1943,544991085618315332),(1945,123709689569425),(1953,126452360929359),(1954,136903760969752),(1955,3763342978061292322820),(1958,140198000640052),(1959,1108016365720871095),(1960,17114603713),(1966,13503588675189469765710),(1967,136904567357623),(1968,562985691240636436),(1971,10847153946333620658230),(1972,1819489987813892140),(1975,16980287540),(1978,3542193746401240399948),(1980,9445800424966601416864),(1987,1783478785128718412),(1992,8560325178182092259462),(1996,391847256133115929),(1999,117661570228361),(2016,391851654649405465),(2019,454910295165779973),(2022,1315079681447600149),(2025,968378385771577497),(2028,140200014823577),(2029,436884902143983641),(2031,1842007985816510510),(2032,572013783833829438),(2034,468430991934283783),(2039,69827377856572),(2048,495453140528382039),(2051,972894628239057046),(2059,68723436593188),(2060,572024229798355023),(2061,454910295635566617),(2063,69825901322327),(2066,468427692728123400),(2072,68726724976693),(2073,463918595878346759),(2077,4575224926977527496780),(2081,3763397025106856566790),(2085,1819524072808636460),(2088,860257354729111639),(2091,240189082819664412155060797484),(2095,869299194305052825),(2100,123616465476733266517180420),(2105,1567320846489067599),(2106,1819489987679658030),(2107,563017030409134125),(2111,572024230267854903),(2113,100615448576132),(2119,4095641094161963606038),(2122,6752310062980900307046),(2127,454899300049461268),(2149,69825297096763),(2167,140200014872726),(2175,106115154198660),(2189,237713202851774116047855476780),(2190,141304358772860),(2191,1318976),(2195,454899300049502253),(2198,391858251249393671),(2203,972865490711117847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722154 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d140d2c0f501fd 0x18dc449802f108e 0xbe01488c71142 0xbc46385ed1191) (w 0xa445086371126 0xa4e3948a70805f 0x15ba14acb0521fd 0xa5415b807319ca)) (q (w 0x339401a4073960a 0x1b440e48b0504de 0xa4c4654035805e 0x4414a42938afe) (w 0x406421584f11a8e 0x67c53388710d72 0x5cc45b42958a96 0x1a6c01288bf042e))) (q (q (w 0x232c14a85ba82e7 0x22fc533887102e6 0x5ce4418293004a 0x1ca44388a691195) (w 0x6ec4178a7100e6 0x1e620b9c88302e6 0x3443a280a50c86 0x2d8c66e8de301ae)) (q (w 0x6f41a182bb11ee 0x1b7c31f88b68527 0x294417854b03ea 0x35dc02d805f00ce) (w 0x2961a18d6301a2 0x294085810f01ed 0xa4c4388b0504de 0x6f40cf80ed1196)))) (q (q (q (w 0x22fc0178b7302e6 0xa445088c7004a 0x21c401a8276814b 0x2942dd8a670a7e) (w 0x6f40cf80ed1196 0xbc5b981730752 0x22844638025117e 0x3fa01ac8ad0052)) (q (w 0x211c07a84bd1e8a 0xeaa01ac035118e 0x2cb4341890d1aba 0x14640f287330ba6) (w 0x14643998e430aca 0x193446540a59106 0x29407488471bd6 0x134304814e81db))) (q (q (w 0x5341d881070216 0xd0c0dc8067199a 0x2e0c6b080d2809b 0x14642e588f91e66) (w 0x4d402940d38aca 0x34c2c8855d001e 0x13441784950812 0x3d7c68488cb039a)) (q (w 0x211c07688710d36 0x146406f856501d2 0xa445080a5004a 0xd601788c7006a) (w 0x13644c8dcd1165 0x2aea029c695042d 0x29655d81350826 0x22844638adf0521))))) (q (q (q (q (w 0x22b40b888930052 0x34e01a802f0da2 0x20144198e650465 0x128c15d90331c8e) (w 0x276c87740df8686 0x18e42fd820103f6 0xf3c31e8a21116e 0x37c4388e491a66)) (q (w 0x2dcc57188cb09ea 0x128c0b88025117e 0xd0c01488a11126 0x22b40698d05118e) (w 0x34e01a802f0da2 0x1fa06fcce71105 0x224c06f80db0d72 0x34c463802f006a))) (q (q (w 0x39ac40188b681bf 0xd44498025117e 0x232c3938695005e 0xbe06988c701be) (w 0x2a4c08380251bad 0xbc42381df0a3e 0xd406988a11126 0x38b2014c8c70052)) (q (w 0xbe2bf89491af6 0x2e0201ac0db00fd 0x15f458b407f8b62 0x87465c40d38af2) (w 0x220461384010c6a 0x28940a980dd0866 0x33441f18571153a 0x37e257857109ba)))) (q (q (q (w 0x17d40e5827312b9 0x18d42ec804f0bee 0x37c44388c30d46 0x22ea06fc4af05e6) (w 0x33c06f887f05b2 0xaec17186a90a4e 0x37e0148a1b03d6 0x33c46484af1339)) (q (w 0x22945f28d6c81d3 0x37c07480cf10f6 0x22206fc2bb05c6 0x3240c8818d03c2) (w 0x17642fa86e10d26 0x334445f86a30c6a 0x33c17983650ae2 0xa435487350e76))) (q (q (w 0x2a1c0c74089895e 0x22445b40c981ba 0x286c0f582bb05c6 0x72c11184ee8113) (w 0x213c4ce800f0d06 0xca431a86ff0bb2 0x1cd40448527113e 0xb8c06786a90e76)) (q (w 0x642044c0290576 0x13441f18dd51bda 0x176402785f70bea 0x22fc25786a30c6a) (w 0x33c50d81eb05e6 0x149c36882bb05c6 0x3a645b80290d52 0x22fc31a85d9165d)))))) (q (q (q (q (q (w 0x2d0447988a1095e 0xaec17180cf0ff2 0x37c50d81eb01d2 0x2322044c8b70112) (w 0x44b453684a1045e 0xc041408f470086 0xc2c0888f990a4e 0x1aa42ed808909c2)) (q (w 0xb8c0688a1b003a 0x22a206fc0290576 0x7404488bd0a7a 0x37c15d82e31436) (w 0xd9488f8ea28113 0x33c4418e55122e 0x64a074c2bb05c6 0x137488f802d1d7e))) (q (q (w 0x33c45f8e5506ca 0x3de15d82e301db 0x177c2f187cd0d91 0x3fbc35c854b0a86) (w 0x232c50d82bb13c6 0x3a407b873a81ff 0x228425780ff1192 0xb8c06884bd0d52)) (q (w 0x3a60148f0b0576 0x74074853d1195 0x22406f82bb05c6 0x22642388ad1436) (w 0x7540d9809304a9 0x63c417813102ea 0xf3c06e892118ea 0x18d42ec85f70ef2)))) (q (q (q (w 0x7ac45f88a11106 0x2efc26881848127 0x17642fb80dd031e 0x393445088830dfe) (w 0xb940f580930c52 0x322049c0290576 0x228472a8c67223e 0xce404980cf117e)) (q (w 0x26b2064c8c90127 0x1f447ae40dd959e 0xc00f867d0e02 0x1e7c29287d51022) (w 0x59406e8799049a 0xe15d86b90e22 0x388432a83711ef1 0x13c2fa85f71462))) (q (q (w 0x447c82184af0d46 0x393445088830bb2 0xb940f580030c52 0x12f415d82f31a26) (w 0x1ae4388816501ba 0x10c1f040038052 0x1d146098bef0602 0x3d7206fc7990f86)) (q (w 0x19f429f87d11836 0x13c3ea8811031a 0x9343cf84af0d46 0x22842ec911f0f32) (w 0x35c06880df1c9a 0x1cd43888003019e 0x24c0b286b9067e 0x1aa446580dd0192))))) (q (q (q (q (w 0x12f401482bb05e6 0xe45688b70672 0x1e2c12582151dc9 0x4243d687430696) (w 0x13e12f87bb0992 0x55402ad04300a9 0x13c35c833f0e22 0x344c1728ed104be)) (q (w 0x2184417404f8576 0x304c237805d06e2 0x1ae438881550e8a 0x12bc07687351192) (w 0x3444508883223e 0x1aa406e804f01ae 0xa400185db0672 0x1543cc40039196))) (q (q (w 0x211c00188ac809f 0x37445040038112 0x229a02ac0290026 0xa40098055009a) (w 0xe42388ad0006 0x9f41b98b63009d 0xed450d83b104b2 0x302c5fe404d99fe)) (q (w 0x6f41bc8a531372 0x1341a0833b1196 0xc42388ad037a 0x59c60987728007) (w 0xdf4192857b1216 0x286c00e86c106b2 0x13615d82e301a2 0x23940bd813702fd)))) (q (q (q (w 0xd940c98c67150e 0x22dc72a889300ab 0x95c0b281ef1192 0x220c88f804d19c2) (w 0x7406780d11142 0x35fc4748a1b05c6 0xa414382bb0c5e 0x253c30380c0809b)) (q (w 0xf241b88a3111b6 0x6ec39a882f056e 0x1e7477181790da2 0xce46bf86a90f32) (w 0x18bc88f8883009a 0x17601482bb05ca 0x15c40bf8245105d 0xcfc18d88c9020e))) (q (q (w 0x220c14388a100ba 0x328a02ec029009a 0x50c0a08c13204a 0x344670831b2196) (w 0x18bc6bf805d01ae 0x17602680290576 0x39540678055116d 0x98c46480b3188a)) (q (w 0x95c124816504be 0x2284441911f00ba 0x13414382bb1afe 0x2282026c0290c5e) (w 0xa4143804d0026 0x3104465404d9196 0x3445b1874b20ea 0x5c66e81bd01ae))))))) (q (q (q (q (q (q (w 0xc45682bb009a 0x14dc4614003908e 0xa4185857f10ea 0x1aa43688188802f) (w 0x2bc4450404d8052 0x220c438804d002e 0x16200bc003117e 0x21c4441804d818a)) (q (w 0x179a02ace4d1e16 0x3c3c0338cfd0aee 0x16658281ab105e 0x36244508013095e) (w 0x21c435283811192 0x1760de8029117e 0x28d400982d1030d 0x11ec46488a1171a))) (q (q (w 0xe047128a1f053a 0x8842ec8f4f1c8a 0x393478588710d4a 0xea439d805d0c52) (w 0xa400186a9002e 0x15c45040179196 0x18bc44188711542 0x1a9c02c40578052)) (q (w 0x36244508013095e 0xe0439d88711192 0x1aa402b83a9037a 0x5c46580290c5e) (w 0xe42388ad0006 0x2dac09a8691120d 0x6641034017923a 0x2cf453685b3037a)))) (q (q (q (w 0xa047a3867511ce 0x3e6418080d701a2 0x15e15d89ad0222 0x5e04d8ac1002d) (w 0x170c1c28ccd022d 0x1bdc00b888314ca 0x22843548527007a 0xa44648003000a)) (q (w 0x26c417401790e2 0x5c0de81bb1106 0xc2c464805710e2 0x1437b88bf1142) (w 0x230a00bc0290006 0x297c3a940578dfa 0x349c45040598042 0xa40018005007a))) (q (q (w 0x163c58083e080bb 0x67c3e78b170f86 0xa43178aef0972 0x15f41dd408987ea) (w 0x18143728a490c16 0x21c40888f990cbe 0x2240de888300e6 0xfd47708ec3105e)) (q (w 0x1437b805d1142 0x18bc001803d097a 0x211c4568029002e 0x3af45ef89048007) (w 0x1762b0849a802f 0xf72044c6350145 0x21b444b40938042 0x140c2438c2e8137))))) (q (q (q (q (w 0x28e2cb850d1a5e 0xc3c1e182cf1c6d 0x387c18740b3871e 0x8840ec838f0166) (w 0x2e7420f40c18d4a 0x902058c0b10f9e 0xc5c2588a450566 0x2de43318f9f001a)) (q (w 0x18d47a78e450bd6 0x88434e85d90dfe 0xd0419d8454801b 0xaec4f2881b1a26) (w 0x21c2062c6350bb2 0x31609d80c5035a 0x220c748882f0d46 0xa400288cb130e))) (q (q (w 0x1c4451c88928193 0x41c2cb804f16da 0x206c6898de90676 0x427c45f86a30006) (w 0xa400288cb1106 0x406c56e889281bb 0x5e286801681bf 0x11042a888010c8d)) (q (w 0x113425284cd0bca 0x5c4498d5107ae 0x9b484f80dd10e2 0x22fc2d780c9116e) (w 0xc46489871106 0x36c75e8892802f 0x31478540c9819e 0x3247488017105e)))) (q (q (q (w 0xc46489871106 0x1446588bf0d46 0x66c00740178052 0xdc40d784a102d6) (w 0x1f5c51881070cfa 0x165c00880651da2 0x1c44027879f2086 0x232c45f82bb1a26)) (q (w 0x23d2027c029000a 0x143425785651aba 0x1ea444940659886 0x88402688b700ca) (w 0xa4002887100aa 0x8402740558752 0x1540b281e50d72 0xa400288cb117e))) (q (q (w 0x164c02e8bbe809f 0x143425785651a5e 0x13c06780db1126 0x13e45f81e50b2e) (w 0x2b7445b80891125 0xd0c190887101be 0xc00b804f1106 0xa400288cb117e)) (q (w 0x26b40608870802f 0x123c20e404f917e 0x3cb43bd8a8b038a 0x1b4465853306fa) (w 0x17c59e85770332 0x19d47a384f114da 0x3e6457a83710502 0x22fc2d782bb0222)))))) (q (q (q (q (q (w 0xea40148d891192 0x13e02780d101ae 0x19c4f184671ee9 0x1cc059882f0672) (w 0x14dc45b85850b06 0x2a24110804d1196 0x79402788710d4a 0x362446488bf0b5e)) (q (w 0x13601480511126 0x41c2a7822b1205 0x232c00389c30fca 0x134c2f186131e46) (w 0x19dc78588b704da 0x19ec15f81eb0442 0x21c431e84410572 0x13d478d82e305ce))) (q (q (w 0x23241a188bf135a 0x107a003c0291b12 0x285c78588b70bc6 0xb5c536805f0cee) (w 0x7ac0e686751e8e 0x4445c98af506c6 0x36244648343117e 0x35c06788930aca)) (q (w 0x134441800701a2 0x5c450802900a2 0x2ba027c0030b5e 0x20bc45b82b90b0e) (w 0x412c23586410332 0x1cdc1b884410646 0x1ae425d89e31fde 0x22fc2d786a90dee)))) (q (q (q (w 0x15946c488c90686 0x228402888931106 0x9c45cc40558052 0x20bc01b81b9186a) (w 0x176431a800d0bd6 0x36244648343116e 0x3611080291142 0x1fa42ef84a90a9d)) (q (w 0xaf480b90310ea6 0x388c5cc84671a8e 0xd0c01481b900ce 0x24c403d908280bb) (w 0x339479980a106de 0x1962ce81cd192e 0x1944178c3500b9 0x232c0068b0506ae))) (q (q (w 0x344027887100aa 0x159400380cf01ae 0x22fc2d7804d1106 0x1444498d891192) (w 0xa400b88a10006 0xfcc6438c50800f 0x28c20f84231126 0x24c083801f1da2)) (q (w 0x1dec0e280670296 0x1e643ce879f02f2 0x18bc2d782bb1afe 0x23246d380210752) (w 0xa400288cb130e 0x159426c400d841e 0x36c449850d095e 0x238a006c00d019e))))) (q (q (q (q (w 0x13341f984390eea 0x224c20f84230996 0x33846978bef003e 0xcec5f58f330f32) (w 0x206c1bc8a250682 0x18bc2d782bb19ba 0x3a4441780051196 0x220c00188a10192)) (q (w 0x3cca00bc029000e 0x78c2cb8105144a 0x3a44417801710e2 0x3444185fd0192) (w 0x5e00380031142 0x173428680351125 0x278c29f8597039a 0x232439b86b90686))) (q (q (w 0x232c0068883002e 0xc35488a1000a 0x253a006c029000e 0x369c5a18975111e) (w 0x18bc1fd901f09c6 0x5e014802107ea 0x19ec3a98e650ff5 0x163c8348f750162)) (q (w 0x5c3e7842b01ae 0x18bc1fd901f09c6 0x5e0148ee107ea 0x3dd43f185630159) (w 0x1b7422089190a9e 0xe8c2ce8b47142e 0x2fc1a188710d42 0x5c4658f511106)))) (q (q (q (w 0x362402883f51192 0x18bc00185af001a 0x107a001c029000e 0x5433e832f09ce) (w 0x14943ea8001003e 0x5543c689690576 0xc42340019036 0x21a400288768007)) (q (w 0x306482182fc800f 0x2224002887a801b 0x226c00288b2802b 0xd60b78874802f) (w 0x13640d825f12d1 0x13e1a08bad1b15 0x119c2c2857f2235 0x4a42b688e708de))) (q (q (w 0x40f887990852 0x1c444b480211036 0x8d2000c0290d72 0x3d8450d846f045a) (w 0x861a183791bd2 0x138c1fd83d504d5 0xa4317901f07ea 0x3b9c23488d280ab)) (q (w 0x7b433886730a62 0x286c0898e650332 0x18bc15d8fe5009a 0x31fa026c3470052) (w 0x74718825317d2 0xaec7f28f611726 0xd0c014862f0036 0xfec80f811e80bb)))))))) (q (q (q (q (q (q (q (w 0xd0c014862f0036 0x134536819880cb 0x206a026c3f50576 0x2232036ca1b12a6) (w 0x2ff452940738136 0x25c450407b86f2 0x24e01e88988113 0x254204bc54b0fd5)) (q (w 0x35bc001409b8c6e 0x28645f88a1115a 0x2a4c090812b02d1 0x118c2308f2e8147) (w 0xc18f8a92815b 0x8f420383f0815f 0x33bc6ff82b114d6 0x3f4c6218e630d1e))) (q (q (w 0x88409680bb10ba 0x2c60018029000a 0x12ec43483711cb9 0x2ce44f80030642) (w 0x22b2051c0a30005 0x14444980030bf2 0x2ee01480a1115a 0x4067807d1e0d)) (q (w 0xc84441863102ca 0x146c45b88c903a6 0xc05088ad00d2 0x14444980290176) (w 0x601480a1115a 0x1e6c7a380430075 0x449c50d80b9003a 0x206c06783631bbe)))) (q (q (q (w 0x10e07a80028077 0xa402880f90125 0x2840008003115a 0x1f680380028003) (w 0x1f205cc1d30005 0x146c05c807d9236 0x400188ad0dfe 0x28445680511126)) (q (w 0x13a46d040018052 0x2842708001115a 0xea05cc0030052 0x22d478580bb0576) (w 0xc4568da10a36 0x138400080570686 0x383a01dc0290142 0x3d846de80cf07d2))) (q (q (w 0xec05c886f0576 0x368428d80570686 0x22b427080290002 0x1f201dc0030142) (w 0x22040f4807d9272 0x46d0851b0076 0xa405084e1115a 0x76c00140018006)) (q (w 0x4fc054403b90e2 0x2324054c0010006 0xa425e85fd00d2 0x22401440b98076) (w 0x8d417140b98172 0x2ee001813f05c2 0xc41380f50451 0x14442578c4a8183))))) (q (q (q (q (w 0x31406088a4818b 0xecc38381bf0aee 0x1ec13c827b050a 0x279423780bb0676) (w 0xc4858107009e 0xaec25e85fd0002 0x12ec05c803b06f2 0xec05c83790bfa)) (q (w 0x1a46dd88c8809f 0x17f400080b9009e 0x28a027c03b0052 0x774450807b8a22) (w 0xa402780150006 0x3060148d270173 0x3163af878d13e9 0x2ee15d81150175))) (q (q (w 0x74001813f06a5 0x32615d82e305c2 0x3e1c1c1854b0ea5 0x242c57a82810192) (w 0x7406287b70176 0xc09f82e105c6 0x220a00ec0010576 0x74400140c5809e)) (q (w 0x9e40b5804481a3 0x564006817d1bfe 0x41c08a8397034a 0x232c19c82bb16ae) (w 0xc0e8800301ea 0x2e400e833f068e 0x3042fe84bd009e 0x3f64432400d818a)))) (q (q (q (w 0x13c0068889160e 0x1094438401d8006 0x417c1e382ab0e6a 0x16bc01486a91276) (w 0xc0ee85fd0002 0x740148069001a 0x6a40c586ce808b 0x325c04e8099133e)) (q (w 0xa8400181dd01ea 0x1994155821d072a 0x1cd45a4409989c2 0x13cc155809910ee) (w 0x16bc35481dd008a 0xc00685fd0002 0x7600e802900d2 0x5407080b1114d))) (q (q (w 0xa4006801d000e 0x25a006c04f0006 0x18c3a6841d08c6 0x4fc4fb81c10926) (w 0x1e743bd879f0006 0x15fc1ac816509ca 0x3240aa8129003e 0x1a425e888709ca)) (q (w 0x42bf82bb17b2 0xce45d2401d8052 0x236c06481d106e2 0x15fc37b85af0d52) (w 0x622022c0030052 0x1bdc2d780638d52 0xa403480010133 0x17f4027800d003a)))))) (q (q (q (q (q (w 0x15fc29b8864803b 0x742fe8001001a 0x1a404c401d809e 0x17f4000800d0052) (w 0x14441ae401d803a 0x2660ee80a2809f 0x42d780630051 0x1b4400686f70bfa)) (q (w 0x246c03b400d818a 0xd94016818d0006 0x3400e88a50ae2 0x31400181dd01ea) (w 0x31400181dd00f6 0x766cd8868801b 0xb66dd82f710f1 0x128c5b08a2114c1))) (q (q (w 0xb444c816d1112 0xa4179803d0b5e 0x2cc43d40638da2 0xf403188a700ef) (w 0xa400685fd0002 0x18d40b6894a80c7 0x1b4403183210686 0x220c2fe8001007a)) (q (w 0xa2031c029001a 0x18c46488a11b12 0x342fe80010026 0x348c6e940638052) (w 0xc01e8899114e 0x16bc01486a90a42 0x1ee00685fd0002 0x14840ee8aa30005)))) (q (q (q (w 0x16bc00180630d52 0xa400685fd0002 0x342fe80010026 0xf446540638052) (w 0x219a051c029013b 0x14dc43280b194f6 0x42bf800d00c6 0x1dc00680a30bfa)) (q (w 0x1de2fe800d0146 0x8dc49781cf0901 0x1a3c7298e250a7e 0xc4c127873b0d16) (w 0x1a940928929061a 0x232401a8aed0442 0xc354852100ee 0x42d7803d00c6))) (q (q (w 0x1de014800d0bfa 0x15fc031853710e1 0x1ee2fe800100f6 0x15fc6e983c511b9) (w 0x1ec00e40a395c6 0x4c031800300ee 0xa42fe8001001a 0x340548880801b)) (q (w 0x1f2c04b83de803b 0x3da42be85790f3e 0xd0c1fc80c906e6 0x4fc66e83d1224e) (w 0x7444182bb0006 0x964036401d897a 0x1e0c7ef8a1b076a 0x12340698f870856))))) (q (q (q (q (w 0x15f415d8cdd0b6a 0x175426240638af2 0x106c497843d00fe 0x4fc2be80630eaa) (w 0x3a62031c3f50006 0x12a43aa8563091a 0x18c46990011446 0x2e2c02b888719ba)) (q (w 0x34001813f003a 0xa403482bb097a 0xa24447828a803b 0xaec1068283145e) (w 0x41c00f8d7480c7 0x1e7417f8be90e96 0x1b615d8003182e 0x164115844105e9))) (q (q (w 0x1b419f8e8f0ea6 0x10c001851b03a6 0xc09f804d1fca 0x16203bc3f500c6) (w 0x74c036815b193a 0x18c03b8b67020e 0x10c7f2804d07ea 0xc28d813f032a)) (q (w 0x13402e40598052 0x3402c8003027e 0x44dc17f40598002 0x54202ec2bb0006) (w 0xfd40e9805d223a 0x1645c588d10086 0x40148069001a 0x7445680030a36)))) (q (q (q (w 0x16600688be803b 0xadc00f8f0f0835 0x5545ab83c314fa 0x3441d482bb0672) (w 0x2ec2558c7e803f 0x18bc7f28003027e 0xe5c00f406d8052 0x18c026806d1196)) (q (w 0xc09f862f07ea 0x7e01484bd00b2 0xea419c8c61078d 0xe5c00181d100da) (w 0x12f402c801f11a2 0x7e00e802900d2 0x7a402cc51b00f9 0x7400f8063915a))) (q (q (w 0x7601480890006 0x3400181db10dd 0x7600e803a803f 0xf5201dc4e91159) (w 0x3a2c440886502ca 0x36ec438406d8052 0x74006806d00ef 0x2194026805480f7)) (q (w 0x194026c003027e 0x1ee00e807b0002 0x22b428d81d300b9 0x10c1bc8fe10afe) (w 0x1ec02b8035110e 0x1a400e800d0006 0x114438405d8052 0x7425e8063008b))))))) (q (q (q (q (q (q (w 0xc02e802900d2 0x1ee2bf8f1480c7 0x74403d80591159 0x18c5c58057006a) (w 0x74006800300ba 0x7a02cc02900d2 0xa200fc05905e6 0x7400f803b1a56)) (q (w 0xea00fc00300b2 0xc02c801d1542 0x1a400f8b8b00ae 0x764508029001a) (w 0x2c200fcab31131 0x2ea01dc06d1b76 0x1340288de90686 0xec00088ad0efa))) (q (q (w 0x74354808f003e 0xa201dc029001a 0x3a24022404d9936 0x116368800d0052) (w 0x43be816500a9 0x7c026803b008a 0x3400e808f0d52 0xc84440403b8052)) (q (w 0x1aa400f404590de 0xa4006801d011e 0x34ac0518890803f 0xbcc00e8029001a) (w 0x175a026c01f0076 0x13400088ad00ca 0x7c00e80290d52 0x1563178aa08003)))) (q (q (q (w 0x601480011935 0x13445680511125 0x1ca026c01d0052 0x13402b863700aa) (w 0xec00f80010752 0x6014800d003a 0x762a685451591 0x1c2a000c0011141)) (q (w 0x400185110086 0xee28881e6803f 0x7c01480130001 0x21483985ac8087) (w 0x1f8425382c30d7e 0x17547e3898f0e96 0x11bc4498bcb0d8e 0x4fc15d83791afe))) (q (q (w 0x10c050801f0006 0x220c438800109c2 0x427080290112 0x165c1b8811a809b) (w 0x14fc0e38ac9024e 0x278c67684410a2a 0xd0c50b886710d6 0x34001813f0042)) (q (w 0x8635c800109c2 0x236c5e586590ee9 0x26941b884e3129e 0x26ec093859707de) (w 0x219443e851503be 0x7c001802110f2 0x13427080430142 0x2aa010c00d0002))))) (q (q (q (q (w 0x2f2c093859706e2 0x3d8428a80cf03be 0x22640038015002e 0x7c021804d0042) (w 0x400284e10006 0x18bc01440078052 0x230c6e28012802b 0x40068003002a)) (q (w 0x28200ac0070052 0x138401480150c5e 0x253a00ac0070002 0x294c02283790bfe) (w 0x21c400a8007001a 0x1c0068029032a 0x1400680070342 0x4a003c0290002))) (q (q (w 0xc0038001009e 0x264001400d8052 0x145445640138002 0x40018013002b) (w 0x2ba003c007001a 0xc00381c7002a 0x1dd2000c0010086 0x2b9401c400388d2)) (q (w 0x144407d81ff1352 0x1e0008651095e 0x60477086e50775 0x18bc1fa8fc106ee) (w 0x3522006c11115ee 0x113c6f681f912fe 0x18d433b86ff0fde 0x40ff86a30bb2)))) (q (q (q (w 0x5639d89c48027 0x5e0008f6f1191 0x1aa424f80010029 0x5600083a9000a) (w 0x30da00fc0011edd 0x14e46f740218d46 0x2b940738433001e 0x14444c480710ca2)) (q (w 0x7fc42380fb000e 0x220a003c8a10002 0x1c00b80299b76 0x22b407c8846800f) (w 0x17d2003c0070073 0x32f400340438d2e 0x32a003c00103fe 0x1ed42fb40458002))) (q (q (w 0x5c36886350cee 0x2a02026c00103fe 0xd5c60388f3133e 0x2a5c57288cb01de) (w 0x407d81ff151a 0x2caa003c847000e 0x159451f862319ca 0x40eb859d0202)) (q (w 0x11b4284881c809f 0xde47ed81bd126e 0x32f444140598d72 0x1c0ff901900b2) (w 0x22b400080170d72 0x17665e887a80b3 0x22fc4f980131105 0x16400380170da2)))))) (q (q (q (q (q (w 0x27cc02e4013915a 0x7fc02c80131136 0x3f6a009c001000e 0x6f449b8aa90232) (w 0x91202cc6b906f2 0x463a88fd18e2 0x4e009808880bb 0x4f2031c0011979)) (q (w 0x22b4017c111005e 0x4a43e74065802e 0x12e40a6871d00be 0x1b9400681bd15de) (w 0x194441806d8222 0x4c0ff8063002e 0x4e4568001000e 0x2282032c479001d))) (q (q (w 0x1c60008013093e 0xc0c16083f7134d 0x41fc6f38afd126e 0x44435c828706f2) (w 0x1ee31780be80e7 0x19543ae826900c9 0x1343f7844f1baa 0x176431a86770dfe)) (q (w 0x20bc03d81d7117e 0x7fc3688e2300e6 0x400b81110b5e 0x1340318882809b) (w 0x4c0ff800700e2 0x3ccc02740078002 0x1e00388c68027 0x1e4c4fc862f1ecd)))) (q (q (q (w 0x12e427280970a86 0x15fc745843b0b76 0x1c438404d8d72 0x90c1478d9c800f) (w 0x265a027c21f047e 0x1e00380010202 0x7fc55a810115c9 0x17d2032c001000e)) (q (w 0x2d2c38783e31bda 0x40400080170da2 0x7fc31c806509aa 0x232a003c001000e) (w 0x295a029c88300a6 0x19600081010532 0x3e42038c44514a1 0x952039c00f00ea))) (q (q (w 0x194c10d866f01aa 0x403782470486 0x90c10e866e80fb 0x3c03980751416) (w 0x1d600080e700fa 0x40ff8a431191 0x403889e280fb 0x90c10d8a1280ff)) (q (w 0x278a042c07300de 0xce446586d102e2 0x400380f305e2 0x23e00081ff00fa) (w 0x284a042c0010109 0x7fc04f800101e2 0x290a04cc001000e 0x23c04c800103fe))))) (q (q (q (q (w 0x2c72047c8471142 0x1c43c813300e2 0x1c600086b90b5e 0x26642489611109) (w 0xf4465807700f9 0x26a03bc08f000e 0x1dc41c884d1b76 0x1de0478007007a)) (q (w 0x91c1338a0d0085 0x58a021c00103fe 0x57c5468ae51322 0x15dc11d8911019e) (w 0x27c46088d3010a 0x128c0ff80e70a42 0x1fb446786370a92 0xcc439e889510e6))) (q (q (w 0x16bc1d4800709c2 0x23c03b88490002 0x2bb40ff807080ef 0x222427088350c52) (w 0x258443c8637007a 0x2132038c001000e 0xf4038883d05ee 0x1dc118808f000e)) (q (w 0x403b80990002 0x10cc2d3820880e3 0x1f7433f864901fa 0xdac30b87db1b92) (w 0x40038725144a 0x1f6003889280ef 0x1e941c580610551 0x328c6508ec70e8a)))) (q (q (q (w 0xd3418e835918d6 0x412d85490a8e 0x28ac3d282a880c3 0x16fc2c0843700f2) (w 0x96c08680610b76 0x1e241d88beb1816 0x6f41bc89b917e6 0x1f401e88cb00c3)) (q (w 0x1e60388871000e 0x1882042c03d036d 0x24846a688250376 0xb2c17880cf000e) (w 0x23e00081ff05d2 0x192c1588c830409 0x2141af8697011e 0x216000800703fe))) (q (q (w 0x21e2047c0010655 0x1c403c8007010a 0x1e40db8882810b 0x1da04cc007007a) (w 0x1de0038aed0e76 0x11c67d8b7f029d 0x8f4294805b19ca 0x16bc024821b0c6a)) (q (w 0x40ff8007027e 0xaac49080828093 0x1a2c1658b7d04aa 0x1dc17882e9019e) (w 0x4fc2d7853f181a 0x40ff8007007a 0xaac0248a0880ef 0x13341e7820504aa))))))))) (q (q (q (q (q (q (q (q (w 0x33c34882cd0596 0xbc417489cf0d2e 0x10403b888306be 0x2fea020c00103fe) (w 0x10404c404997e6 0x10603c8071010a 0xce40008a3d0861 0x435c81ff13c6)) (q (w 0x1de34b8a7680e3 0x1da03cc22505e1 0x10446340778002 0x224c58d8d208083) (w 0x1040038639108e 0x90c14680ee8107 0x1abc0378739048e 0x18e40738a1d00e6))) (q (q (w 0xea436885af03fe 0x9442380830522 0x1be00080070082 0xde41d8833900f1) (w 0x7fc31c8e6b1562 0x18dc4508699000e 0x1c4498001037a 0x20c0b088828107)) (q (w 0x18dc45086991192 0x3982041c0071126 0xbc43878b4b06ce 0x2422042c001019e) (w 0x16c1238043055a 0x214748814f105e 0x7fc31c80711196 0x1c44985490da2)))) (q (q (q (w 0x1bc4388083037a 0x1da021c0010082 0x18e402986b90532 0x21c4041854903fe) (w 0x220c003889300de 0x10600080410086 0x10e000800700f1 0xbb2029c00105d1)) (q (w 0x4101406f8002 0x1de00082ea80e3 0xbc203cc00105dd 0x408040838002) (w 0x2660008102810b 0xb22050c00103e5 0x416540a38002 0x2ae000835e8153))) (q (q (w 0x25ca057c00106d5 0x430b40b18002 0x2e600086188167 0x18ca05dc0010c35) (w 0x41aa40bf8002 0x31600086788183 0x260a064c0010e49 0x439640cb8002)) (q (w 0x356000877081a3 0xd32005c0010015 0x414c40d78002 0x37600080e281b7) (w 0x235a06fc0010fe1 0x41e040e18002 0x3a600089b081c7 0x2772076c001139d))))) (q (q (q (q (w 0x44fd40f18002 0x3de0008f4c81eb 0x287207ec0011411 0x452140ff8002) (w 0x40e000897c8203 0x127a082c001149d 0x452a41098002 0x43e000897e8217)) (q (w 0x15a2089c0010691 0x454241158002 0x46600087fc822f 0x3ea079c00101e5) (w 0x401940fb8002 0x46e0008baa8067 0x2b9208fc0010c45 0x43f741218002))) (q (q (w 0x4a600081fe824b 0x1e9a095c00112c1 0x4283412d8002 0x4d600082268263) (w 0x9a09dc00103f9 0x40fb40278002 0x4fe00086b0827b 0x8ea073c00101cd)) (q (w 0x4011414b8002 0x53600089968047 0x125a0a8c0011415 0x413241538002) (w 0x3be00080ee82ab 0xaa0adc00112a9 0x422c402b8002 0x5860008fcc82bf)))) (q (q (q (w 0x2b1a0b1c0010b91 0x40e141658002 0x5a6000897082cf 0x67204fc001013d) (w 0x4025416b8002 0x6000825c8097 0x23240948101108d 0x3fbc676864482db)) (q (w 0x18320b7cc51106e 0x3c0404a86070242 0x24dc0b7854d09c6 0x253c2bb865b1e86) (w 0x22435c837911b6 0x13844b188c71c9a 0x4ac44185fd0bb6 0x3fc59140958252))) (q (q (w 0x3fe09480070c72 0x231c02880951141 0x22b40b6807d01fe 0x296a04ac8470082) (w 0x236c4a7833d068a 0x1b9c02140ff8f22 0x4a433b863500ea 0x10e04a88bf108e)) (q (w 0x22fc0218007013d 0x1044564043812a 0x1afc296870480eb 0x181c495903a812b) (w 0x19cc3fa409f8cb2 0x27c38187070ce2 0x7403f409f812a 0xde402080071126)))))) (q (q (q (q (q (w 0x15342a2812e803b 0x2c2c3f380c680ff 0x31e49b86d90f3a 0x1a04342803100f1) (w 0x1a3c0924121800e 0x1c08a807907d6 0x2f8a08ac0af0252 0x1a1c3468f1d19d2)) (q (w 0x48408a80fd0062 0x7446480af144a 0x7342cb812909c2 0x10ca00ec075000e) (w 0x173c6e4867f168a 0x2bc2b580b30ace 0x41fc06780028063 0x1ac35b807912ae))) (q (q (w 0x10421a86491e3a 0xc62001c0af0ad6 0x107c06b84c3077e 0x5040a183b1179e) (w 0x84404f83ef1556 0x27946bf8de70b82 0xde427082b90d22 0x10cc22d80530c5e)) (q (w 0x56c01880ed0006 0x10446480af144a 0x165c094837909c2 0x1d40038893039a) (w 0x30f406340038086 0x24dc7a1816f0a9a 0x1ae44a788db10a6 0x138402085db0006)))) (q (q (q (w 0x1c44985fd06f2 0xc62898ab48007 0x1d40018145118d 0x22fc31a801c8007) (w 0xee40da40038006 0x4dc67485c10096 0x3f434885970ea2 0x794076808300a6)) (q (w 0x4a40b5897701b6 0x9440bb401d800e 0x220a020c54d0a8a 0xe03a8003003a) (w 0x232c46386950061 0x1d427080030112 0x231c0128ece8007 0x2284003889300a2))) (q (q (w 0xe02180750006 0x21c200ec0db00ed 0x2341d340038006 0x1ddc05e8de68063) (w 0x10ac160833d1aaa 0x24c44a404392ea 0x54c623815c8097 0x1ae28a80f303be)) (q (w 0x1d6424803d1099 0x3c09b80310121 0x2bc2b58f330236 0x165c0648ce5144a) (w 0x39c007403183ae 0x1e6001812901e2 0xc0a6816501f9 0x13c03c8074811b))))) (q (q (q (q (w 0x6c45686290a46 0x4a400386a900a2 0x24645080030046 0x18e40278079108d) (w 0x1f40468091118e 0xc01380230252 0xc3410c80c0809f 0x52408383b106e2)) (q (w 0x53406780230672 0x13e0278003004e 0xc01181671105 0x34443d4079809e) (w 0x18dc03c86a71192 0x1f402781290006 0x22840b8891080f3 0x5340678007115a))) (q (q (w 0x1f403c86d10006 0x1a6c4634007811a 0x2284441805102ce 0x13c03e808d000e) (w 0x211a001c0030046 0x249c0ac40078076 0x3cc0e3813b0047 0x13e09381010192)) (q (w 0x225c02d8ad108d9 0x3940278159104a 0x2ee405880c9038e 0xc003883d024e) (w 0x225401d8848800f 0x20ea003c8a1000e 0x1c43c887b0076 0xee02c88c8800f)))) (q (q (q (w 0x1e60018c751055 0x17946188c2d0b7d 0x6f44f9860300f2 0x3b946c68aa91e16) (w 0x26f412d80d70d82 0x6f44dc83b11816 0x72400183cf06f2 0x15c4057811701aa)) (q (w 0x1e600186d1095e 0xea03ecaa90185 0x2d3c825403b80f2 0x11b440e83b306f6) (w 0x2bbc636907718d6 0xec43840798d72 0x19c1e984228077 0x16ec1548ca10926))) (q (q (w 0x1d243ce80970f42 0x23601f85890f3e 0x1f635c807d129d 0xec4636825b011a) (w 0xde445c81bd1372 0x96c03e408d8006 0x6f44dc83b118da 0x22e4046862d06f2)) (q (w 0x72405a407d8006 0x15c408b80d5079e 0x1f400188cd095e 0xde40de83b10672) (w 0x3c05b8816811b 0x3d1c01080110866 0x2fac7728107021a 0x20c415280d70116))))))) (q (q (q (q (q (q (w 0x289408b80d50392 0x12bc0de80c90ae2 0x230419c825b119a 0xc1bc88b90c5a) (w 0x6f44dc83b1011a 0xec439807d06f2 0x643d54011800e 0x1f443d087590e9e)) (q (w 0x660de84ad0fa6 0x646b885d513e5 0x35c360835918d6 0x302c4de810d04b6) (w 0x3f6c3c483b117d6 0x4600888928033 0x22741bc80590031 0x1c0de801110d2))) (q (q (w 0x1e45688830006 0x4608780e3001d 0x1a9c0b289050175 0x3f404140198272) (w 0xdc41d8813d0672 0x5940628311019a 0x1a9c01380a30272 0x26409d806e8043)) (q (w 0x8601080068077 0x86410f8a330021 0x28c0158535061a 0x4403c88a48023) (w 0x222c44e803b11fe 0x1c01380a30042 0x6444d40218006 0x860038021111a)))) (q (q (q (w 0x8443c801910f5 0x13c4644007800e 0x23240b880e88033 0x1c25e88b7009e) (w 0x1802010c8470006 0x32c09681eb0a7e 0x16607980af0202 0x58414d87670efd)) (q (w 0x24fc33d84a704c2 0xf5c26384cd1482 0x1f666c8ac880f3 0x1e404a804f1192) (w 0x21041bc88a90c62 0x324403e404f8006 0x84027886a80f3 0x1844384021800e))) (q (q (w 0x363430387c8809f 0x2da40a7845d1dca 0x2d8c605842f01ae 0x2fac4dc83b1179e) (w 0x22b203ec3d706f2 0x860038021009e 0x2fea027c3390195 0x231a045c1bd19b2)) (q (w 0x16446440218042 0x21f41ed8a5d01ea 0x166001883b10fe 0x2bc4078a590ec9) (w 0x152409987cb130a 0x10142dd8ccb0a7e 0xc43f887d097a 0x1c02c8884811b))))) (q (q (q (q (w 0x2f3459d40598042 0x29640a3805f0e02 0x16dc05781a70846 0x12f429f81330a8e) (w 0xc52e887d10fe 0x306c0898dce80bf 0x17c2dc8457127e 0x29745f883db011a)) (q (w 0x17e001887f10fa 0x16042a385b30091 0x1cfc5fb83008093 0x19ec253877f0992) (w 0x24fc51082610142 0x17c0248cf308ae 0x221443e805907b6 0x1c010887f10ca))) (q (q (w 0x1c429a40218006 0x4e40648311001e 0x59435380498146 0x3a010c02100b3) (w 0x8a02fc105017e 0x2bc08281511236 0x3d4464402381e6 0x22740e3802300e3)) (q (w 0x1c41f889b0006 0x226c03080211146 0x8e010887b000e 0x2fc02f85350f7d) (w 0x8c43480710056 0x84451889d1136 0x371a003c003000e 0xaac010c0db0396)))) (q (q (q (w 0x4f403b80a904aa 0x8e042806301b6 0x3e007813b0105 0x8e09580231079) (w 0x1bdc015c01f0311 0x59402f4061800e 0x20415b847880bf 0xa5c02e8433104a)) (q (w 0xc5dc81cb006e 0x3e07e800e806f 0x3245128529006e 0x18444b80ab0256) (w 0x1c0d180070046 0x76042801c8047 0x1bdc011802b1119 0x4ac4234023800e))) (q (q (w 0xde00188b68057 0x1b4401b8315117d 0x8202ec0031e16 0x14c6d9864f0472) (w 0x1bc4348868d0de6 0x1a8c2038bbf18ca 0x28d4219843500ba 0x3c0048137052e)) (q (w 0x2ac37b80c9144a 0x12f40958529032e 0x1a011c0070046 0x8c456405d832e) (w 0x4f40ab40239142 0x38dc2198021010e 0x14a40478a25052e 0x414007801f0256)))))) (q (q (q (q (q (w 0x1c01188a30156 0xf5c08c400780ba 0x8e31681188043 0x12634c81650091) (w 0x2ec189821f1209 0x236c2c0808a80bb 0xde401b8893137a 0x21c446488471106)) (q (w 0x22840248bd719f2 0x18600386f70e72 0x1fc1eb804f13c5 0x18603088ac809f) (w 0x3cc0984071803e 0x32a03bc6990a2e 0xf5c316803f0822 0x1dc42383791126))) (q (q (w 0xdc0578105001e 0x1c03088a100e2 0x1c450804910e2 0x220c0038025117e) (w 0x143c032403f915a 0x224a024c4af0666 0x22fc31680490042 0x9446488ad116e)) (q (w 0x82c003803f0006 0x1e450803f000e 0x864648d89118d 0xb4003403f800e) (w 0x1c014803e805b 0x138402a80348053 0x1bc09d89da8093 0x88435289eb0626)))) (q (q (q (w 0x28c0248057026a 0x126270809b006a 0x21cc0b489db0021 0x18dc0248849112a) (w 0x12601480071192 0x18643880270099 0x219469585371101 0xc32030c57f00c2)) (q (w 0x37c2bf821916a2 0x196051816913b6 0x212403285231129 0x1844428873004e) (w 0x12601480070092 0xd402a853700ad 0xcc202ac57f09c2 0x23fc00384e10022))) (q (q (w 0x138419880a30076 0x1544668873000e 0x132008c0070052 0xa44418007037a) (w 0x4646380110092 0x5c4e382c510f1 0x4469086a90afe 0x37a014c00709c2)) (q (w 0x1a6c69c80a3073e 0x22ec43a88c30146 0x1c00f8003004a 0x348444980110052) (w 0x4fa00fc00709c2 0x1bdc4238f450e72 0x12f400f86d10022 0x36ec75588808053))))) (q (q (q (q (w 0x4401280070052 0x7e00f802d003e 0x28c34d90511a71 0x15fc45b88bf10e2) (w 0x7c0088025000e 0xd443940118006 0x4ec3488c98803f 0xc0318085003a)) (q (w 0x4409584e10a4e 0x4f40414029800e 0x22d41108a18805b 0x224201ac0030146) (w 0x15fc01a80f50a6e 0xbc46388711a56 0x1c014803f0056 0x1a6c42b40298022))) (q (q (w 0x2dcc534402b8146 0x29c01284e1117e 0xbe00380110052 0x22dc438802b117d) (w 0xa40178003004a 0x1e45680070022 0x251457e908f08c9 0x172008c11106f2)) (q (w 0x42400340298146 0x19ec78087748057 0xecc4f283030282 0x1c2d78c0b050a) (w 0x41fc4ac846906f2 0x420c73c402f8d72 0x28c01d80df160a 0x211c0358006806b)))) (q (q (q (w 0xcdc398403f9142 0x2542ea80d9183e 0x10c07f8775094a 0x1c2d7802f19b2) (w 0x24dc4a788db08d2 0xfc01b8beb0d72 0x424449402f86f2 0x25d2017c007005e)) (q (w 0x1fea021c37b015a 0x1c2d78ac906fa 0x17545ca86b901d6 0xc413a807c8093) (w 0x1bdc43880151126 0xdc01f88a1000e 0x228402f88c90752 0x336402140159192))) (q (q (w 0x224c03c8c9107ae 0x21c40138add18da 0x5435c802f20ee 0x3c2c45080070b5e) (w 0x228200ac003006e 0x2b402040278056 0xf5c074837f0092 0x9c44980791922)) (q (w 0x261c46480370b5e 0x3c2c00380151106 0x54441820f0006 0x13c43840159142) (w 0x220c01b85af00b2 0x6c446481091126 0x231c4bb85970a26 0x9e4508007002a)))))))) (q (q (q (q (q (w 0x144c01386290d65 0x5445088c70d32 0x35cc0854015800e 0x1c1fa8ba3020e) (w 0x9e00a803707ae 0x4601b80110029 0x2bf41818607129d 0xae00a83790222)) (q (w 0x352017c97901f9 0x3e444940318d22 0x5400388c700a2 0x4401a8870807f) (w 0x224c010803f108e 0x5400388c700a2 0x1594018801c8023 0x144449800301b6))) (q (q (w 0x44441800703b2 0x17b4008c015118e 0x31ec6f2401d800e 0x137c01983ed0756) (w 0x14641bc8565010a 0x44003801d1192 0x2c841401d8006 0x1c28c803b0052)) (q (w 0x74438869b0146 0x1742005c0030022 0x353c33080671db6 0xdc31681d901c2) (w 0x5414888bf07ea 0x2cb428c80250d06 0x2c44180070e66 0x18b401340078022)))) (q (q (q (w 0x9445f8037108e 0xac00388930022 0x18dc0088025117e 0x2e00a80071126) (w 0x2e8c083802f0175 0x1a6c0518025117e 0x224c008800b10e2 0x21c2005c015000e)) (q (w 0x2e8c08381110e12 0x224c00588830522 0x4401288bf000e 0x646904007802a) (w 0x1c00b80750096 0x4600380888017 0x3b8416e80dd1ac5 0xff408883f500f6))) (q (q (w 0x12f400884e1003e 0x1c00580370c56 0x2e4638007013a 0x25d200ac011118d) (w 0x5e2a18097054e 0x5c2dd8c3920ad 0x378c54f8cd516ba 0x5e0df862b0baa)) (q (w 0x122458b80d31789 0x175466780170eaa 0x2c01c80070c56 0x18ac00a801b0096) (w 0x21da00bc007006e 0x5c41c800701ee 0x6607c88ac802f 0x1c03d80070019))))) (q (q (q (w 0x2c00b80070dd2 0x1b3a005c015006e 0x360e380f3008a 0x33aa005c00b118d) (w 0x5635080a30742 0x229a00bc0350015 0xf4646801b00b2 0x2c2fe80170096)) (q (w 0x37a00bc003000e 0x20a00dc0150146 0x233a00ec0fd0182 0x1c0058017014a) (w 0x2409d801c803f 0x5c4678015003e 0x232a004c0070016 0x1c036400b800e))) (q (w 0x4ec31d8072802f 0x3448d8123023a 0xb542cd401d8006 0x341d28665043a) (w 0xea400e873d01de 0xf400880690b5e 0x2c01e80190016 0x1b))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,9408848388922501374088),(1,229),(2,17114521721),(3,127),(4,16643842113),(5,254),(6,1116992773414658113),(7,12617662598),(8,991318),(9,1148541614669078673),(10,17114259631),(11,37783396411919996394332185),(13,17114505399),(17,4612149944720854523972),(18,2040039),(22,12617883796),(27,100),(30,17114497145),(41,12617924772),(43,1035945570361876582),(52,139102516093015),(55,11946721428),(66,1745045),(76,14295408773),(81,1499315),(87,2072765),(89,140754468946140),(92,12617965732),(96,1548462),(121,1253525),(125,14295441557),(129,1540243),(130,2072723),(143,1148538862936686737),(158,1417381),(165,15637618825),(170,2089153),(175,1148554806459408530),(177,1148553158802571397),(207,563003285842878496),(265,140203236188338),(319,42540468498610611526863055548515278873),(388,7047507517102942773384),(409,136904768676053),(427,17114554581),(461,140200551833772),(682,1148544363515281623),(722,139103523578070),(759,8597155632980245651604),(786,1148557009912176828),(806,140204444491989),(1023,125350500294741),(1069,140202699579596),(1154,14295408774),(1202,84122707067016),(1242,140204713124072),(1243,9445881522749001294014),(1306,16980353230),(1367,141304358969468),(1403,53332153065494),(1419,38084963802053049397657676),(1420,1121531562716471449),(1421,136904768675993),(1465,14362140743),(1515,140754200223957),(1583,9187478466036428349572),(1611,140203236122769),(1612,8412688192243149996164),(1615,8043753310768959438996),(1621,9408979025202096079020),(1622,139104932864215),(1639,563007134804754509),(1652,9076798001593970188423),(1680,14362312789),(1731,118757524668552),(1771,126449676361750),(1809,35735805804561),(1820,1040435979809603750),(1848,140204444491929),(1859,140204444491991),(1864,35735805788177),(1902,463918596079673369),(2122,6752310062980900307046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2722154 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x211a00ccc97023d 0x4c416400d801a 0xd5c00b8e231156 0x44401e800500ae) (w 0x4e00b88c8800b 0x15947118019105d 0xf40028111010a 0x1a40048013115a)) (q (w 0x34008800b007a 0xf2002c8c710e2 0x3600388c50036 0x1bc18480471209) (w 0xf41cd813d00a6 0x88484a8e390016 0x140518009001a 0x84c460400d800e))) (q (q (w 0x14051800d119e 0x2592002c0070012 0x14746c3400981e6 0x36449800501f6) (w 0x2282008c1270011 0x41c00680111bae 0x2600280250012 0x224c2a480030ffd)) (q (w 0x26d445088ad1192 0x240a58b1b1632 0x1400586951ce2 0xc0168caa8013) (w 0x32640b18c9e801b 0x2442340118bde 0x22845b9827e8013 0x2abc31686c517ae)))) (q (q (q (w 0x22dc43888bf1192 0x4e0018695004a 0xccc25786950021 0xc012850f0aaa) (w 0x2c00980088023 0x16c0004013800a 0x3a440a789b7104a 0x340c18a35019e)) (q (w 0x16bc0de80af0166 0x1c8436280090d2a 0x4c002800b112e 0x223465685a48003) (w 0x1400988970002 0x16a462f40018006 0x2c5a006c0110132 0x2284088819f15ee))) (q (q (w 0x17543168ccf001a 0x6f401288b7117e 0x2c0008003000e 0x643880050012) (w 0x2c000864d1159 0x33a2000c893000a 0x4f442d80530d22 0x32ac312800f146a)) (q (w 0x1a6405781050166 0xc00287210d8a 0x2c0008d211192 0xf5c01188be8007) (w 0x140128003006e 0x3b7445040038002 0x2c45f88ad1d0e 0x40018871004a))))) (q (w 0x57a000c0050012 0x1406080b90206 0x220c0058001002a 0xb02aa) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h56 h58 h59 h64 h78 h79 h92 h100 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u84 Z925 84),Z1808,Z2606⟩,⟨⟨(R u78 Z288 78),Z4072,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨(R u78 Z504 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z709 78),(R Z1574 u15 15),Z2390,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z971 84),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2643⟩,⟨⟨Z372,(R (R Z4129 u56 56) u120 120),Z372,Z372⟩,Z1180,Z2064,(R u121 Z3038 121)⟩,⟨Z542,(R u21 Z1461 21),(R Z2270 u100 100),Z3291⟩,⟨(R u79 Z764 79),Z1597,(R u79 Z2421 79),Z3545⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1038 84),(R u37 Z1913 37),Z2771⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),Z2124,(R u57 Z3118 57)⟩,⟨Z566,Z1511,Z2330,Z3318⟩,⟨(R (R Z798 u14 14) u15 15),Z1652,Z2467,Z3632⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R (R Z2830 u53 53) u56 56)⟩,⟨(R Z481 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,Z3186⟩,⟨(R Z616 u92 92),(R u78 Z1540 78),Z2366,Z3417⟩,⟨(R u78 Z817 78),(R Z1737 u33 33),Z2551,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),(R (R Z1812 u97 97) u100 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4078,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u36 Z2016 36),(R u121 Z2940 121)⟩,⟨Z515,Z1384,Z2221,Z3239⟩,⟨(R u78 Z718 78),(R u79 Z1582 79),(R Z2406 u15 15),Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,Z981,(R u37 Z1879 37),Z2647⟩,⟨⟨Z391,Z4133,Z391,Z391⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2076 57),Z3052⟩,⟨Z546,(R u85 Z1481 85),(R Z2275 u100 100),Z3297⟩,⟨(R u79 Z768 79),Z1606,(R u79 Z2427 79),Z3557⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3937,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),Z2796⟩,⟨⟨(R u65 Z449 65),(R (R Z4163 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1521 u14 14),Z2341,Z3323⟩,⟨(R u79 (R u78 Z805 78) 79),Z1656,Z2480,Z3651⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4055,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2852⟩,⟨Z489,(R (R Z1336 u92 92) u122 122),Z2188,Z3200⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1544,(R u78 Z2370 78),Z3424⟩,⟨Z822,Z1758,(R (R Z2565 u58 58) u178 178),Z3749⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z956,(R u36 Z1821 36),Z2626⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R u85 Z1158 85),Z2026,(R u121 Z2944 121)⟩,⟨Z522,(R Z1390 u92 92),Z2253,Z3247⟩,⟨(R u78 Z722 78),Z1586,(R u79 Z2412 79),Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1019 84),(R u101 Z1895 101),(R u36 Z2661 36)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,(R u84 Z1219 84),(R u121 Z2096 121),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),(R u37 Z2284 37),Z3306⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2437,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z462,Z4167,Z462,Z462⟩,(R u121 Z1277 121),Z2154,Z3158⟩,⟨Z598,(R u78 Z1529 78),(R Z2353 u14 14),Z3328⟩,⟨(R u79 Z809 79),(R u36 Z1723 36),Z2486,Z3666⟩⟩,⟨⟨⟨Z178,(R (R Z4061 u56 56) u120 120),Z178,Z178⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨(R u78 Z496 78),(R (R Z1340 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R u78 Z650 78),Z1553,(R u78 Z2374 78),Z3430⟩,⟨Z903,(R u36 Z1770 36),Z2586,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3871,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z967 84),(R u36 Z1834 36),Z2636⟩,⟨⟨(R u79 Z343 79),Z4123,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1168 85),(R (R Z2058 u100 100) u120 120),(R u121 Z3028 121)⟩,⟨(R Z534 u15 15),(R u21 Z1449 21),Z2261,Z3260⟩,⟨(R u79 Z757 79),(R u79 Z1591 79),Z2416,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3924,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z1028 84),(R u37 Z1907 37),(R u84 Z2688 84)⟩,⟨⟨(R u1 Z408 1),Z4145,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨(R u79 Z557 79),Z1500,(R u101 Z2304 101),(R Z3314 u120 120)⟩,⟨Z794,Z1641,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u21 Z1077 21),Z1957,Z2823⟩,⟨Z474,Z1293,(R Z2166 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z612 u92 92),(R u78 Z1536 78),(R u78 Z2359 78),Z3390⟩,⟨(R u79 Z813 79),(R u36 Z1727 36),(R u121 Z2516 121),Z3701⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4068,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1129,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨Z500,Z1355,Z2204,Z3225⟩,⟨(R u78 Z701 78),Z1560,Z2383,Z3471⟩,⟨(R u84 Z921 84),(R u36 Z1775 36),(R Z2592 u122 122),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,Z1809,Z2607⟩,⟨⟨(R u78 Z290 78),(R (R Z4075 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨Z505,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z710 78),(R Z1577 u15 15),Z2394,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3903,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z972 84),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2644⟩,⟨⟨(R Z375 u136 136),Z4130,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1182,(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨(R u79 Z543 79),(R u21 Z1462 21),(R Z2271 u100 100),Z3293⟩,⟨(R u79 Z765 79),(R u79 Z1598 79),(R u79 Z2424 79),Z3546⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u84 Z1039 84) u92 92),(R u37 Z1914 37),Z2773⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),Z2126,(R Z3129 u53 53)⟩,⟨Z567,Z1513,Z2332,Z3319⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1653 u92 92),Z2468,Z3635⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4049,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z2849⟩,⟨(R Z484 u14 14),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2181,Z3188⟩,⟨(R Z617 u92 92),Z1541,Z2367,Z3418⟩,⟨(R u78 Z818 78),Z1755,Z2560,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3822,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R (R Z1813 u97 97) u100 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4114,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1154 u151 151),Z2020,(R u121 Z2941 121)⟩,⟨Z516,Z1385,Z2222,Z3241⟩,⟨(R u78 Z719 78),Z1583,(R Z2408 u15 15),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2649⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u84 Z1213 84),(R u57 Z2080 57),Z3095⟩,⟨Z547,(R u85 Z1482 85),Z2276,Z3300⟩,⟨(R u79 Z771 79),Z1609,(R u79 Z2428 79),Z3560⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R u101 Z1935 101),Z2797⟩,⟨⟨(R u65 Z450 65),(R (R Z4164 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1524 u14 14),Z2343,Z3325⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1657 u92 92),Z2483,Z3661⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R u85 Z1107 85),(R u37 Z1973 37),(R (R Z2854 u117 117) u120 120)⟩,⟨(R u78 Z491 78),(R (R Z1337 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1545 78),(R u78 Z2371 78),Z3425⟩,⟨Z883,(R (R Z1760 u97 97) u100 100),(R (R Z2567 u58 58) u178 178),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z957 u17 17) u20 20),(R u36 Z1822 36),Z2630⟩,⟨⟨(R u79 Z334 79),(R (R Z4120 u56 56) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),(R u36 Z2029 36),(R (R u121 Z2945 121) u122 122)⟩,⟨Z528,(R Z1391 u92 92),Z2255,Z3252⟩,⟨(R u78 Z723 78),(R u79 Z1587 79),Z2413,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1021 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2675⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R u84 Z1220 84),(R u121 Z2100 121),(R (R Z3102 u92 92) u122 122)⟩,⟨Z554,(R u85 Z1490 85),(R u37 Z2287 37),Z3309⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2439,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1939 101),(R (R Z2802 u117 117) u120 120)⟩,⟨Z463,(R u121 Z1280 121),Z2156,Z3166⟩,⟨Z600,Z1530,(R Z2354 u14 14),Z3351⟩,⟨(R u79 Z810 79),(R u36 Z1724 36),Z2487,Z3668⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4062,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨(R u78 Z497 78),Z1341,Z2198,(R Z3209 u122 122)⟩,⟨(R u78 Z651 78),Z1554,(R u78 Z2375 78),Z3445⟩,⟨(R (R Z904 u17 17) u20 20),(R u36 Z1771 36),(R Z2588 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3872,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z968 84),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2639⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1169 85),(R (R Z2060 u100 100) u120 120),(R u121 Z3029 121)⟩,⟨(R Z538 u15 15),(R u21 Z1452 21),Z2262,Z3261⟩,⟨(R u79 Z761 79),Z1592,(R u79 Z2417 79),Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3925,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1031 84),(R u37 Z1908 37),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),(R Z2112 u97 97),(R u57 Z3111 57)⟩,⟨Z558,Z1501,(R u101 Z2317 101),(R Z3315 u120 120)⟩,⟨Z795,Z1642,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u21 Z1078 21),Z1958,Z2824⟩,⟨Z475,Z1294,(R Z2167 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z613,Z1537,Z2361,Z3412⟩,⟨(R u78 Z814 78),(R u36 Z1728 36),Z2541,Z3703⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4069,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨Z501,Z1358,Z2205,Z3226⟩,⟨(R u78 Z702 78),Z1562,Z2385,Z3473⟩,⟨(R u84 Z922 84),Z1782,(R Z2593 u122 122),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,Z927,Z1810,Z2610⟩,⟨⟨(R u78 Z291 78),Z4076,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1142 21),Z2009,(R u121 Z2938 121)⟩,⟨Z509,Z1378,Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z711 78),(R Z1579 u15 15),Z2399,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3907,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u37 Z1873 37),Z2645⟩,⟨⟨(R Z376 u136 136),Z4131,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1190,(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨(R u79 Z544 79),(R Z1470 u157 157),(R Z2273 u100 100),Z3294⟩,⟨(R u79 Z766 79),(R u79 Z1599 79),Z2425,Z3550⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u84 Z1040 84) u92 92),(R u101 Z1932 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1254 57),Z2135,(R u121 Z3132 121)⟩,⟨Z570,Z1515,Z2335,Z3321⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1654 u92 92),Z2473,Z3644⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4050,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z2850⟩,⟨(R u78 Z486 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2183,Z3198⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1542 78),(R u78 Z2368 78),Z3420⟩,⟨(R u78 Z819 78),Z1756,(R (R Z2562 u58 58) u178 178),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R (R Z1814 u97 97) u100 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u79 Z331 79),Z4115,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1156 85),(R u36 Z2022 36),(R u121 Z2942 121)⟩,⟨Z520,(R Z1388 u92 92),Z2250,Z3245⟩,⟨(R u78 Z720 78),Z1584,Z2409,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),(R u101 Z1889 101),(R u36 Z2650 36)⟩,⟨⟨Z401,(R (R Z4137 u56 56) u120 120),Z401,Z401⟩,(R u84 Z1214 84),(R Z2086 u33 33),(R Z3099 u122 122)⟩,⟨Z548,(R u85 Z1484 85),(R u37 Z2278 37),Z3302⟩,⟨(R u79 Z772 79),Z1620,Z2429,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3939,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1936 101),Z2798⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1525 u14 14),Z2346,Z3326⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1658 u92 92),Z2484,Z3663⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4057,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u85 Z1108 85),(R u37 Z1974 37),(R (R Z2855 u117 117) u120 120)⟩,⟨(R u78 Z492 78),(R (R Z1338 u92 92) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1546 78),Z2372,Z3427⟩,⟨Z900,(R (R Z1761 u97 97) u100 100),Z2579,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z959 u17 17) u20 20),(R u36 Z1825 36),Z2632⟩,⟨⟨(R u79 Z335 79),Z4121,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),Z2046,(R u121 Z3026 121)⟩,⟨Z532,(R Z1392 u92 92),Z2256,Z3258⟩,⟨(R u79 Z751 79),Z1588,Z2414,Z3517⟩⟩,⟨⟨⟨Z87,Z3917,Z87,Z87⟩,(R u84 Z1022 84),Z1905,(R u84 Z2677 84)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,Z1222,(R u121 Z2102 121),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),(R u37 Z2290 37),(R Z3311 u120 120)⟩,⟨(R u79 Z776 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2444,Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1940 101),(R (R Z2803 u117 117) u120 120)⟩,⟨Z469,(R Z1282 u81 81),Z2158,Z3168⟩,⟨Z606,(R u78 Z1532 78),Z2356,Z3352⟩,⟨(R u79 Z811 79),(R u36 Z1725 36),(R u57 Z2490 57),Z3670⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4063,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨(R u78 Z498 78),Z1352,Z2201,(R Z3210 u122 122)⟩,⟨(R u79 Z656 79),Z1557,Z2376,Z3447⟩,⟨(R (R Z906 u17 17) u20 20),(R u36 Z1773 36),(R Z2589 u122 122),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z969 84),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2641⟩,⟨⟨(R u79 Z346 79),Z4125,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1170 85),(R (R Z2062 u100 100) u120 120),(R u121 Z3036 121)⟩,⟨(R u79 Z539 79),(R u21 Z1456 21),Z2265,Z3262⟩,⟨(R u79 Z762 79),(R u79 Z1595 79),(R u79 Z2418 79),Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3929,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u84 Z1036 84) u92 92),(R u37 Z1910 37),Z2753⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1242 57),Z2117,(R u57 Z3112 57)⟩,⟨Z562,Z1504,Z2325,(R Z3316 u120 120)⟩,⟨Z796,Z1647,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨Z146,(R (R Z4046 u56 56) u120 120),Z146,Z146⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2826⟩,⟨Z479,Z1296,(R Z2168 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z614 u92 92),(R u78 Z1538 78),(R u78 Z2362 78),Z3413⟩,⟨(R u78 Z815 78),Z1729,Z2547,Z3706⟩⟩,⟨⟨⟨Z285,Z4070,Z285,Z285⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z502 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,Z3227⟩,⟨(R u78 Z705 78),Z1566,Z2387,Z3475⟩,⟨(R u84 Z923 84),Z1785,Z2594,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3820,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z929,Z1811,Z2613⟩,⟨⟨(R u78 Z293 78),Z4077,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1143 21),Z2011,(R u121 Z2939 121)⟩,⟨Z512,Z1381,Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z717 78),Z1580,(R Z2404 u15 15),Z3496⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u37 Z1875 37),Z2646⟩,⟨⟨(R Z377 u136 136),Z4132,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1196,(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),(R Z2274 u100 100),Z3296⟩,⟨(R u79 Z767 79),Z1601,(R u79 Z2426 79),Z3555⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3936 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u84 Z1041 84) u92 92),(R u101 Z1933 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z4162 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1256 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z576,Z1518,Z2340,Z3322⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1655 u92 92),Z2478,Z3645⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4054,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1104 85),(R u37 Z1971 37),Z2851⟩,⟨Z488,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2185,Z3199⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2369,Z3422⟩,⟨Z820,Z1757,(R (R Z2563 u58 58) u178 178),Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3824,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z955,(R u36 Z1819 36),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,(R u85 Z1157 85),(R u36 Z2024 36),(R u121 Z2943 121)⟩,⟨Z521,(R Z1389 u92 92),Z2252,Z3246⟩,⟨(R u78 Z721 78),(R u79 Z1585 79),Z2411,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3914 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1016 84),(R u101 Z1891 101),(R u36 Z2655 36)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1216,(R u121 Z2093 121),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R u37 Z2281 37),Z3303⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),Z2799⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u121 Z1274 121),Z2152,(R Z3155 u117 117)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1527,(R Z2351 u14 14),Z3327⟩,⟨(R u79 Z808 79),Z1712,Z2485,Z3665⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4058,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1109 85),(R Z1983 u167 167),(R (R Z2856 u117 117) u120 120)⟩,⟨Z495,(R Z1339 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1548,(R u78 Z2373 78),Z3428⟩,⟨Z901,Z1765,Z2583,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z960 u17 17) u20 20),(R u36 Z1831 36),Z2633⟩,⟨⟨Z336,Z4122,Z336,Z336⟩,(R u85 Z1167 85),Z2052,(R u121 Z3027 121)⟩,⟨(R Z533 u15 15),Z1393,Z2259,Z3259⟩,⟨(R u79 Z756 79),(R u79 Z1589 79),(R u79 Z2415 79),Z3519⟩⟩,⟨⟨⟨Z88,Z3923,Z88,Z88⟩,(R u84 Z1025 84),(R u37 Z1906 37),(R u84 Z2682 84)⟩,⟨⟨Z406,(R (R Z4144 u56 56) u120 120),Z406,Z406⟩,(R u84 Z1225 84),(R u121 Z2106 121),Z3105⟩,⟨(R u79 Z556 79),Z1496,(R Z2299 u173 173),(R Z3312 u120 120)⟩,⟨Z777,Z1634,Z2450,Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u101 Z1941 101),Z2806⟩,⟨Z473,Z1288,(R Z2164 u122 122),Z3178⟩,⟨Z609,Z1533,Z2358,Z3385⟩,⟨(R u79 Z812 79),(R u36 Z1726 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3697⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4064,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1128,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨Z499,Z1353,Z2203,Z3211⟩,⟨(R u78 Z700 78),Z1558,Z2382,Z3449⟩,⟨(R u84 Z920 84),(R u36 Z1774 36),(R Z2591 u122 122),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z970 84),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2642⟩,⟨⟨(R Z349 u69 69),Z4126,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R (R Z2063 u100 100) u120 120),(R u121 Z3037 121)⟩,⟨Z541,(R u21 Z1458 21),Z2268,Z3263⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),Z2420,Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u84 Z1037 84) u92 92),(R u37 Z1911 37),Z2770⟩,⟨⟨(R Z429 u137 137),(R (R Z4150 u56 56) u120 120),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),Z2122,(R u57 Z3117 57)⟩,⟨Z565,Z1507,Z2329,Z3317⟩,⟨Z797,Z1648,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4047,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R (R Z2829 u53 53) u56 56)⟩,⟨(R Z480 u14 14),Z1305,(R Z2169 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z615 u92 92),Z1539,(R u78 Z2365 78),Z3415⟩,⟨(R u78 Z816 78),Z1732,Z2548,Z3742⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4071,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨(R u78 Z503 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2214,Z3231⟩,⟨(R u78 Z706 78),Z1571,Z2388,Z3488⟩,⟨(R u84 Z924 84),(R Z1791 u33 33),Z2601,Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
