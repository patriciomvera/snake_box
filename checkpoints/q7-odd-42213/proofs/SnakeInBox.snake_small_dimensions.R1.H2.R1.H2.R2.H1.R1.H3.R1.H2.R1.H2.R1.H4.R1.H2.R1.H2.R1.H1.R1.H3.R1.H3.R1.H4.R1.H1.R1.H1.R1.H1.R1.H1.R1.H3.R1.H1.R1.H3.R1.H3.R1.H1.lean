import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 155653) (lf 53330676293649) (lf 125907840344261) (lf 141304224653501)) (node (lf 110512261177481) (lf 97318121808009) (lf 14966972615) (lf 3211559)) (node (lf 10268876947) (lf 3691405331) (lf 2072801) (lf 3391869)) (node (lf 87971199107220) (lf 139101174472877) (lf 130857387704486) (lf 87971199107220))) (node (node (lf 11074084997) (lf 123708011454621) (lf 12027736546106405347334) (lf 141304359002337)) (node (lf 25840603766799) (lf 7315234829) (lf 6510223377) (lf 3424567)) (node (lf 17044108140563) (lf 99517749035156) (lf 69825498701903) (lf 1179664)) (node (lf 981886983952629915) (lf 69823216705591) (lf 68726792429645) (lf 981886983952629915))) (node (node (lf 11208302727) (lf 95119098552453) (lf 114362699792580) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 7449468967) (lf 14698602707) (lf 3293511)) (node (lf 100615582834835) (lf 4228341787) (lf 140202699612375) (lf 123155906297886)) (node (lf 52231030431771) (lf 105015911309471) (lf 893009) (lf 52231030431771))) (node (node (lf 40134926082057) (lf 10847144907794660253702) (lf 15906513101) (lf 3424537)) (node (lf 14161191059) (lf 4362477609) (lf 122060220711062) (lf 3440993)) (node (lf 7895918115861830975622) (lf 35738221912093) (lf 193520556703776) (lf 1638472)) (node (lf 35736342749213) (lf 1441187618913386528) (lf 8389615675) (lf 35736342749213)))) (node (node (node (lf 1204357) (lf 106113677910173) (lf 15369609413) (lf 1720444884832075838)) (node (lf 1155085) (lf 96768366002312) (lf 16040714383) (lf 3195179)) (node (lf 86321931657349) (lf 12550856883) (lf 2072781) (lf 3506557)) (node (lf 1269787) (lf 139100905971869) (lf 843877) (lf 1269787))) (node (node (lf 11074183301) (lf 123708011454609) (lf 127008023060679) (lf 141304291885280)) (node (lf 96217938927759) (lf 15906250925) (lf 123709085556937) (lf 3244351)) (node (lf 30238650343447) (lf 1396149973036711974) (lf 52232909938719) (lf 1245208)) (node (lf 85835946946058649289785356) (lf 96111964126363120197550110) (lf 138554371571884) (lf 85835946946058649289785356))) (node (node (lf 11208417415) (lf 125905424130181) (lf 114362699792520) (lf 3547567)) (node (lf 7674566190327676371080) (lf 16040468655) (lf 1613973) (lf 3293515)) (node (lf 118208171548823) (lf 16845873339) (lf 122609976598687) (lf 125355600674856)) (node (lf 86441664369572614550765582) (lf 140200551833775) (lf 679987) (lf 86441664369572614550765582))) (node (node (lf 110510650499207) (lf 100616656707719) (lf 1679501) (lf 3244315)) (node (lf 7748434236364146507923) (lf 106114751783057) (lf 12765696389844703002650) (lf 3539297)) (node (lf 7896026205551422750854) (lf 68723570810925) (lf 194620404039779) (lf 126458870415456)) (node (lf 35736342749201) (lf 106115557105825) (lf 16980599003) (lf 35736342749201)))) (node (node (node (lf 872488965) (lf 106113677910161) (lf 1026932878649892996) (lf 140204578824415)) (node (lf 86321394720901) (lf 1433773) (lf 5436465225) (lf 3326251)) (node (lf 10268876933) (lf 1387141674136125476) (lf 1135030266031079580) (lf 3408255)) (node (lf 10404369013426501156891) (lf 35738356244511) (lf 6912811049) (lf 10404369013426501156891))) (node (node (lf 1105927) (lf 29140078370853) (lf 118211393151111) (lf 3162371)) (node (lf 113810124955783) (lf 12684992653) (lf 1008921229322191048) (lf 3408193)) (node (lf 47832447000599) (lf 11437260579116744491030) (lf 140202833862875) (lf 105563585773596)) (node (lf 10537361557) (lf 106115691405471) (lf 8523735087) (lf 10537361557))) (node (node (lf 1122313) (lf 1026915284316102788) (lf 1794253) (lf 3457297)) (node (lf 7674638256168252833928) (lf 16040583343) (lf 1540282755446358038) (lf 3359063)) (node (lf 100615985488019) (lf 35738222026805) (lf 9371954918371161194654) (lf 105565330604086)) (node (lf 8191075032088930599054) (lf 9371810785588751483038) (lf 2056371) (lf 8191075032088930599054))) (node (node (lf 84122371432581) (lf 127005875364007) (lf 7449731143) (lf 3490077)) (node (lf 29139004465171) (lf 106114751733905) (lf 1794203) (lf 3482023)) (node (lf 1261025489527685140) (lf 106115557187741) (lf 129757741859012) (lf 2064508)) (node (lf 35736342732825) (lf 1153027620231151792) (lf 1144052860663316666) (lf 35736342732825)))) (node (node (node (lf 2483200005) (lf 106113677893785) (lf 47833655336967) (lf 1153061709118554302)) (node (lf 112711552835717) (lf 1417261) (lf 53331750395921) (lf 3506485)) (node (lf 12147990677) (lf 1387141674136010772) (lf 53332690034719) (lf 83572547584016)) (node (lf 102815008792731) (lf 69823350956087) (lf 1941613) (lf 102815008792731))) (node (node (lf 2617434119) (lf 55528894341157) (lf 1035945575462789254) (lf 3252619)) (node (lf 927837191354318991) (lf 4228259887) (lf 5839151123) (lf 3522881)) (node (lf 47832446984199) (lf 100617260679318) (lf 123710025162911) (lf 139648446742556)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 140203773255855) (lf 6936696433977169445004))) (node (node (lf 22541666164741) (lf 30239321546759) (lf 7315496973) (lf 3211543)) (node (lf 82814444134824463330082835) (lf 35737416622097) (lf 122609976631447) (lf 3359067)) (node (lf 118208171532423) (lf 68723570860085) (lf 193520556818512) (lf 1572928)) (node (lf 8191210140077751713934) (lf 1441187619047702576) (lf 137454121795762) (lf 8191210140077751713934))) (node (node (lf 110511187370117) (lf 1035927981128999046) (lf 14027448519) (lf 3277089)) (node (lf 29139004465157) (lf 3691421747) (lf 2072795) (lf 3449251)) (node (lf 88520954929301) (lf 106115557138605) (lf 129757741613220) (lf 88520954929301)) (node (lf 53330676293661) (lf 1153027620096835744) (lf 208915598884924) (lf 53330676293661))))) (node (node (node (node (lf 155655) (lf 87046201075363972919820304) (lf 15369576645) (lf 1153060609606910140)) (node (lf 110512261243017) (lf 792726454291169416) (lf 16040714439) (lf 3227943)) (node (lf 99516339626131) (lf 12282405043) (lf 1843357) (lf 3416479)) (node (lf 84122707067016) (lf 139101174472861) (lf 127008761233574) (lf 84122707067016))) (node (node (lf 13221568645) (lf 106113677861009) (lf 118211393167559) (lf 141304359002305)) (node (lf 43432789811215) (lf 11879686309) (lf 123709085573321) (lf 3506487)) (node (lf 30238247673875) (lf 846776247694688404) (lf 53332689936415) (lf 85772107743256)) (node (lf 981886983818403986) (lf 34638307647519) (lf 139104127590605) (lf 981886983818403986))) (node (node (lf 13355786375) (lf 125905692598437) (lf 936859236700815496) (lf 3416479)) (node (lf 82209907429036952849072136) (lf 7449600047) (lf 14430134419) (lf 3424585)) (node (lf 118207768879251) (lf 8254906427) (lf 122610245099679) (lf 1294366)) (node (lf 52228882882575) (lf 140200551866551) (lf 1657385143260282928) (lf 52228882882575))) (node (node (lf 79791760605864921497911300) (lf 100617059377319) (lf 1679557) (lf 3490073)) (node (lf 10403111059) (lf 4362477585) (lf 999917328870719638) (lf 3473761)) (node (lf 7896026205551489900690) (lf 68723839311917) (lf 17248821457) (lf 1753174)) (node (lf 53328528793629) (lf 106115691323553) (lf 8523833435) (lf 53328528793629)))) (node (node (node (lf 1204359) (lf 88521357598865) (lf 13758931077) (lf 1720444884831944766)) (node (lf 24740957921293) (lf 96768365985928) (lf 8781650092566125265038) (lf 3244331)) (node (lf 99516339658901) (lf 12282388627) (lf 1679517) (lf 3539325)) (node (lf 32437673631771) (lf 9298023808194401632412) (lf 6913040457) (lf 32437673631771))) (node (node (lf 13221666949) (lf 8264866511433774596240) (lf 118210990497927) (lf 141304291885248)) (node (lf 113810124972175) (lf 12684992677) (lf 114912724066449) (lf 3277119)) (node (lf 47830836387863) (lf 1396149973036711958) (lf 69825364418639) (lf 86871887822876)) (node (lf 10477894764999764770828) (lf 96114251527134608856825886) (lf 1957999) (lf 10477894764999764770828))) (node (node (lf 13355901063) (lf 125906229502117) (lf 114362699776136) (lf 3383707)) (node (lf 7674638247921714299016) (lf 12819226791) (lf 14094467220) (lf 3342667)) (node (lf 100615582834823) (lf 12819325083) (lf 140202699579551) (lf 1376296)) (node (lf 88521357615255) (lf 140200551833759) (lf 1666398938913718322) (lf 88521357615255))) (node (node (lf 92919001325703) (lf 127005875314855) (lf 15906480269) (lf 3277083)) (node (lf 1220629) (lf 106114751766697) (lf 1827035) (lf 3228003)) (node (lf 1253401) (lf 68723570810909) (lf 15504023779) (lf 1835104)) (node (lf 53328528793617) (lf 141300197728433) (lf 16980598971) (lf 53328528793617)))) (node (node (node (lf 1409359877) (lf 123705863954577) (lf 1630279) (lf 140204578824383)) (node (lf 95117487743109) (lf 1532077) (lf 6510223439) (lf 3375413)) (node (lf 12147957909) (lf 1387141674136125460) (lf 1826911) (lf 3441023)) (node (lf 10404369013426366930962) (lf 69823350956091) (lf 827465) (lf 10404369013426366930962))) (node (node (lf 1543577607) (lf 29139809902597) (lf 127008023044231) (lf 3187075)) (node (lf 113811198828687) (lf 15906349229) (lf 941365585509941392) (lf 3440961)) (node (lf 30238650327059) (lf 105015642742935) (lf 123710025195679) (lf 123155772080156)) (node (lf 10805813397) (lf 140200686117051) (lf 140203773452495) (lf 10805813397))) (node (node (lf 22541666164743) (lf 1026919682631049348) (lf 1794255) (lf 3522833)) (node (lf 1204243) (lf 16040452239) (lf 1540278906820018198) (lf 3408215)) (node (lf 118208171532435) (lf 35738222026781) (lf 9371954918371161129118) (lf 1490998)) (node (lf 8191210140627843104918) (lf 9371806279240076607646) (lf 1859795) (lf 8191210140627843104918))) (node (node (lf 92918464454789) (lf 127005338427527) (lf 5302181903) (lf 3522845)) (node (lf 15944596496389) (lf 797232803100295312) (lf 14967070875) (lf 3539313)) (node (lf 1261021641035644936) (lf 139101174472891) (lf 129757741858980) (lf 2080894)) (node (lf 53328528777241) (lf 1153027620231151776) (lf 2072701) (lf 53328528777241)))) (node (node (node (lf 4630814725) (lf 123705863938201) (lf 56630687948871) (lf 1153061709118423230)) (node (lf 918828892453732493) (lf 3288703013) (lf 6510223433) (lf 3522869)) (node (lf 12147925125) (lf 103915996995749) (lf 53332690001999) (lf 85771570872336)) (node (lf 120407194837147) (lf 35738356146207) (lf 8389501029) (lf 120407194837147))) (node (node (lf 4765048839) (lf 55528894275589) (lf 1035945575865442438) (lf 3260675)) (node (lf 927837191354310790) (lf 7449485359) (lf 1761491) (lf 3547567)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 140202833862863) (lf 100066161770526)) (node (lf 1302559) (lf 106115691307167) (lf 131407076245678) (lf 1302559))) (node (node (lf 40133852209157) (lf 56628540153895) (lf 12249124497688531337228) (lf 3277079)) (node (lf 10134659219) (lf 4362477615) (lf 122060220809414) (lf 3318163)) (node (lf 118209782210711) (lf 35738221977645) (lf 193520556818464) (lf 139650862661696)) (node (lf 1318945) (lf 1441187619047702560) (lf 2056315) (lf 1318945))) (node (node (lf 110512261111941) (lf 1035927981531652230) (lf 14966989007) (lf 3178789)) (node (lf 10182728842672787832836) (lf 3959857203) (lf 1794205) (lf 3187075)) (node (lf 88520954929289) (lf 106115557138589) (lf 1892455) (lf 88520954929289)) (node (lf 35736342700049) (lf 1613893) (lf 208915598770236) (lf 35736342700049))))) (node (node (node (node (lf 141838207991812) (lf 88521357631641) (lf 13490495621) (lf 2089087)) (node (lf 7379382255801213173892) (lf 96768366002340) (lf 13893165199) (lf 3309863)) (node (lf 10537312403) (lf 12550840499) (lf 15101173917) (lf 3441021)) (node (lf 87971199107208) (lf 103915996946589) (lf 130857387475110) (lf 87971199107208))) (node (node (lf 10000375941) (lf 123705863905425) (lf 127007486189767) (lf 141304358772929)) (node (lf 87420906365063) (lf 12685025453) (lf 114912858284177) (lf 3522871)) (node (lf 47830433718291) (lf 103366241058964) (lf 69825498701855) (lf 86871619387416)) (node (lf 1286173) (lf 69823216672815) (lf 139104127590573) (lf 1286173))) (node (node (lf 10134610055) (lf 99517145063557) (lf 936859236700815496) (lf 3449251)) (node (lf 82209907429036952849055752) (lf 11879702695) (lf 1728661) (lf 3244363)) (node (lf 87421443301511) (lf 8254873627) (lf 140202699612319) (lf 139648580960286)) (node (lf 86440483642843358226989070) (lf 140200551866527) (lf 1007699) (lf 86440483642843358226989070))) (node (node (lf 84122371432583) (lf 96218610196615) (lf 15906480325) (lf 3522841)) (node (lf 12013723795) (lf 106114751783081) (lf 6376087579) (lf 3490145)) (node (lf 7896026202252887867526) (lf 68723839311901) (lf 17248821409) (lf 139652339056726)) (node (lf 35736342749209) (lf 141300197744817) (lf 8523833403) (lf 35736342749209)))) (node (node (node (lf 9798992004) (lf 106113677910169) (lf 125907840311429) (lf 1720444884026638398)) (node (lf 42333143965709) (lf 385069) (lf 1712209) (lf 3260715)) (node (lf 10537345173) (lf 12550824083) (lf 2072733) (lf 3359103)) (node (lf 50029859676187) (lf 1564735) (lf 843849) (lf 50029859676187))) (node (node (lf 13221798021) (lf 8265006124671624773776) (lf 127007083520135) (lf 141304291655872)) (node (lf 113811198713999) (lf 11611185293) (lf 123709085556881) (lf 3309887)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 69825364418591) (lf 98966515908636)) (node (lf 10478020867438799962132) (lf 96114251522628260181950494) (lf 8523735143) (lf 10478020867438799962132))) (node (node (lf 13356032135) (lf 125906229436549) (lf 181425459019852) (lf 3178761)) (node (lf 7674638256168252850316) (lf 16040452263) (lf 1761367) (lf 3457357)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 140202699514015) (lf 1474612)) (node (lf 105014031999119) (lf 140200551768223) (lf 2056419) (lf 105014031999119))) (node (node (lf 110511187370119) (lf 127004935774343) (lf 1695823) (lf 3293467)) (node (lf 15944596496403) (lf 97318390276241) (lf 1794259) (lf 3285391)) (node (lf 10330320810210796666888) (lf 68723570745373) (lf 15436906723) (lf 1867876)) (node (lf 53330676293663) (lf 141300197728417) (lf 17114816731) (lf 53330676293663)))) (node (node (node (lf 2483101701) (lf 123708011454623) (lf 47834058006599) (lf 140203773386943)) (node (lf 95118293082253) (lf 1532079) (lf 5436448841) (lf 3391797)) (node (lf 99516339626117) (lf 1387137825643986964) (lf 53332690034775) (lf 3506559)) (node (lf 10404369013426501148690) (lf 35738356211759) (lf 827433) (lf 10404369013426501148690))) (node (node (lf 2617319431) (lf 55528894308389) (lf 963883583378350214) (lf 3195139)) (node (lf 927828394321764486) (lf 15906218125) (lf 1008921229322190992) (lf 3473729)) (node (lf 47832446984211) (lf 104465887019174) (lf 123710025162959) (lf 126454307012636)) (node (lf 12684894365) (lf 106115691372719) (lf 140203773452463) (lf 12684894365))) (node (node (lf 40133852209159) (lf 1368103) (lf 14631420108) (lf 3358995)) (node (lf 1543675923) (lf 8781505959783715618958) (lf 1540282755446259734) (lf 3424599)) (node (lf 118209782145171) (lf 68723839311931) (lf 9371954918370892693662) (lf 139650191573046)) (node (lf 8191210140627843104910) (lf 1581121) (lf 1859763) (lf 8191210140627843104910))) (node (node (lf 110510650499205) (lf 127005875298439) (lf 7449731087) (lf 3408159)) (node (lf 29139004497941) (lf 864788446912544912) (lf 1843419) (lf 3391859)) (node (lf 1261025489527685128) (lf 103916399665309) (lf 125909249589412) (lf 1261025489527685128)) (node (lf 35736342732817) (lf 9445602264933595480224) (lf 208915598884972) (lf 35736342732817)))) (node (node (node (lf 9463472261) (lf 106113677893777) (lf 47834057990151) (lf 1153061708313116862)) (node (lf 918828892453707908) (lf 3020201997) (lf 53331750363153) (lf 3359031)) (node (lf 6641530511650192507012) (lf 103366241173668) (lf 69825498701911) (lf 86871082516496)) (node (lf 102815008776339) (lf 69823350956079) (lf 8389501005) (lf 102815008776339))) (node (node (lf 9597689991) (lf 10773348923201055662084) (lf 1646665) (lf 3293443)) (node (lf 1187857) (lf 4228243495) (lf 1794259) (lf 3227973)) (node (lf 84023517546408279781031942) (lf 855784546461073558) (lf 123710025097375) (lf 105563719991326)) (node (lf 34636696870935) (lf 140200686117039) (lf 139654017433774) (lf 34636696870935))) (node (node (lf 22541666230281) (lf 56628540203047) (lf 14027432133) (lf 3375385)) (node (lf 10403094675) (lf 4362477613) (lf 122060220809366) (lf 3375457)) (node (lf 118209782145159) (lf 35738221977629) (lf 1585320401457250336) (lf 123158724870216)) (node (lf 18144022470681) (lf 11806208975238779502624) (lf 8523849851) (lf 18144022470681))) (node (node (lf 92919001391241) (lf 1384489) (lf 16040730831) (lf 3227941)) (node (lf 86321931657363) (lf 3557187603) (lf 16980336797) (lf 3219847)) (node (lf 720660063086346376) (lf 139101174472885) (lf 131407143297191) (lf 720660063086346376)) (node (lf 53328528744465) (lf 1459221259950268420) (lf 17249050875) (lf 53328528744465))))) (node (node (node (node (lf 1106053) (lf 88521357631633) (lf 125907571875973) (lf 1720444884832075870)) (node (lf 7379454313395251101828) (lf 92919873962120) (lf 16040845519) (lf 3162411)) (node (lf 12147925139) (lf 12148170899) (lf 16980385949) (lf 3473789)) (node (lf 87971199090824) (lf 139100905971885) (lf 1071983720075411622) (lf 87971199090824))) (node (node (lf 11074117765) (lf 123708011454617) (lf 113812943986823) (lf 141304224555201)) (node (lf 113809185431687) (lf 11879686285) (lf 123709085573265) (lf 3211583)) (node (lf 17044108140551) (lf 1499191) (lf 69825364451415) (lf 123155503644696)) (node (lf 33537050976269) (lf 69823216672799) (lf 130307430383788) (lf 33537050976269))) (node (node (lf 13355835527) (lf 125906229469349) (lf 110514207752328) (lf 3514795)) (node (lf 6493974569610265067656) (lf 12819243183) (lf 14161584277) (lf 3260747)) (node (lf 100615985504407) (lf 12819341499) (lf 140202699579599) (lf 109962437656616)) (node (lf 86441664369572614550798358) (lf 105015642808479) (lf 1007667) (lf 86441664369572614550798358))) (node (node (lf 92918464454791) (lf 127005338443943) (lf 1941709) (lf 3195163)) (node (lf 14161207443) (lf 97318524493969) (lf 8255135771) (lf 3514795)) (node (lf 7896026205551489900678) (lf 33538661785629) (lf 1153045214564843680) (lf 125359358771296)) (node (lf 53328528793625) (lf 141300197744801) (lf 17114833147) (lf 53328528793625)))) (node (node (node (lf 1089541) (lf 123705863954585) (lf 15369543813) (lf 141304358887647)) (node (lf 9887797121270329483268) (lf 163831125229612) (lf 53331750412361) (lf 3309867)) (node (lf 99516071190661) (lf 1482805) (lf 16980222109) (lf 3383707)) (node (lf 10404224882845128286226) (lf 35738356244535) (lf 843817) (lf 10404224882845128286226))) (node (node (lf 7231862348606289805445) (lf 1351717) (lf 127008023109831) (lf 141304157438144)) (node (lf 96217938911367) (lf 15906218149) (lf 123709085524113) (lf 3375425)) (node (lf 47830433718279) (lf 1396149973036613654) (lf 123710025195735) (lf 100066027552796)) (node (lf 10478020867438799912972) (lf 106115691405495) (lf 8523735119) (lf 10478020867438799912972))) (node (node (lf 7305658333200028598407) (lf 810742502202318980) (lf 1695949) (lf 3293453)) (node (lf 7674638256168252850312) (lf 12819226767) (lf 1540282755446358086) (lf 3359055)) (node (lf 118209782161559) (lf 1548349) (lf 9371954918371161194702) (lf 139650057355316)) (node (lf 7010483411371519295630) (lf 7084410014100092207262) (lf 2056403) (lf 7010483411371519295630))) (node (node (lf 110512261111943) (lf 100617059360903) (lf 6375989319) (lf 3391773)) (node (lf 29138736029715) (lf 106114751766673) (lf 2056411) (lf 3457393)) (node (lf 10330320810210796666888) (lf 106115557187765) (lf 1876069) (lf 1884262)) (node (lf 18143888220177) (lf 869299194305052832) (lf 17114816699) (lf 18143888220177)))) (node (node (node (lf 2483134469) (lf 88521223381137) (lf 56630687899719) (lf 1153061709118554334)) (node (lf 112710479126669) (lf 12483674284) (lf 6510223437) (lf 3424565)) (node (lf 10537312389) (lf 11363464594523139899412) (lf 69825498701915) (lf 3539327)) (node (lf 87421711769747) (lf 35738356211743) (lf 598057) (lf 87421711769747))) (node (node (lf 4764803079) (lf 29140078338053) (lf 1035941177416278150) (lf 3227907)) (node (lf 927837190414786694) (lf 1433647) (lf 6107619411) (lf 3506497)) (node (lf 47832447049751) (lf 104465887019158) (lf 140202833862871) (lf 1277980)) (node (lf 10537312397) (lf 106115691372703) (lf 131407143362735) (lf 10537312397))) (node (node (lf 13745036271621) (lf 30239724216359) (lf 1679437) (lf 3178773)) (node (lf 1812127763) (lf 1450033) (lf 12617996332616565440534) (lf 3490135)) (node (lf 100615985488007) (lf 33539064504349) (lf 1843297) (lf 123158187999296)) (node (lf 8191210140627843072142) (lf 35738356260913) (lf 1728691) (lf 8191210140627843072142))) (node (node (lf 92919001325701) (lf 1035923583082487942) (lf 100949364644900102929432590) (lf 3522847)) (node (lf 29138736029701) (lf 1466419) (lf 15101288605) (lf 3252619)) (node (lf 1261025489527668744) (lf 139100906021045) (lf 1062975421309026468) (lf 1261025489527668744)) (node (lf 53328528777233) (lf 1153027620231053472) (lf 1711436586065690684) (lf 53328528777233)))) (node (node (node (lf 10000343173) (lf 123705863938193) (lf 56630687883271) (lf 1148555359906676926)) (node (lf 1171471) (lf 7315234853) (lf 5436416017) (lf 3408183)) (node (lf 1237015) (lf 103366241173652) (lf 53332690001951) (lf 123154966773776)) (node (lf 120407194820755) (lf 69823350956063) (lf 8389500973) (lf 120407194820755))) (node (node (lf 10134560903) (lf 99517413531813) (lf 12101424440460528091144) (lf 3326211)) (node (lf 44533509398537) (lf 3154436111) (lf 1728659) (lf 3227975)) (node (lf 87421443301523) (lf 4228358203) (lf 140202833862815) (lf 117658348077086)) (node (lf 52228882915351) (lf 140200686117023) (lf 7449747505) (lf 52228882915351))) (node (node (lf 40133852274697) (lf 56628540137479) (lf 1712333) (lf 3408153)) (node (lf 12013707411) (lf 35737416572945) (lf 118211594469526) (lf 3408225)) (node (lf 6715326495144419672198) (lf 68723839311925) (lf 1585320401457250336) (lf 125357748158536)) (node (lf 18144022470673) (lf 1441187619047604256) (lf 8389615707) (lf 18144022470673))) (node (node (lf 110511187435657) (lf 92919941079177) (lf 14027448463) (lf 3309861)) (node (lf 99516071190675) (lf 3959873587) (lf 1843405) (lf 3375485)) (node (lf 720660063086346376) (lf 106115557073053) (lf 130857387704518) (lf 720660063086346376)) (node (lf 53330676293657) (lf 13758963909) (lf 139105067180221) (lf 53330676293657))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd60f0839707b5 0x133a3bbc417099d 0x1cda3bcc41b0a36 0x1df61ae877b8a1a) (w 0x1b8633086f90dc1 0xc0c19b477f8ab6 0x45412283248f03 0x1e162ee860a8f07)) (q (w 0xab40dc4787874e 0xef414b41b98556 0x171430543b38766 0x1e2e28f84d48f13) (w 0x136a3c6c37b063d 0x1c3c368478f8a8e 0x1e4e387869c8f23 0x5c419587958cba))) (q (q (w 0x14943c3479785f2 0x1e6e38187008f33 0x156c2fa879d8dbe 0xca22d0c5a10f3f) (w 0x8f414783a504ae 0x18cc31c867b0d16 0x1e8600286310c6e 0x160205bc2d3016d)) (q (w 0x16b430447a38baa 0x1e9e2e786168f4b 0x1ea626887910cb9 0x1eae30585c70655) (w 0x191432387130d46 0x1342322c6d50dae 0xbe419546d78b92 0x13723d7c1370f5b)))) (q (q (q (w 0x1c3c38647b18292 0x182c3dac6ff0f67 0x1ede2ee852d0bf2 0x46c3dcc4050995) (w 0x1ef607a83128f77 0xa5a3dfc12b0f15 0x6121ddc3b10776 0x1c0c33747c1841a)) (q (w 0x1d0c10a87588cdf 0x1c0c35847c38ed6 0x89c10687408f8b 0x1c3c36e47c7830a) (w 0x157c3e5c70d0f93 0x1a5e37c86968f9b 0x1cf23abc7c70ead 0x6143ab8227041e))) (q (q (w 0x1dcc31187588eaf 0x1e4c34947c78ee2 0x1f461e5833a8f9f 0x1b423e9c3cb066d) (w 0x9ac2c147d58f92 0x1f6637386e48faf 0x1f762af87db8d6e 0x15723efc7c50d29)) (q (w 0xd140ca47e18fb2 0x1f4c3a8419589ce 0x10a426f43458eb6 0x1d4629c84dc89cf) (w 0x133c3f1c5c50c0d 0x1f9e2f386028fcb 0x152c3f4c42b09c1 0x1fb61cc860a8fd7))))) (q (q (q (q (w 0x199a3f7c70f0d5d 0x196409d46678dfa 0x19663c986ae8277 0xa5a3f8c1130e59) (w 0x44c3a647f385d6 0x19c632386708feb 0x1b223fbc6dd0abd 0xa3c226868f0db6)) (q (w 0x1fee183831e8ff3 0x41c00647fd820e 0x11cc23a87e48fff 0x11d6215800c88e7) (w 0x1f9610683bf07ed 0x1a4614786410d21 0xcda400c10d02fd 0x152c3d848038616))) (q (q (w 0x15743e587868f63 0x1fc608687f0900b 0x201e223845d0891 0x1a52404c2a3052d) (w 0x1b9c34c480b8e06 0x203e21584de901b 0x1c321e1c3c3052d 0x1f7c1f047ef8fde)) (q (w 0x204e29c84e09023 0x6a240ac5d70671 0x205e18c86990ce2 0x159a347c68f051d) (w 0xa2a40cc20f0a7e 0x134240dc2eb047e 0x1b44386881d8f12 0xb9414446d18c96)))) (q (q (q (w 0xc140b482970092 0x61a072c81b01ca 0xf6a386c2190216 0x1a74196481b8cb2) (w 0x1a5c382464b8c96 0xc6440fc5f90d2f 0x1ffe08d87fe9043 0x8d417088110631)) (q (w 0x20962cd85fa9047 0xc4a413c5dd0bf1 0x1fc0bf48298fbe 0x20b617083e09057) (w 0x112a417c1f70ab9 0x1fc0c2483180a2 0x20d625d84dc9067 0xca241bc7b50bed))) (q (q (w 0x1c0241cc3991036 0x20ee1ed87c58f8a 0x153a41ec109030d 0x75c0e7848109e6) (w 0x21062018574907f 0x1b52421c1ed0e49 0x211638986d58df2 0x185a361c6f90d85)) (q (w 0x1be435048478bce 0x1bdc31b46a18e26 0x16a2424c0050d16 0x212e2b88575055e) (w 0x16a415482af0515 0xddc1c38296909b 0x213e2e8861e86ef 0x214632187010bf1)))))) (q (q (q (q (q (w 0x1584429c79d0bf1 0x157c3e4869c90ab 0x7b41cb851f0662 0x1f2617c83108d3b) (w 0x133a42bc3030641 0x168c2b848598a3a 0x21761cc83de90b7 0xca22d1c5a30ae5)) (q (w 0x1f2c305485f85f2 0x18fe320863e90c3 0xa5a320c30701d1 0xc8418f83c10556) (w 0x1762431c3030f02 0x1f642ac48658612 0x219e3cc85250e2a 0xa5a081c1030ff5))) (q (q (w 0xe6442f47fb8612 0x21ae3ce856090d3 0x156c436c7db07b5 0x20ee41d85f890df) (w 0xc4c438c7df07b5 0x21d624d856090e7 0x156a43bc8530ab5 0x17bc14b48798faa)) (q (w 0x21f63e285f690f7 0x17da43fc35f07c2 0x192433248818b3e 0xfdc1bf83ba8ccb) (w 0x157a441c20907f2 0x18dc00248858942 0x165c3a446378c72 0x1d260cc81d28c73)))) (q (q (q (w 0x9c4443c7fb066d 0x222e181831c9113 0x1a6a352c6490d49 0x212414746498c92) (w 0x1a2e345828e8d37 0x1132424c5c50be9 0xdbc14b46c58d8a 0xe141ba8296911b)) (q (w 0xe163e285fa86eb 0x197a377c6f10ddd 0x1d7a447c6950e06 0xc7a3a3c7470b2a) (w 0x171c3f6475f8556 0x5dc37085609123 0x22562d285729127 0x1cc244bc129065d))) (q (q (w 0x182a398c1ff03e6 0x18c400248998b8e 0x65c0e946318c66 0x226e0f9855a8c67) (w 0xfba44ec11f09a9 0x1be4330489f8422 0x5c437cc6b30cc3 0x228e07581709143)) (q (w 0x181a452c5e70c31 0x223c18a48a78b8e 0x22ae02d81769153 0x157a31cc5930c71) (w 0x1a5418945bf8b7e 0x1b742ad48ad8c86 0x22c62078574915f 0x134a459c3a70f6d))))) (q (q (q (q (w 0x1be40ba48b58b92 0x20ea45cc3e1116f 0x187a45dc5dd0732 0x3dc0bb48bd8796) (w 0x230640d885e917f 0x1adc32386e50ac1 0x1b961c683db0c8f 0x230e18985c70bf1)) (q (w 0x190e32186950e02 0xc4a34ac35f1181 0x157a380c663101a 0x1d1a406c4d50faa) (w 0xc2c2ec46398c72 0x65c0744747897e 0xf1430f48c1820a 0x231e0ff8874918b))) (q (q (w 0x230e38486991185 0x322323c64707bd 0x4dc34e48c980e2 0x113c22985108d3b) (w 0x37606e81d09197 0xc42466c39710bd 0x166c2fa487190e2 0x23463ea8558919f)) (q (w 0x2312464c0911191 0x20c0c348c58bde 0x22361bc888c91a7 0xcba3e7c7cf0625) (w 0xf8246ac3df0cb2 0x12ec26548a19142 0xd940f883e091af 0x14b41cf860a91b3)))) (q (q (q (w 0xfcc174888c91b7 0xbbc1d948dd87ee 0xc7246fc3f307f2 0xaa430185d10546) (w 0x238e05480ce91c3 0x1fe2472c5ad0c0d 0xf420c5c18b031a 0x160a0c6c2910526)) (q (w 0x1c0b048e78ad6 0x16d414b48e98012 0xb2415282f291d7 0x136a179c3f707e6) (w 0x12ec26f48ed8a6a 0xfe4151832491df 0xee429b861a8547 0xdc41bf829691e3))) (q (q (w 0xdfe29f861a86e3 0x47c09583450e79 0x1cf624185bc868b 0x612479c56b0b01) (w 0x8419048f58082 0x1e1a47bc10f030e 0xed41b848f98a5a 0xc8247dc3f707f2)) (q (w 0x144c2b348fd8226 0x24060e081ac91ff 0x20f2481c5390acd 0x2840c5483d80f2) (w 0x24162cd85f68143 0x602483c4130b0d 0x132a484c185003e 0x44c18f490b8046))))))) (q (q (q (q (q (q (w 0x243e0858324921b 0x22341dd82c507ed 0xbbc1dd491186f2 0xb52489c3f307f2) (w 0x24441dd82e90152 0x24464898379111a 0xa5a48ac2710669 0x6641a64917875e)) (q (w 0x246e1dc83349233 0x23d2478c62511e1 0xb1c40448f58092 0x247602185829013) (w 0x15d248fc1130995 0xfac47149218046 0x248e2ea831c91c7 0x247a492c5d50641))) (q (q (w 0x18fc00249278976 0x6bc045818a8c7f 0xce2045c1df035a 0x294067492984ea) (w 0xf461a383d09257 0xf0a3dbc39f0f6d 0x93419043c38792 0x1e041658338925b)) (q (w 0x1fbc306492f8606 0x1e0449783d09263 0x1d7e3af832087a3 0x5a2499c53709b9) (w 0x1ae249ac009000e 0x1c5c1ee86b98d76 0x24e61c68334926f 0x1e0249dc2c50675)))) (q (q (q (w 0x218c1e8493d8786 0xf46181831f125e 0x122a431c3b90f01 0x100c128493f8156) (w 0x250e19084cb1283 0x58e0b3800b02c5 0x59e1c08373052d 0xfda4a2c58f0edd)) (q (w 0xcea49dc3b51276 0xe141ee4947876e 0x24dc46d43dd8b36 0x19da49bc39f0bba) (w 0x20dc3c246778d76 0x25262ee8608906f 0x186a46dc5dd11b5 0x51c3e9494b871a))) (q (q (w 0xf1430d494d8606 0x5a24a7c87b052e 0x2da4a8c303060e 0x42c3c640b78912) (w 0x1e360ac87ea8217 0x23823f5c2171191 0x4c41a248c9870e 0x23861088912868b)) (q (w 0x2442239c52b08e5 0x18f400249118422 0x18d631a80048c7b 0x362002c63b0009) (w 0x1a1c14740d98caa 0x1956344828e8c77 0x1132147c68d051d 0x1b2422646878d8e))))) (q (q (q (q (w 0x1136365844c8d13 0x11da22dc6cd08b5 0x1b6427444778d9e 0x15a6375856889d3) (w 0x3622e5c6f50b95 0x1c3c23b40d98e1e 0x13a638784e888ef 0x19422e5c7030b95)) (q (w 0x1bc422d46518de2 0x198e373866288b7 0x194a339c6bb0ce5 0x1bec31d46538d76) (w 0x18d637e86348c77 0x19f232ac6fd0ca9 0x1bdc341467d8dee 0x1a3637b86bc8d07))) (q (q (w 0x15a235dc6f70d7d 0x1bb400245698dee 0xa3e376828e800b 0x193a343c6ed0d0d) (w 0x1b6c336464f8db6 0x1af636d86c08cdb 0x1a2231ec6db0c79 0x222419d46898db6)) (q (w 0x39618180e48d7f 0x1a6e17e82fb0d35 0x942360c4030895 0x1b1e190875f0042) (w 0x1b260a581410019 0x1b2e1cb81370655 0x1b3638b86a50655 0x17d217ac2c705e9)))) (q (q (q (w 0x177447c87110f36 0xe2c18f46cf8b36 0x1b662e885ef0ebe 0x1b6e12383070641) (w 0x18da373c3c3066d 0x134426a84b90832 0x1bb612283208dd7 0x1bc61af83650e59)) (q (w 0x28c0e380a10391 0x204418840a18392 0xba417789168147 0xfda37ac3f907e6) (w 0xa418e46f7876a 0x119c15785a68df7 0x1c0e2f3861a8dfb 0xba617782e9052d))) (q (q (w 0x1132387c1230c6d 0x5da396c493092e 0xc1448c488981e6 0x245e17487209227) (w 0x4f609e80050cb5 0xcaa32dc7cb0ab5 0x254e09189198602 0x1cea4aac5950ed9)) (q (w 0x1d1239dc755077e 0x1cee39d83b70772 0x1d5630184670b4d 0xcaa4abc54108a9) (w 0x109c22149598b92 0x2576211878e92b7 0x119c4afc4f908a9 0x14244af49618fce)))))) (q (q (q (q (q (w 0x259625d895d12c7 0x259e2a4854308a9 0xcb24b4c0ed0c79 0x1d4068496b84b2) (w 0x188c381496d8122 0x24ae034892a92df 0x15824b8c095018d 0x4b43874973892e)) (q (w 0x874104871c8e1f 0x25de094832a92eb 0x1eaa4bcc1590fd1 0x1ba436e86a50f66) (w 0x25ee2ee89048f57 0xeae1d5828f0d55 0x1524270497d867e 0x26062f085f892ff))) (q (q (w 0x324c1c4050895 0x32495c96d1256 0x18324b6c15302b2 0x1f9a15dc2b90576) (w 0x10a426d49858c46 0x2626181831e930f 0x20d24c5c3cb0e05 0xdf44c4498d82b6)) (q (w 0xb6016800c931f 0x26461aa839107b5 0x139a4c9c62f0c35 0x118c28849958976) (w 0x1b840ba49978996 0x24ae103892a9333 0xeb24cdc98d0e85 0x173430f43ad8d56)))) (q (q (q (w 0x41c3af8942933b 0x137a4a1c7bb060e 0xf6a4cfc42b02ba 0x5da4d0c6610d66) (w 0x24c41ef46f98df2 0x143c27e84549263 0x1ecc448832a89fb 0xefc30e450f8f26)) (q (w 0xdec08c89889123 0x261e25d89869347 0x10424d2c6a10f31 0x41c208c4cb08c6) (w 0x196c3c249a78012 0x136c025815e8cb7 0x177443b49a989ba 0x132c23184549357))) (q (q (w 0x185c2e6857e935b 0x20ee1b2883a935f 0x1a2243ec87d07b5 0x156a28bc5210a2e) (w 0x198c0b645218fb6 0xb4444647db8d46 0x844470891111ba 0x126624c856091c3)) (q (w 0x157a488c5d10641 0x26ce0bb89b18dc2 0x20ea4dac42308a9 0xcaa4dbc5dd0732) (w 0x171c4dcc6af0f26 0x26f625d87ba9377 0xd8c2cf838507c1 0x108c2a484da937f))))) (q (q (q (q (w 0x270e03484489383 0x1122287c3990a1d 0x201c25a49c580ea 0x11ec22449c78892) (w 0x143c35783de9393 0x41c26549cb8732 0x1bee37d831e939b 0x23524e7c2d10b75)) (q (w 0x13bc2f848d5872e 0x17c6261800c89df 0x27462ad87cb0c0d 0xc7a4e9c5dd0c0d) (w 0x16f24eac11906ea 0x26ec41d49d788fa 0x26ee09483970eea 0x9761ca825d0651))) (q (q (w 0x18f4387825f0659 0x332194c68f0d16 0x157a4ecc0cf003a 0x150426d45238a46) (w 0x2776241843693b7 0x2724efc1f30f3d 0x7606680cf003a 0x6024f0c111030d)) (q (w 0x6dc04e49e38202 0x33c153802508d2 0x132422140258192 0x1e40878186836f) (w 0xecc1bc82a288d3 0x175c48f42a38c4a 0x279e47b802313cb 0x1d424f4c14f0301)))) (q (q (q (w 0x10448e47518292 0x27ae3ce855c923b 0x13424f6c5c509a1 0x1c423eac55b0faa) (w 0x1e144f7c5dd10a2 0x21da4f9c36b13e3 0x188c45249f58b8a 0x27de0388186914b)) (q (w 0x27e60a7881509bd 0x10da4fdc06d0019 0x27f626f84dd0902 0x82c4ffc1450309) (w 0x16b4306406580ca 0x60401f81869403 0x28162e287d49407 0x10144a04a0790ee))) (q (q (w 0x21ae43585fa9283 0x28260f6851f0abd 0x15c2505c56b0ae5 0x105c26a4a0d8ad6) (w 0x28460248276941f 0x18fa430c8610ab5 0x1bac509c125025e 0xfc250ac6c5089a)) (q (w 0x11cc23b4a178552 0x1ecc3c885af082a 0x11de33e86c488e7 0xfba50cc4290881) (w 0x9da50dc21105d2 0x4544964a1d858a 0x145425b87d4822b 0x21d43ce85fa943f)))))))) (q (q (q (q (q (q (q (w 0x4c42694a218b3a 0x28962b585d89447 0xb2513c1f30ac1 0x28a6192831f060e) (w 0x5c2515c0f502e1 0xe643224a2d83fe 0x7ac4424a2f8a3a 0x147c0f187d49463)) (q (w 0x16cc212857e9467 0x1ec625d87b0946b 0x187251bc2e307bd 0x8340c04a398a76) (w 0x28f620184ca9477 0x16942f383810c05 0x290610e80ce947f 0x159a521c4030af1))) (q (q (w 0x120426f4a45894e 0x82c4154a4789ba 0x25de17c89769057 0x2092231c4630995) (w 0xd7c46386df0f36 0x2926217878e904b 0x1fb2525c9b907b5 0xe9c4bb47ed8bba)) (q (w 0x293625d84da92ef 0x293e26d804b09b9 0x564218c43109c1 0xe5c0f683de94a3) (w 0x5660ac84e294a7 0x5d252ac04909bd 0x273c30d4a5780be 0x14743f649cf8c2e)))) (q (q (q (w 0x296e17c831294b3 0x221252ec06b0511 0x10b42234a5f83fa 0xc1c26180e894c3) (w 0x10c2531c14301fe 0xad42d44431829a 0x299e25f8a3c94cb 0x29a623d847d0c39)) (q (w 0x2202535c2270acd 0xe64195488186c6 0x29be0988a6d85f2 0x293a538c2b30b51) (w 0x1f343064a738982 0x29d62f689968f9b 0x112253bc4030881 0x7e41ed4a79884a))) (q (q (w 0x29f623d844294f7 0x29fe0a684e100da 0x136a540c51f0ab5 0x114c2758a83886e) (w 0x1372542c4630a22 0x4440c14a878982 0x20d2545c0791513 0xd741ed4a8d829e)) (q (w 0x2a460808a66951f 0x60a549c3b90675 0x27e2011c0230056 0x154a015c0410086) (w 0xbdc189404188a2 0x285e50b87e6952b 0xd32156c2ad049d 0x91c42b4a97833a))))) (q (q (q (q (w 0x2a6e1af83da9533 0x244a54ec6d70659 0x10cc2f84913878a 0x16f22f8c4e109ba) (w 0xc1418e4a9f8592 0xb943f94aa1848e 0xe841d287f88fe7 0x24fe252893e9547)) (q (w 0x1c72552c5dd13a1 0x210a553c20103da 0x41c320484383fe 0x36c06e4641897e) (w 0xd2e1a581a281bb 0x12a625184a908a9 0x1e4c09886d70655 0x7745154aa98f22))) (q (q (w 0x1a6e34d83129557 0x742260c4c113b5 0xdac2fc434b8696 0x7ac2af49db8bba) (w 0x25ac11e4aad893a 0x1a2c31e867d0272 0xa7c2fd496b8d1e 0xb4c24485ba853f)) (q (w 0xda414f8310955f 0x21da14fc79b1016 0x26840b84ab186ca 0x2ace292855a9343) (w 0x582376c11b0dd9 0x1bb255ac26901c6 0x7841ed4ab78606 0x23ce13888f29573)))) (q (q (q (w 0x134255dc14f1329 0x1740bb47e38fc6 0xae0158184957b 0x225255fc5d70641) (w 0x12ec51e4ac18496 0x2b162cc8a0a9587 0x2b1e30f85cf09c5 0x234a564c22707ed)) (q (w 0x250a565c2270226 0xdbc5504943897e 0x16042418434959b 0x79c54047d78fae) (w 0x2b461848334959f 0x156a569c2f10511 0x7fc2ad4ad58a3a 0x169e15485a695af))) (q (q (w 0x299256cc111132d 0x188c51f4a6588d6 0x1b662f386d8947f 0x26fa41dc1f91075) (w 0x14ac23949bf85ba 0x1544229855488e7 0x155625f89a68aa3 0x1c82239c49108e5)) (q (w 0x32248c74b0102 0x25a24d3c74b00de 0x8ec18a496981e6 0x1e4c3c88a9c95b7) (w 0x126c2cd886a953b 0x2b7e098817295bb 0x13424ebc2c913ad 0x105c2694ae1824a)))))) (q (q (q (q (q (w 0x76410281a295c7 0xc0419641a383ae 0x43c4fb4301826a 0x2b96113818693ef) (w 0xa0c44682671509 0x60c10683e9126a 0xc0c03b8007030e 0x914192837b06fa)) (q (w 0x1bb42eb87bb0226 0x149428f87648ddb 0x1cfc28e87448ecb 0x16d42c2473f8eca) (w 0x14b41d3881c8e8b 0x9941414765826e 0x1bb452e800c950b 0xfa4140818694bb))) (q (q (w 0x297404185548503 0x44c14082470512 0x271e21d89c68503 0x1ac3f98a85052d) (w 0xde41b78307001a 0x1bb408983250642 0xa5c13389c694bb 0x15540a1899708a6)) (q (w 0xdf41b7800d097e 0x1c3411f82470dda 0x60c02481870446 0x1c360898a5d04fe) (w 0xc7c514892712a1 0x60c10680490e1a 0x2974089827f030e 0x280c10680e48e1b)))) (q (q (q (w 0x340358183029a 0x44c376831f060e 0x39652e870d0502 0xa0638e81f70e55) (w 0xa040f181eb0e35 0x1bb647585868503 0xf621bfc3bf06fd 0x1b6c2aa470d9372)) (q (w 0x10c27046db820e 0x149c30348eb807e 0x14b43f145e38bc6 0x14a426849b98256) (w 0x14ac3fc45298256 0x42400649c78a4e 0x1a14130410981fa 0x13ac2a94a5d8c7a))) (q (q (w 0xe7c0f6886e8aa7 0x18c43264a858a4a 0x18f433f406380c6 0x1474306464d847a) (w 0x2b9e31f844c8cff 0xa12574c45f0885 0xcda575c2890042 0x1932576c5d7029e)) (q (w 0x193618883130032 0x1c41748093018d 0x4ee31a813a95df 0x2bc628d85150d89) (w 0xcec37382630ff5 0x2bce087892c8ff7 0x26a57ac3c30c3d 0x19643ba42b5856a))))) (q (q (q (q (w 0xcaa32cc3970656 0x27923bac2f90262 0x44c501831f1452 0x1604026857e93cb) (w 0x1b1435d842095ef 0x56621981588d77 0x2be60c280db030d 0x225a57dc25b10bd)) (q (w 0x17743d2489784b6 0x167e2cf87f88f4b 0xc0c3c08a110669 0x2bf60888ae49423) (w 0x2a72565cacb01c9 0x4c426a4aff8262 0xcf4209889c9603 0xcb42e48a22913b))) (q (q (w 0x15a62b485ca8b93 0x60a2e5c13509a1 0x272a511c1430202 0x272e28e81ff0262) (w 0x5fa581c0fd0019 0x2c1e10b8b058212 0x1372584c30311f9 0xc0c19a4b0b902a)) (q (w 0x2c3e16187f8961b 0xcf2588c7df07b1 0xf7a589c38d023e 0x13452a4b1583fe) (w 0x206e40d8774809b 0x28bc36b86cd0c19 0x28be28e81310732 0xc4c19580d50c99)))) (q (q (q (w 0x241412f82f915f6 0x17741af88691102 0x1e6c38b86490d4a 0x19361cc87a50e22) (w 0xc62388c49b0fed 0x14742ac47f7845e 0x4340c048698936 0x148629083e09103)) (q (w 0x1b3237cc6f907c1 0x1fb432286cd8dae 0x17c2482c3990262 0x295610781491212) (w 0x10da58bc2350621 0x3bc1944b19808e 0x2c0628e8b008653 0x12fc18581511181))) (q (q (w 0x1a2c12c86369183 0x2c7636b83149637 0x157a58fc5dd11c9 0x7fc54d4b218e5a) (w 0xdc01a85c89537 0x19543404b238262 0xe4c3474b2584c2 0x1b5c3654b27873a)) (q (w 0x18da365c51f026e 0x195c07d4b298272 0x126c2ac40fb8c62 0x195e12a85828c63) (w 0x2cae1ad82390631 0x160a596c3b9066d 0xed414b4b2f84ea 0x2cce19b8b31875e))))))) (q (q (q (q (q (q (w 0xc6259ac3030671 0x183259bc23106b6 0x8c43d04b398b62 0x1a2a3d0c23505f2) (w 0x187a1c8c3910736 0xab259dc1d70912 0xee44b742ad804e 0x246609a891892df)) (q (w 0xa8e11382a307e5 0x4ea127c5a5049d 0x253439c413b81aa 0x1a3a397c72f0e56) (w 0xde41d94739872a 0x2cfe046845a967b 0xfe41f983af0fe5 0x59c3f986f6875f))) (q (q (w 0xa5a1d7c3af06e6 0xd2c0eb46f7879a 0x2ad21a5c1450162 0xc241a683350396) (w 0x17ea0e5c7fb052e 0x171c188434d86be 0xd441ad868e8ff7 0x1fee3fd85f8956b)) (q (w 0x2d06102820b0e35 0x2d0439582170e39 0x2d0e03e81869683 0x31a5a2c2690671) (w 0x4ac5554b478152 0x16ec22981a29693 0x19ec11e41a3955e 0x2d2e123888a8cf7)))) (q (q (q (w 0x2d361e383c1052d 0xfc417282eb0395 0x118422241cb8772 0x2d161818b44969f) (w 0x2d461ad82390621 0x47c1a2873b066d 0xaf413043458256 0x1cee180891904c3)) (q (w 0x91c56687f30515 0x2b360ab800c9233 0x94c1424b5382a2 0xf044044b5595d6) (w 0x51c10781808783 0x2d6639e858096af 0x15e45adca65005d 0x2d7e28f874296bb))) (q (q (w 0x1d0a5b0c6c91279 0x2ccc1e84b6383c6 0x752599c3030ebe 0x5140064b65955e) (w 0x12b422a4b67827e 0x21ec48944ad894e 0x4c40b84913852e 0x2dae29e845496d3)) (q (w 0x1c825b6c54508a9 0x12443b04b6f819e 0x2dce43a876096e3 0xa5a1c4c389121d) (w 0xb8c1ee490f912a 0x2a84491890e96eb 0xa1c14582c506ee 0x2a8610e83ee921f))))) (q (q (q (q (w 0x1bca5bbc4650b51 0x91c48746f38d72 0x2dde1598b76921f 0xc94182823f052d) (w 0x106c4064b79863e 0x1f525bdc51b0926 0x16742cf4b7d83ce 0x2dfe28284548b3f)) (q (w 0x147c5be44f789ee 0xb06160860896fb 0x1152304c2db07bd 0x2db25c0c5310a76) (w 0x1540b94b6d8a9a 0x2e162d585849707 0x10d2427caaf109d 0x101c2bc4b878b66))) (q (q (w 0x213c0eb4b898492 0x101c5ad8b88909f 0x174c4254b5b8492 0x2e3644781709717) (w 0x110a5c7c2c504f5 0xaf44be4b91890a 0x1dda4bec775065a 0x15823bbc49b11a2)) (q (w 0x2b42468c1fd0942 0x1d22568c7f307ca 0x18dc1c84749878a 0x17c17186f89727) (w 0x17b41bf46f983f6 0x159c22f8a6908aa 0xdfe1df853f042a 0x2b9a5cac1e502e1)))) (q (q (q (w 0x2e1220dc41f0836 0x80451b4b858826 0x189c28e876a946f 0x189e2f987590f8e) (w 0x1ce25cbc2dd07c1 0x16cc4234739871e 0x14744c587729733 0x262e28f87430a26)) (q (w 0x72e1d785e70395 0x22125cdc0810515 0x4ac5ca4b9d8402 0x1e8611987a0972b) (w 0x1c0a023c0470869 0x2e7e2f38619090e 0xba417785eb0ea9 0x7f455e43f587ea))) (q (q (w 0x7f444286e1157b 0x2e861a78318910b 0x1bd41fb837305d1 0xc5237ac3b70422) (w 0x2bc14b47a18f42 0x2e8e2758454815f 0x16d40b387e708ce 0x2e9638188a5173e)) (q (w 0x15d251fca3f0766 0x1db2127c571049e 0x9342ba4ba78b26 0x1fcc1444ba9880e) (w 0x22962da88a49757 0x22a5d6c4830885 0x23ca045c1af011a 0x2d642c1408d8592)))))) (q (q (q (q (q (w 0x2ebe212858496b3 0x22925d8cb310669 0x22960b383810766 0x216a5aac26316a9) (w 0x1e44fd485b8802 0x2ece44c831493f7 0x2e123f7c7ef1131 0xf1437b4bb584aa)) (q (w 0x2bec3508a00878b 0x2bee3488b208def 0x642590c05302e9 0xb6c55a419189ca) (w 0x2ede2da88f289cb 0xf825dcc5b31179 0x8c41884bbb8fba 0x1fbe3f78872977b))) (q (q (w 0x1ecc40588990625 0x22661ec86af0d62 0x2bca15ac46b0569 0x12dc294446b8606) (w 0x244e1ba89128a53 0x28c2579c07b16b5 0x14e452a4a318a4a 0xa8e31282a294ab)) (q (w 0xdfa1a5c00b0695 0xc9c1a2437f8c4a 0x1cee001873a868b 0x2820e5c6230395) (w 0x88c57740a183be 0xd2e229834a95df 0x2df21a2c6050689 0x18456f4b5b8256)))) (q (q (q (w 0x180c2d383f895bf 0x180e2e8833c8b4f 0x1f9a299c53316d5 0x16cc49f47e788ce) (w 0x7c40b8493f8a9a 0x192e325865c96d7 0x2eca0cdc19b03a5 0x1abc35887b31016)) (q (w 0x6de0db818696fb 0x11123f7c7ef07b5 0x2d825d9c17500a2 0x11ae181846b0ebe) (w 0x5d25b0c5b11261 0x1e443308b239646 0x2efe35786b30f26 0x2f0616e82db0d21))) (q (q (w 0x18325e1c5d5066d 0x17542d5833d071a 0x104c08f85830b0a 0x1e443d9885909a2) (w 0x25543a548598a3a 0x1ea63d48170978b 0x2c523f0c72d0fc1 0x2e3418a4b1596fa)) (q (w 0x2cda17ec2fd024a 0xe745938ab51022 0x7fc17e8b150c7a 0xbf602c80530a3a) (w 0x20465938b610d1d 0x1ea625c81250f51 0x2c9c40883511131 0x16417e82310c7a))))) (q (q (q (q (w 0x14743d482e100a6 0x8ec34d405383fe 0x2bea17ecb2b0632 0x1ecc3748b370bc6) (w 0x197c32e86651016 0x24c40bb8393073a 0xb840ff851d00a6 0x219425e845480a7)) (q (w 0xa5c21285eb06a3 0xabc42d88f30afe 0x15ac20185711082 0x28d41a882968727) (w 0x14c3b985e7176e 0x15c415783930b56 0x15ac42d84031082 0xd462cb876080a7))) (q (q (w 0x1daa029c75300a6 0x2f14029839d8a02 0x14e394874d0e96 0x19243d988a70629) (w 0x2e7a34dc6e90dba 0x1b840b847a98772 0x147c095855f1023 0x8445d083f49133)) (q (w 0x17437487210c92 0x1db411a89b30abe 0x128437a872080bb 0x2c7202ec3b700ba) (w 0x197c32e880b0f22 0x1743a1812b02e2 0x1764c5876d046a 0x111406482d30e79)))) (q (q (q (w 0x9c34d855f091a 0x93c2d5822f0042 0x1d3420183931082 0x26ca013c7730ad6) (w 0x1d0a1fac0610936 0x8bc108869b159e 0xe4c42080270b56 0x221439083f50ec2)) (q (w 0x1742b58a3f0ee6 0x262c394874b0e9a 0xe4e0f9877a80bb 0x1afa02ec72900ba) (w 0x93c2b882af11d2 0x100c420821107ce 0x1d844aa856b004e 0x1c8431184cd07ea))) (q (q (w 0x1743a58627110a 0x1ca402987590ea6 0x9e1ce87290726 0x1d3a029c5b30c3d) (w 0xe341e5875b151e 0x93e17b833c80bb 0xf7a1f3c471161d 0x2c9c1fac3db09ca)) (q (w 0x139605581d688e3 0xe3412746278a7a 0xd744378313049f 0x9ac3ac87371316) (w 0xc4c12783da8d37 0x9ac35c87590efa 0x1d0c5dc8772849f 0x156c289851d08aa))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c2fe824f0dd2 0x142427c811f0256 0x14a127c50d0e62 0x1d0c029c77300ba) (w 0x262c2fe873708aa 0x156c56785130a3a 0x198c33286b70dd2 0x1424398824f02e2)) (q (w 0xeb202ec50d09f2 0x174013424f851e 0xa3e163829680bb 0xb1e4c58ad70eb1) (w 0x1cdc289851d00a5 0x14342fe89630ab6 0x1d640ff8b950e86 0x198c3ec86b1058e))) (q (q (w 0x1dac02e86991016 0x16ac3f140538e9a 0x1b742c287910f66 0x1474406855f0826) (w 0x14e029875280bb 0x14a163c26b0fad 0x1fcc57540538a02 0x251c19a8b530612)) (q (w 0x2b4a1d6c26b076e 0x12843b087210922 0x72c3b9805d0936 0x72e135827d099a) (w 0x204033856b058d 0xfa41158bab16aa 0xe0c1c0837302ce 0x1dac13583af0396)))) (q (q (q (w 0x2dc2033c4cd075a 0x174144849b0942 0x17cc03387c715a2 0x1dac13583d504fa) (w 0xeb43a1812b03ce 0x14c3a985010ed6 0x2c4c1ed4027804e 0x1cca029c1f116d6)) (q (w 0xb74593405d8a1a 0xd7454a805280cf 0x16143d1889c80a7 0x1e24303838d0b56) (w 0x1e4428e88590b8a 0xd8434741cb8f66 0x19c1f0427d86a6 0xa3455a406787b6))) (q (q (w 0xc4a033c47100ce 0x175419a428d85f6 0x104c2d5838d0b0e 0x134426a87e30f12) (w 0x133a163c7910f66 0x18343c485ab120e 0x9e01387288707 0x2a741d6cbb50fc5)) (q (w 0x2dac02e43af9602 0xa1202ec131145a 0xf5e16b83d70fee 0xf5c238c77d07c1) (w 0x197c405876b03fe 0x9543ba86630d6e 0x17432e8793065a 0x9c17c81310a02))))) (q (q (q (q (w 0xc6414d83e080bb 0x1ecc1d7429b86b6 0xd6e28e81310f22 0x182a02ec05d0eb1) (w 0x5c21d7c6a50e2e 0x1dac09883938726 0xd6c32e43d78a02 0xf5e280876b07ae)) (q (w 0xe340b887950ee9 0x258c3b58b9f03e6 0x1dcc28687370a02 0x1741ea83d70f8e) (w 0x1d3401381310be6 0x1adc170847080bb 0x1dac0ff8a2d0cc6 0x4c43a587590a02))) (q (q (w 0x1e821ebc05d004e 0x14741d084d10972 0x96617c832d04b2 0x9643e38ba50ee5) (w 0x1e4c3c88775071a 0x17cc32f865d1016 0x1dac1c983d50262 0x174098874b0a02)) (q (w 0x1ca43a683d7004e 0x1762048454804f 0x1d2a12ccba70ec1 0x194c374439386a2) (w 0x3d43bd40c5818a 0x2c82013c74d004e 0x8c44b543d7825e 0x1b744344231846a)))) (q (q (q (w 0x8c617c8230846b 0x5d2204c38d0f5d 0x12dc26844719362 0x172a303c5270bfb) (w 0x9c39445cb8972 0x4ec25c84d08ca7 0xb845dd413b81f6 0x63417a469b8936)) (q (w 0x117423e8454831b 0x11765888b1685eb 0x296a37ac0170479 0x5c2398c171111e) (w 0x16443b047018e02 0x1e4c3c886ca8e9f 0x1c8402f87608d97 0xa4414983d280bf))) (q (q (w 0xa4414983ce87a7 0x1d6e0988730879f 0x16e62dc83bd1471 0x1dd23bec0db0239) (w 0x22a456f47958f9e 0x1914366881c8f43 0x2a02322c3a7026e 0xac400e46cd83da)) (q (w 0x1b2c36e42b1819a 0x1ebe0f98b688d97 0x112a3e7c5cb01f5 0xd0c1d447d780fe) (w 0x251a1a1ca0111ca 0x10245cf47f7828e 0x191629686448813 0xf841ed82dd0e71)))))) (q (q (q (q (q (w 0x210602c8a12903b 0x134a02cc0591111 0x2166509863f0972 0x1822437c5d30aed) (w 0x1a2440e827d072a 0x4d609a8b288c13 0x2072442c0350c6d 0x188c448488984fa)) (q (w 0x22462528a78911f 0x28aa44ec9730c11 0x1af434248a78262 0x1af620184448d0b) (w 0x2b8a029c0f500a5 0xd7455c48a992b2 0x4bc20f84d4920f 0x24c625c8ae0883f))) (q (q (w 0x7c45b589691111 0xbc444f49479646 0x25a4455863c92b3 0x25a61358b0c9157) (w 0x1dba06ac0d501f5 0x262e3b080fb8b1a 0x26c61ae81f910e1 0x28224d9c58b0ed9)) (q (w 0x1f7c58b46cb8d96 0x1f7e0fc835d07c2 0x28062f283a10c15 0xb342be84830b75) (w 0x18742e7860309c6 0x14dc41a457d8c36 0x180e08d892c8b77 0x2c6a515c36b10ed)))) (q (q (q (w 0xb843ef4a2d84ae 0x23e22c808e8fbf 0x3dc516870f0659 0x170a516c2f901de) (w 0x108c26d46f38de6 0x14d45224a3f8a6a 0x5740aa800c948b 0x5d400981709503)) (q (w 0x5d405f855e8027 0x4c4554865d0dba 0x4c4428174817f 0x1a943328953065e) (w 0x146c22684990dd2 0xb643458691017e 0xf6c1ef836306aa 0x2b9a05fc131143e))) (q (q (w 0x4c0ba8499006a 0x1f644a9832f0a36 0x1adc3c98aa90cc2 0x287c05f86af0d66) (w 0x1ce438640358262 0xb6630a85bc817f 0xd8e26584ed0a21 0xdce2f58373152d)) (q (w 0x4ea24cc3691779 0x6741c5413b8f9e 0x13b62eb84da833b 0x2a122f5c35d1509) (w 0xdc41f9461586be 0x5823e7c2210e1b 0xbe43ca416181b6 0x22164468b788f2b))))) (q (q (q (q (w 0xf624a9c01914b9 0x126c40643d986be 0x12245634a8f882e 0x10da54ac1d7090a) (w 0x14dc2b34a9788f2 0x8544814ab98c4a 0x137426d815f152e 0x1bde1d386f682bf)) (q (w 0xf82481c5351499 0x187254bc2e303f6 0x10dc0af84830772 0x26320afc6250a6e) (w 0x524409498d8a72 0xbe41af8a4a9027 0x18e0928062958f 0xd2e29e820f0695))) (q (q (w 0xe2a29ec5c509a5 0x2b461a38291077a 0x2b4e5938b390d1d 0x246a56bc1110995) (w 0x2b7e18188630092 0x18d2570c14b1689 0x1f144164ae381de 0x2b9e1b281f10bf6)) (q (w 0x1fee405879b0ff5 0x11c2444c8ab1111 0xbe43d048ab80c2 0x34423f80c68f43) (w 0x1b7a57dc21d15d7 0x2c3643a8b018ff6 0x21c2587c543150d 0x147c547487186be)))) (q (q (q (w 0x1c2c29e85f49623 0x2c4e34986490f22 0x123e28d848f1019 0xd32325c64b02e9) (w 0x138258ac59b0e16 0xe40ba4a7d94fa 0x10bc4764b1780aa 0x3d41b5831891db)) (q (w 0x273625f89cc9637 0x2c761b281f507c1 0x2b5a2a1c54300b9 0xdf45384ad7880a) (w 0xa406f800c94e3 0x37e0a184de8053 0x27424d5c51d1355 0x27bc3f64a05940a))) (q (q (w 0x1ed446746f18de2 0x18624f7c5dd0f0e 0x2e443f542f385e6 0x2ba23f5c079094a) (w 0x1b74567443b8876 0x214c2ac4ae99552 0x26ae1a789aa90a7 0x1582590c1a50fe1)) (q (w 0x29cc21b48119022 0x15431b4a738982 0x1a041304b2380b6 0x2012340c32d0656) (w 0x1e9c3c748058a4a 0x2c9e23e84790f1f 0x2e2a01ac1ff0069 0x20ba594ca3d0806))))))) (q (q (q (q (q (q (w 0x79c2af482f8942 0x26d42704b2b8a4a 0x1062278040966f 0x137a59cc3a70f99) (w 0x55419c4b458866 0x12ec4074b558616 0x242e088890a901f 0x5da2f0c5e10ff1)) (q (w 0x7f452b4b618cc6 0x2da62f689ce94af 0x16f2515c5dd1455 0x2a044ca45bd85a2) (w 0x3dc5714b71880a 0xd1c152828e95c7 0xa960fc8ab0851f 0xd1e09081271725))) (q (q (w 0x9c447982d10679 0xd24083898891e7 0xc0c2b584bf0bb2 0x262608383228693) (w 0xa5c12585730566 0xd24181856b04e2 0x176430985bc84e3 0xc0c06d80e1067a)) (q (w 0x9c42c085830906 0xacc19140e18ad6 0x1152159c24b0ae6 0x1764277885b0bd2) (w 0x23cc0aa80e7086a 0x3841598297176e 0x9c42c185810906 0xc0c2b5800b0692)))) (q (q (q (w 0x934458800c8017 0x160413a80e1801a 0x15d2138c00b0ad6 0x176412582b3098e) (w 0xcf439e86130786 0x9d42c1804b11e6 0x2c181856b01c2 0x10cc597400b84e2)) (q (w 0x934206857684e3 0xace45b882c84eb 0xcf616d82dd049d 0x24a21a4c1e50e55) (w 0x1b9c1e8440d8296 0x1d021e8c3030ebe 0x15c2263c71f03d2 0x44400644ef80ba))) (q (q (w 0x20222dec1010aef 0x40400645e98612 0x212a309c1811212 0x1a14130473d88ce) (w 0x8a452244218842 0x113c228854e8d0b 0x1641eb863688a3 0xc7c183800c8a9f)) (q (w 0xcb242dc325049a 0x137a130c32b04c2 0xb0c4e94437886e 0x13fc22a42c38f0a) (w 0x6640ea48b789ea 0x1ea631187a883ab 0x23a2dcc6250b71 0xb4416c408f8542))))) (q (q (q (q (w 0xb461498aee8543 0x2ae216cc2130c4d 0xec41b94627844e 0x37e26180de86e7) (w 0x2a521d8c547164d 0x52c01548f38a9a 0x1e3e2a3878e8057 0x123a210c03b0841)) (q (w 0x79c44c448f882a 0x24a628f8ae89133 0x10e2045c1df0115 0x7e444e415f82be) (w 0x10e62928b3883bf 0x1ef244ec5dd119d 0x53400647bd86d6 0x1cf254ac143148b))) (q (q (w 0x14dc5274ab18ad6 0x2ae6591868a949f 0x2ba603f8113030d 0xba577c2f11735) (w 0xec42b34b278816 0xf3e1e7838a965f 0x2d0a59cc45f0acd 0xb8c42e4b43844a)) (q (w 0x2d3c2b8485d83f6 0x2bc42ad44018802 0x8455f4b4f8c6e 0x24ca089c1131216) (w 0x285a499c1430986 0x21040bb43818702 0x1cb42b0484182e2 0x61a50bc55b0a2a)))) (q (q (q (w 0xb8c58e4b79821a 0x20ce1118832963b 0x270a159c12b0565 0x147448249c3885a) (w 0xd5417f8a4a920b 0xd560988bbe85ff 0x1e4c3c888b50655 0x10ac03f8b06916b)) (q (w 0x153e2a78af080ff 0x2c1e0fc836515b9 0x2df636f85c510a1 0x21925c6c39914f5) (w 0x18ba432c29710f6 0x4c20d4b918bce 0x79c3df812b1262 0xe5431d40138a3e))) (q (q (w 0x18ee0968b828837 0x2c623dfc45316d1 0x238c4464b19890a 0x2236446874c91c7) (w 0x186a5b4c37d0e99 0x147c45545ed8bda 0x21b44634b8383ce 0xeec0ea486d83fe)) (q (w 0x255a5c9c2e905de 0x2dc422349578a8e 0x5345a24b718852 0x1b6636c874c972b) (w 0x27fa4f3c17b13cd 0x4fc00649ff80da 0x1efa5d0c9ff1737 0x45c3dc4ba58a82)))))) (q (q (q (q (q (w 0x20de2ee88368f73 0x25da13dc2cb04f5 0x171443042cb934a 0x20d23eac51d0faa) (w 0x1ee400649a582a6 0x269625d8979134a 0x28f209dc0190275 0x15045434bab9716)) (q (w 0x2ed651488d6950f 0xdf44c286fd0649 0x1bf6543899686fb 0x240a55bcab70e99) (w 0x57c26d49038846 0x2ede0a089e282bf 0x27d24d1c9a30e99 0xea24faca3303c6))) (q (q (w 0x283232ac6550d4e 0x1bcc1f04a0d9562 0x28ce580855a8de7 0x22b20cdc5450335) (w 0x22b643f86b10b8e 0x1352298c5310bd9 0x145c033487990f2 0x16cc217878e8a2f)) (q (w 0x177c28a879e8f1f 0xace0f282b29563 0x2452580c3c91229 0x18fc50b43b5876a) (w 0x210450b491587ae 0x2ee62a484e2942f 0x2e0a1c0c3b90701 0x7dc5154b838256)))) (q (q (q (w 0x262618389889457 0x17f23efc2f90fbd 0x23b44d645fd8a2a 0x2eee1af8a5a935b) (w 0x60217fc38f05fd 0x106426a4b9b9736 0x177c4294bbd8272 0x161417a844890a7)) (q (w 0xb5c2e142f5888e 0xc4c09c813a977f 0x192436a8a6d0622 0x27cc38b87130d4a) (w 0x115209dca59150a 0x6431e46d58a16 0x2d4439c81390e27 0xcb418083110626))) (q (q (w 0xbe4352864910be 0xc062d98a388273 0x209a4f9ca450be1 0x2ed43a64a3986be) (w 0x27cc0a185f0948b 0x25fe0a4897e8be3 0x14941d381e310c1 0x237c59e88dc90c3)) (q (w 0x24fe212893e91bf 0x2e6a320c6410e99 0x27ce105806513ee 0xf84358879b0699) (w 0x126c3654a5985c6 0x4045ca800c8d97 0x18f45008ad294db 0x3c435780390f66))))) (q (q (q (q (w 0x20e4525823b0472 0xd744d887ef07b6 0x1eac2df40f183f2 0x16fe1cc87d48473) (w 0xbd601f804905e9 0x33c06482a70139 0x16cc2a38846813b 0x46608c874c854f)) (q (w 0x17ea3eac7ab1655 0x28623f7c7bd0d2e 0x234241cc3ff08be 0x2b1a423cabd0dc2) (w 0x1a5c52d49b1872e 0xaf459245f78bee 0x5c432e8793065a 0xbe400180ef0f2e))) (q (q (w 0x3640e081908007 0x8cc11886eb0972 0x1a3c516866d0f42 0x95c3ba87910d16) (w 0xbe40988793065a 0x64627d86d481b3 0x70607a836b0bed 0xbe43de849901b1)) (q (w 0x8c61c6879481b3 0x95e17c839910e5 0x1d3220dc38f0835 0x7cc502437b86f6) (w 0x20ba24cc51d0262 0x1e861d385f78f56 0x28ea3d5c5cf14e9 0x54c3194a018292)))) (q (q (q (w 0x54e10483bf0a96 0x2cea319c6fb0e99 0x153427246fb8a9a 0x28662e784ca940b) (w 0x5ce02d80f702e5 0x29fa4bfc42312fd 0x121c1504a2d8846 0x2bc400886368543)) (q (w 0x226c0d7812f024a 0x1b7c338817102ee 0x3d432188c30cbe 0x28ee32186b09137) (w 0x29d624b859d10d5 0x29ce229854114e5 0x21da183c3070e99 0x3d414d4a7f8bbe))) (q (q (w 0x27943a64a8583e2 0x189c31283b093cb 0x48c008863c8763 0x5c40bb81af025a) (w 0x1ae43328673103a 0x6f41274abd83e2 0xf6c5b582db0682 0x1ae44df8abd11b2)) (q (w 0x7c433981ad0cca 0x8fc3a6424f86ca 0xc7618e874c847f 0x1d32190c3210e99) (w 0xc7c3a647818f02 0xdbe1b7874c863f 0x1d321bcc3790e99 0xc943a643238646)))))))) (q (q (q (q (q (q (q (w 0x1e0e3c1874c864b 0x1d3208ec30f0239 0x41c3a640ff81fe 0x43e087874c820f) (w 0x1d3208dc11b0e99 0xc0c3a64245848a 0xc6e18d874c8607 0x1d32182c3050e99)) (q (w 0x92c3a64247848e 0x936126874c8497 0x1d32129c30f04a5 0x222c3a64387870e) (w 0xdd61ba874c9117 0x1d32431c8630e99 0x247c3a6494d929a 0x249e493874c923f))) (q (q (w 0x1d32464c8c90e99 0xddc3a6475f8ebe 0x24f649e874c86ef 0x1d3247bc8f70e99) (w 0x23743a6492d925a 0x248e491874c91bb 0x1d32492c9250e99 0x1b1c3a6495192a2)) (q (w 0x263e4c7874c8d8f 0x1d322aac5550e99 0x1eec3a649439286 0x27564ea874c8f77) (w 0x1d32470c8e10e99 0x28a43a6446988d2 0x298e531874c9453 0x1d3208ac1150e99)))) (q (q (q (w 0x26f43a648fd91fa 0x2a6654c874c937b 0x1d3242bc8570e99 0x27dc3a640e581ca) (w 0x1b6e36d874c93ef 0x1d323ffc7ff0e99 0x28443a64abd9596 0x24be497874c9423)) (q (w 0x1d32151c2a30e99 0x2ccc3a64acb966a 0x42e085874c95a7 0x1d3248cc9190e99) (w 0x40c3a649139226 0x2cce5a5874c8207 0x1d32397c72f0e99 0x2b043a643898712))) (q (q (w 0x11ae235874c9583 0x9a59acba90e99 0x25a43a64027861e 0x243e487874c92d3) (w 0x194a442c8850e99 0xc3c3be4653861e 0x2436486874c8efb 0x1d32378c30f0de1)) (q (w 0x2b843a64a7194e2 0x27364e6874c95c3 0xab23fec7fd0e99 0x2b7c3a642ad861e) (w 0x2e005874c861f 0x1d321e8c3d10e99 0x3843a6427584ea 0x216e42d874c81c3))))) (q (q (q (q (w 0x1d32301c6030e99 0x24443a64adf95d2 0x2afe55f874c9223 0x1d32089c1130e99) (w 0x238c3a64ae99612 0x26264c4874c91c7 0x1d324f3c9e70e99 0x237c3a6437d86fa)) (q (w 0x1d364f9874c91bf 0x1c324d8c1371361 0x2e4430e470d9276 0x14043b8493b8c3e) (w 0x1a44e2800c93e7 0x2cee07a87949613 0x13fc4f985f31651 0x2cf62c4876e9653))) (q (q (w 0x10945a5c4f508a9 0x13fc2c484490ede 0x12425c8cb290eda 0x2c725cdc0bd12aa) (w 0x166c5cd8721070a 0x1d6439b83650eda 0x2e6e25188b6870b 0x27cc59483851722)) (q (w 0x19c404543858a06 0x1e5452d83a30d32 0x2f12045c36b01ea 0x16e4236808b110a) (w 0x2cf2045c2290e42 0x22c3a983b90602 0x1d8c25185670e6e 0x140c3b688b71206)))) (q (q (q (w 0x1d0c31284ff1702 0x27cc394838506fe 0xc142ec408b9652 0x28ec416437f8bde) (w 0xb8c4568a96870b 0x682251c35f03f6 0x174c51e44f189e2 0x112c02187ff01c2)) (q (w 0x21ba070c9cd0882 0x46c5ae45b994ca 0x17be4e6800d049a 0xb523cac9250ae9) (w 0xa541c58ad107d2 0x12342508b6e852b 0x136c2e98a348717 0x17dc24844db8852))) (q (q (w 0xe9c3b089550892 0x154c4da847b0252 0x13ac28987430082 0x2b0c39b85570c0a) (w 0x259a020c7630ec2 0x1d8c25d804108c6 0x4a4418816c8083 0x276c3b9854b0e86)) (q (w 0x1a6432486630e16 0x1d8c3b082f90f7a 0x10ac22045f783e6 0x17dc08389bd001a) (w 0x1d84284845f0ee2 0x110626480eb0ec6 0x1dbc32e8793112d 0x269c01f899502da)))))) (q (q (q (q (q (w 0x17de0288129001a 0x17dc08387db12ed 0xe9c0948051003e 0x1dcc3a1847b0886) (w 0x255c4b38455136a 0x1d8407584c90882 0x11060f984eb0ec6 0x1043b9846312ad)) (q (w 0x1cdc3b184bb0882 0x13ac22f84548083 0x1f6e4f589da8bef 0x20c622384230bed) (w 0x2572437c22708d1 0xb8459248858976 0xd4c1b0841905b6 0xcbc45a83df1152))) (q (q (w 0xd4e3c881f914f6 0xe3407d85b31275 0x15343b583d506a6 0x1a9435c86dd12c6) (w 0x1dcc24d85610dd2 0xd4e3b581f90b7e 0xd862c7800b0edd 0xf7e1ae85c70fdd)) (q (w 0x11522dfc5890ed9 0x13fc27a84bb147e 0x2a741d684d48fdf 0x6021d6c7b30f22) (w 0x8342348ba10fea 0xad413a809a912f 0x249410c822306f2 0x1e42038325005e)))) (q (q (q (w 0x27da04dc24d08d2 0x14dc5974275844a 0x101e0f18ab2856b 0xa4c390891712e1) (w 0xe06311838088d3 0x292a454c45f0c4d 0x29da456c2f906ba 0x91c2bc4903884e)) (q (w 0x106e20d867a8af3 0x242233dc1e30fb5 0x12c2234917926a 0x25760868a3c926b) (w 0x1b0654889fb0d81 0x190a288c45f0a21 0x11e422a497186d6 0x100c2b8844708c2))) (q (q (w 0x2a444fd84bd0ba6 0x256c22a44618d82 0x100c27a84ff0952 0x2b5c548800d00da) (w 0x12944ad44bd88c2 0x258c27585108d83 0x10ac51684e10886 0x19ea4adc06d029a)) (q (w 0x1dc43a187730e7e 0x18bc3df876b0e6e 0x1154275883300ca 0x11e40258963096a) (w 0x256c0368a61123e 0x2b5c548800d097a 0x117c246840312ba 0x34036844708c2))))) (q (q (q (q (w 0x100c2308ad71522 0x12840fb856080cb 0x1b4032844a88f3 0x2b5c2018a91001a) (w 0x6f40b6406588c2 0x158437087ae80db 0x23ac223416d83e6 0x15344ce44618856)) (q (w 0x19ee037891889d7 0x2adc370c1070019 0x9bc5d8473f9532 0x2eca137c3031422) (w 0x21e437484130cca 0x1d0a48fc12b0ab6 0x1cda322c7730c8a 0x7c43b5895b8a06))) (q (q (w 0x194394875903fe 0x25de281876a92bb 0x1dbc4dac58f0e95 0x28f415685b89423) (w 0x17bc01280c905e2 0x100c003807513b2 0x12a44ae839d03b6 0x1dac45b80ab09ea)) (q (w 0x7743a181ef0e42 0x19439489770e6e 0x3406e8a66804b 0x2ac012809d00d2) (w 0x1c8427f88b70a66 0x1cdc0ee81ef0e86 0x1dac27a84a912ee 0x960ed80650e52)))) (q (q (q (w 0x1b0204ec10514cd 0x2c2422140dd80d2 0x2ac4958b930902 0x100c04e8191094a) (w 0x7f4390895d03b6 0x7cc39b81e70e86 0x960328729004a 0xab63c887b30fc5)) (q (w 0x25122dcc51f123d 0x142c286884b0ad6 0x2f620180bd0922 0x41456185b90ec5) (w 0x9403287290806 0x2b3a2dcc5030ed6 0x2b0c3b1812b1332 0x1dac01280650e52))) (q (q (w 0x211c4d345ef8a06 0x16e42f780eb022e 0x19439485030ed6 0x22622dcc72100a2) (w 0x2f42dc491f8942 0x247c3b145b98e86 0x3ac08b800d08c2 0x11ec3b5809d0bde)) (q (w 0x100c3a185b90952 0x1c8402880650e52 0x74205ec453017a 0x320d8c47b0362) (w 0x6c408281171206 0x45c00680b1007e 0x2e2a05ec0bd020a 0x2f451e81058a1a))))))) (q (q (q (q (q (q (w 0x2f60c88403089e 0x14343b8835f0709 0x28f43dc80eb134e 0x1d6401285d3013a) (w 0x142c286884a813b 0x41204ec403013a 0x27408c8a3d0a16 0x147c238409d8806)) (q (w 0x1ca456187630256 0x1d0c028802500ca 0x1dac10e87210942 0x27405e82090442) (w 0x124204ec0bd0366 0x163c032872911a2 0x9c3b786650dd2 0x5dc32f89710ee2))) (q (q (w 0x1cdc07a8051004a 0x2f60328729013a 0x1d4c1a781311171 0x1cfc17189a71312) (w 0x1244037807b048e 0x9403287290e96 0x1f64468410580a2 0x23420d8c6b7022f)) (q (w 0x211c25081a7018a 0x31617081b1152e 0x19843ec80591229 0xd3c41686b30d6e) (w 0x1a400680d30ffa 0x414062872100ea 0x1cdc02880250eb2 0x2f40328729013a)))) (q (q (q (w 0x24744e6800c80d3 0x163c3b7856b166a 0x1e52062c0bd0806 0x1ec123800d020e) (w 0x1a4062874b0cf6 0x2e8a034c403017a 0x290c2338835148e 0x110426e40bd8976)) (q (w 0x3163b184bb087a 0x9fc0628b550ea5 0x1d2c4d380db017a 0x27439b80650e52) (w 0x1a43b18ac3003e 0x36c2738944817b 0x1a43b18ac30976 0x1043a940bd817a))) (q (q (w 0x2f4006899f11d6 0x1d8c56184bb003e 0x194394843d00d2 0xf2c3a14069813a) (w 0x7c08e80e0817b 0x12a404e80650806 0x7e034876b09ea 0x7c27f85011755)) (q (w 0x7e034876b0806 0x3165c086250acd 0x1440128b611185 0xdac032872901ea) (w 0x27439b85010ee2 0x1dac201801f139a 0xd843a5401f80d2 0x2d3a034c01f1232))))) (q (q (q (q (w 0x1ebc02c897301da 0x24d202cc65d0dba 0x1b8204ec01f0806 0x1dba069cac3137a) (w 0x2da42c780db941a 0x27406981650ffa 0x1d2c03280690806 0x29c204ec01f1232)) (q (w 0x258a076c7fd08ce 0xd6c02c4105946a 0x41428687730e6e 0xc421684011096) (w 0x2cd42b880ed001a 0x9439484030ad6 0x1d2c03280690ea6 0x1d2c4a2801f1232))) (q (q (w 0x1fa202cc01f1232 0x2b0c06981190082 0x10f404e80590ec6 0x1a43a980650e52) (w 0x13d425480e08083 0x100c020876b00b3 0x16620180588083 0x1a635b86e903bd)) (q (w 0x341238a611421 0x12fc2628abf0c06 0x27600f84030bae 0x1d0c3b98b530fa5) (w 0xd3c290851f0a3a 0x3861818603063e 0x28d42b889630e79 0x272c3b787730ad6)))) (q (q (q (w 0x100c07087530b1e 0x1043ac82e1004a 0x19439480590ed6 0x494330854e81c3) (w 0x148445086b30b3a 0x1dc41b288d915ce 0x3439086c112c6 0x46c08388470e6e)) (q (w 0x100c07080eb0232 0x1643b5801f004a 0x1d6417080650e52 0x23543a140e18082) (w 0x96c2708979023e 0x1cdc3b787530882 0x4642158a61133e 0x3843b18ac301a6))) (q (q (w 0x1ca4201843d05c2 0x1dac00f802500ca 0x274020875900b2 0x243c233884c8083) (w 0x100c020874b0af2 0x16b45524041803e 0x12a422540598a3a 0x7c201876b09ea)) (q (w 0x110c2608510813b 0x3842148a1081c3 0x155c3a58a170ec6 0x25c436f865f034a) (w 0x2bba076c77101ea 0x1efc3be862f0492 0x117c2888835096a 0x2b0c214844b1062)))))) (q (q (q (q (q (w 0x10400f80650806 0x41604e85571196 0x38208eca751135 0x3b408e8763020a) (w 0x9403287290806 0x2742ab8041003e 0x2d7a070c1a50ee2 0xd145c48a0716a6)) (q (w 0x1dc41dc8bc3109a 0x2d92076c3d50baa 0xefc006899d032e 0x18dc3a180310412) (w 0x1b14289851f15e6 0x281c07580f701de 0x1d4c098875b143e 0x15ac3b88a7501da))) (q (q (w 0xe5450f87f881db 0x41640d813105fe 0x144c28f80bd0c35 0x29fc16d85e0817b) (w 0x1d4c05e852110ee 0x1d6431789bf020a 0x100c42585cd01da 0x1ca453a8557003e)) (q (w 0x2743b8804100ca 0x17042b040bd804a 0x19943cd86e90bf6 0x3bc31b83d70cbe) (w 0x198c42040ed81ee 0x2bc422680ed1186 0x3b653a846d0a2a 0x8cc2268a13140d)))) (q (q (q (w 0x1d2c0768a3314fe 0x22143b18a75017a 0x1cdc0c8850b08da 0x94032872901c2) (w 0x2f60208771013a 0x25d40558b930715 0x15843a185130e42 0x386567855b11a2)) (q (w 0x1af2009c5290025 0x2674076c48308fa 0x1d0c1df8b6d020b 0x212c2b5876f0026) (w 0x1e4437486650806 0x22143b180e10dba 0x1ca4012801f013a 0x414425401380ca))) (q (q (w 0x1d0c1df8b6d0806 0x16742fa85c516b6 0x38436f879b0026 0x64428588850ec6) (w 0xd7c1b587590e6e 0x940328729017a 0x1043b8809d003e 0x2f621184468027)) (q (w 0x15ac3b780590ec6 0x7c01284031096 0x4c3b98771013a 0x2692070c50b0322) (w 0x14944cd410592ce 0x16458f87630a26 0x1ecc52d875301b6 0x276c38586ff0c92))))) (q (q (q (q (w 0x38439b80f506d6 0x1ca420180130ee6 0x274020802500ca 0x21245ad40138ee2) (w 0x147c2ad879d0b3a 0x36e286801280b3 0x38604e80250efd 0x1d6417883b7113d)) (q (w 0x6ba08ec34f06ba 0x47418c86990ce2 0x5400880570e42 0x229c0bb87430ea6) (w 0x26d407b80e11692 0x9c3b780db0e6e 0x9402087290026 0xefc30d405780ca))) (q (q (w 0x1dcc2f387430c46 0x198c332806881c3 0x5c18c40698f5e 0x5e337880b0352) (w 0x5dc00a8011102d 0x7640c480170cbe 0x2d4c45e83cb155e 0x1d641ae80690ea6)) (q (w 0x9407080f7001e 0x1943948041004e 0x1d0c28a851b0a26 0x14743b985e70a3e) (w 0x1dec009809d00ae 0x1df453e40158026 0x2b0c4b1850d0846 0x100c00780150ec6)))) (q (q (q (w 0x4c020801f00ca 0x100c05e8962802b 0x1d4a00bc013003e 0x223c45e875900d2) (w 0x14743a187730bce 0x104c24188790a3e 0x1cdc50f8a7701ea 0x1dbc5bd89630a1a)) (q (w 0x4c00b8763004e 0x1ca40128041013a 0x1234408405780ca 0x143439b80f500ae) (w 0x4c020809d004a 0x1f8a02bc0650e52 0x1a63d987910a3a 0x18a05ec4a508a9))) (q (q (w 0x5dc4168a97025e 0x1cdc07a835d02e2 0x9421e875901b6 0x19439480150082) (w 0x197435780170ec6 0x25bc56a877280c7 0x10401288a70ea6 0x1d8c03287290026)) (q (w 0x1b7432e809d002e 0x18e009877b00c6 0x1b142e184590355 0xaec3bc86730dde) (w 0x17140ca86e90dc6 0x23942ad83430e5a 0x1dcc28e85ad0bc6 0x1d4c356866b12de)))))))))) (q (q (q (q (q (q (w 0x284c31e80050c6e 0x4bc09281310256 0x1cdc07a805707aa 0x27400a80250a1a) (w 0x4c02080270ede 0x5c3b180650e52 0x1603187b30f22 0xc644b984770479)) (q (w 0xb8416e880b0dd2 0x2dac450865f0cca 0x258a06dc0f506ba 0x7c2f388bd01da) (w 0x1d0c09887530026 0x5c3b180570256 0x1ada070c0650e52 0x16b403385e30fc2))) (q (q (w 0x3843b9851d01db 0x4bc0928a130c7a 0x1ecc002875900ae 0x27400a802500c6) (w 0x5c3b180270ede 0x19439480130082 0x1d0c2848b6c800b 0x1ca4009812b00af)) (q (w 0x1400b876300ca 0x2dec06d877a80c7 0x54012856f00c6 0x1d8c00980270ede) (w 0x1043ac809d002e 0x15a031c0650e52 0x3b43b980630a52 0x18fc3d980250eb2)))) (q (q (q (w 0x107c00a89310c7a 0x104013876f0f22 0x1d8c00285130026 0x194394809d002e) (w 0x18e3d4896280af 0x1d2c23d89590969 0xadc0b3858f088a 0x4c426783a90826)) (q (w 0xab42e285e5071a 0x16b44dc88e50cfe 0x155c3b984510aa2 0x1ecc3c885130ec6) (w 0x18c3a940db87aa 0x156c3748665114e 0x15c06d850d0e6e 0x107c49886370d52))) (q (q (w 0x7c01284030f22 0x9c3b7809d002a 0x19439480130082 0x1428980170ec6) (w 0x2740028513115e 0x27044af4005804a 0x22b200ac4bb0a12 0x13a00bc397026e)) (q (w 0x283c3b1401f8162 0x14bc22a40258ec2 0x740568296804f 0x2d0c390401d889e) (w 0x15e17082e30e96 0xd4a00bc1e1002d 0x14040a38753023e 0x1e5a031c50d0e6e))))) (q (q (q (q (w 0x2760f38129074e 0x1e4c3d982c110bd 0x18c3b140ad874a 0x1ed446d40638292) (w 0x2ccc3a540b192f6 0x16045c3858281b7 0x2ce059848a81c3 0x203a076c20b09c9)) (q (w 0x250c3dd800d152a 0x1daa08ec4bb157a 0x1fd4208890b15ca 0x4763b1811d0976) (w 0xdec1b784f114c5 0x28044938a29001a 0x10c47741258fea 0x5963fa814d0306))) (q (q (w 0x594092840f0239 0x1d2a08ec763124e 0xdec19241718516 0x69e5b4831e8313) (w 0x6a65b484671309 0x1d2a0d5c5d5063d 0x44c09241b1848e 0x74659081888367)) (q (w 0x76607f83070641 0x29120efc14f10c5 0x2da410ec7f502ca 0x1ac00642338ee2) (w 0xfcc1828808847b 0x8640e8810b07f2 0x4960b281248217 0x1e643a9814f125d)))) (q (q (q (w 0x1bfc3d98a010e86 0x43c1a7888d0bf2 0x4743b1821d0bba 0x1dcc09287630466) (w 0x277430f41658ec6 0x26c49685d109da 0xecc2df810f000e 0x61204dc3790ede)) (q (w 0x3430d88eb07da 0x2a5426e85cf0986 0x26e1bc83b30136 0x61447a803d05a9) (w 0x7461f583ed0c1e 0x8403c8abf086d 0x8ce08780070306 0xbcc1f5860f05a9))) (q (q (w 0x5ec13c8911016a 0x223403b802100e2 0x43c00383790766 0xb3414189b48043) (w 0xa520bdc9110c32 0x9e42b685d90c22 0x5ec122824d0636 0x88c1f683e9016a)) (q (w 0x8cc26c8021030e 0x151c0928007021e 0x77c3b7809b0a96 0xecc1bd8b69111a) (w 0x1eac30c402186f2 0xecc2ab818707da 0x16d45b4837b06f2 0x6cc087888d0042)))))) (q (q (q (q (w 0x173c30c409b800e 0x2a540068b4503a2 0x15040d08a630136 0xecc1b7837b0a96) (w 0x223401085b506f2 0x17441f688f68137 0x26c2f8861f0c3a 0xecc44680210b6a)) (q (w 0x1d8c0b2811d06f2 0x161a010c763043a 0x18a446e409b84e6 0x26aa05acb69041a) (w 0xdec010873703ee 0x4763b98b690ee2 0xeec08e80b50e41 0x279205ac55706f2))) (q (q (w 0x3945e2411d841a 0x4940028350824b 0x59615180e50e96 0x16ac209809b052d) (w 0x10e4406824b10b6 0x163424d86390ede 0x4dc28e81ab087a 0x1d8403289548137)) (q (w 0x1cdc3a981e30136 0x3943a5876b0e86 0x5943b981a7060a 0x1dc4010898f064a) (w 0x1d0c3c387528137 0x1c543ec886882f7 0x5ee010851d02f6 0x5ec3b080650249)))) (q (q (q (w 0x26c0b287730ed6 0x26c181890c8137 0x42c0b286288137 0x26e04d850d0136) (w 0x280c0c08951063d 0x26c1138021099a 0x218439b409b823a 0x42e2ee87530e86)) (q (w 0x280c43789430019 0xac208ec22711a6 0x132c231805d094e 0x9d427a88fd04a2) (w 0x223417488dd059e 0x13340b4895101ce 0xdbc1bc837b0042 0x89c0c08a030136))) (q (w 0x280c043405d8e9a 0x39e1138ae50226 0x39a02ec11d00ba 0x7422a40e7823a) (w 0x39c27a84ff0ac6 0xde41bd805d07d6 0x76113809b06de 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16948833462204113388403493100016812051),(2,1876169),(5,127008962437172),(9,16913309897),(10,139102650966175),(11,3210026233041367851037),(14,68009198616282844391178292),(15,62569216823395208158838919),(16,106113140441140),(17,108312164221061),(18,12618536826695666352150),(19,1013432526134952140),(20,98417364869254),(21,968374535937269895),(22,108312969494662),(26,309514329482496960372060397585),(32,15369576500),(35,963883583378350223),(38,118211594215559),(41,6491133728864293958900754025783321),(43,1013394038730530865),(44,37782510923162962289221657),(47,109960826658825),(49,9334768657760558587969),(50,15369576601),(51,14906410433261427138592),(52,15237582622516415488022),(54,693265463762203131503955836936),(63,64987179291706597158600849),(69,1148541613527728276),(70,1040457420286337199),(71,1207024624592855044),(77,869298092444385332),(78,38386973688841894594027540),(80,5801001902343641559859117187842065),(81,19647258416744840498020384),(86,15237582629110666403887),(87,837764099362381959),(88,38388006913694299167621151),(89,71939277558301698171461791),(90,76773910840009155496648756),(91,131401304367238),(94,981899631423725713),(95,1000275199001013014158245199894),(98,9408852901870930763936),(105,1031442525657808948),(106,1033125767164584837124),(108,68627642574065513304557175929808691225),(109,1031427681042202664),(110,932355636938809479),(111,118210788794515),(112,77077544414125840653402246),(114,1008912430745722932),(118,67103020796429785594249361),(120,21103543196644288077541455869631676445),(125,1884233),(127,84122639949876),(129,103364630306868),(130,968386083560874141),(131,10000425012),(132,86321931657350),(133,6715326497341832142945),(135,84122639835188),(137,84121834528820),(138,1031422181739896884),(139,235851753922577),(140,10537312308),(141,10000310324),(142,8301940162807540645940),(154,1787976884513071108),(156,1072086602608110823239584227366),(157,1416267477408951249535312181486815401545711640),(158,25993897505195122300600324),(169,9408807857625299656851),(172,8523395679382683246727),(175,347126234128327920250567975886888086159494),(176,7895918115861831000198),(177,963870386419859607),(179,139101174472878),(182,29319661219441791654371348),(184,96768030212136),(185,10330505473188882989061),(196,869284898573287476),(197,23576857594774246954082331),(198,9371810785588147372176),(200,1687709),(202,1270082716897075218),(205,77077101530108795473338518),(206,623979815212817127169307402387),(209,39715351877986009869311789911239737490),(212,1148557006959288372),(216,125905154768936),(219,7674750867050664763528),(220,6383316631413488566420),(224,37783433354930146722947097),(229,124830114095222515898785879),(234,67102393593621030745907342),(236,90170222338100),(280,57729417890313586323169300),(282,1855552871975280713),(284,2576140871672402891056360156561430),(286,761192459464155268),(287,95119098552372),(290,92919806599220),(295,130870869115775872464527380),(297,1026915284114505781),(299,38385793119740276307656724),(300,1867976),(302,11437445232199360462895),(304,767611684168060962188527058950),(311,569510755752658333621990514740),(312,1040455773166428295),(317,1035932929870848134),(318,1819489987679600669),(320,711654512695975969),(326,1387141674538803220),(327,12819341489),(333,96725429056282854917668884),(335,1878069767647412269),(336,16040845503),(338,4612235510914549817373),(339,9445881522747994726607),(342,15237582622516214161430),(345,26296534923586286502748168),(346,9445881507353758130336),(353,1720444885033271343),(355,1022608294668062850242652594198),(357,38388006895662307666550809),(360,7121222419309793493125),(364,8301967182756440096913),(372,106115355779217),(378,8523377657286786998407),(382,762601591975086493424551100422),(383,4611978784842451255318),(384,9445881510652964102334),(385,12282388532),(386,12550823988),(387,12013690932),(391,1148524020133584948),(398,103366039732276),(399,103366039601204),(400,97867541938228),(401,846774597487591476),(402,103365100077108),(404,421967249968925371922678417641454482661380),(414,38083561678349067230781470),(419,19647369056666439204921348),(420,5829873724570430832665),(421,8301967165713808564359),(422,1711436585125814325),(424,1638441),(426,11843201538727830822919),(429,124830113842983000930181145),(433,9298167931629485654164),(439,106115557187636),(440,106115557081245),(441,9334921798841399500947),(442,103915527053364),(443,139100905914420),(444,106115557072948),(445,106115556941876),(446,9408979013654874849332),(447,1148542163887808564),(448,1148557006153900205),(449,7748727289405614060789395989651518),(450,37781330209931861403369492),(451,139100905906228),(452,1139500876215558196),(456,1783461190794838047),(457,1638568),(462,2072672),(469,38083524784860919274766366),(470,124830113842981351662739478),(471,1400689311288639550),(472,9408852905719422787737),(473,140200686117036),(474,1040437629077045423),(477,106115691282591),(480,860288146021327007),(481,140200551833772),(482,140200551743647),(487,623979815286680679502962737308),(488,864791743836618804),(489,1144019320927789214),(492,11806479192865823432752),(494,37782658398028115705462816),(495,37783470248423791700189209),(499,33551012250551835888664620),(506,14906410399176365350944),(515,1585336894332592157),(516,6288180879510487931351258483826719),(518,1040432131183157383),(520,1026936177184374916),(525,247607655226182268162763169796),(528,30830486416546752706707495),(536,999917328669024391),(541,569517103203606215920463184006),(550,224306412503116),(557,15680218895398507937804),(558,250083535267882063511752671273),(561,14094540948),(564,58337054090517622757064720),(565,9408870902522121977908),(569,1860056470931497033),(570,968384434159108228),(572,193520556285969),(583,3579060206902842753046),(584,110510112833552),(588,38387453493357688700248089),(593,37782916652440197487820817),(596,123709689569481),(598,123709689569425),(606,125909182521497),(608,140202431144134),(611,8264852992934283845665),(621,9408879931166014693577),(627,1040449725517078678),(628,15237560095721782919194),(629,9408911459111648346271),(631,1062975421309206734),(632,102265185861787),(635,15101182109),(638,16980230301),(647,15237582613718174720022),(651,792320012116512374461794000928),(656,3579091724402780667936),(657,12986944721041146249247),(660,1540281106178498585),(664,1153061707440677054),(665,123710025072799),(670,1540298698364862486),(673,8449613206687204286623),(681,1144037465621381278),(682,125357748543540),(692,126045163959114853190877234),(699,84122639941766),(702,77380661294731186580938902),(719,4612176960270029504558),(720,37783433323428041827393568),(721,1139536614974398628),(723,633901773896604295776607633568),(733,140202833797270),(734,10268876934),(735,1867879),(740,846844681832268992830538719254),(741,1540282755446136851),(756,860288146155643045),(757,4685909879623765975069),(758,1153061707239350462),(760,1040453574142926980),(763,14966989006),(766,1540284404982276118),(769,125906027847732),(771,1540300897656692758),(772,792308828851619089900059754525),(777,87971199107206),(778,4686035998006323879967),(787,9408852905719489896601),(792,193520556818505),(793,103366039478324),(794,216055242866692),(795,218254266122244),(797,10330505474288394600455),(798,222652312633348),(799,224851335888900),(800,84672462872628),(801,1878069768117198868),(802,139648580640823),(803,3579028674008131698720),(804,3547445),(805,16624574865262901811396616),(806,4686036001304858779701),(807,3318029),(808,3481873),(809,1139537709519003701),(810,19345137664825822487609374),(811,127008761233447),(812,19647258425752038611853334),(813,4686035998008270110752),(817,3514649),(818,3547417),(819,3219739),(822,3318043),(824,3514653),(825,3547421),(827,3547423),(830,3252517),(832,970638686314141785788682256390),(833,3252519),(834,9445746393866841890961),(835,220458121805900),(836,222657145061452),(837,217707194990636),(838,3252549),(839,222105241501740),(840,224854020571180),(842,37781330218940160975093792),(843,3121461),(845,29319919442339125835145248),(846,240186664709712207524212817951),(848,3137847),(850,3547447),(860,3547457),(861,30830929165428868883472390),(863,1040435979809554582),(865,3449161),(866,217709342736460),(867,8412517030714137452596),(868,100615582834820),(869,3579060203603771187231),(870,1585320400987365407),(871,4686036000206823546911),(872,15237582613719651172374),(874,14631420061),(875,1540282755446104086),(876,9408969986661927780404),(877,109962505379892),(880,81922609938484),(882,7047093129305731334176),(883,1148518522240204950),(885,119998505593084561550655492),(886,77077544414117043620905126),(887,3481969),(888,47152793000966894869995573),(889,33249444896445931912036384),(890,10773348923201055662093),(891,38387195225412265564250143),(892,2693517401724400336913),(893,77078245304819051872379030),(894,631425590627289396237514752148),(896,18135842874288826065534996),(897,1153061709319749822),(902,77378373754333264321159318),(903,1787959290313760772),(904,1855536379099422752),(905,1823978191459598342),(918,224306882363473),(919,47153752236140336288874524),(920,18135916674775919785852948),(924,1819489987813892140),(925,93702598165064096694992915),(930,1148544911861473446),(931,137454121574547),(932,77077212197062438848536726),(934,716156463324733492),(935,13422616617),(936,1013428127752511641),(938,9445872513899270996140),(939,5645379301272462032926),(943,97868145918004),(946,14094852773211485429791),(954,11437373172956055117849),(955,3800466180030908219465),(957,2072604),(960,104465886789684),(961,846769649215381556),(962,1720444885033271358),(963,14093884498192558907423),(964,1720444882952806462),(965,12618009843414641926166),(966,1148536115969646727),(967,1153061707843297487),(968,3383639),(969,3383607),(972,14093884498192760234015),(973,3416445),(974,3121505),(975,4612235516962065334304),(976,314466089897847845463141826577),(977,130857387319462),(978,1720444885033345086),(979,1153061708313116883),(980,1148557007093506231),(982,1396149973036736534),(984,140202162249881),(985,3383679),(987,4686035992508765798431),(989,115462210887732),(990,11363757328498918924313),(992,869282149525799048),(993,88517129011230),(994,3121473),(995,141295700901952),(996,1387141674270367780),(997,3137889),(998,38387453493361538668937248),(999,9445746381771072979101),(1000,1148518521434792086),(1001,1148518522240098454),(1002,2576106208444092026863626024591382),(1003,936859236566245521),(1004,3514721),(1005,314474552489441279634735104029),(1006,1445708813008764960),(1007,30528955906383902220296221),(1010,9445881489758954447001),(1011,1153061709319610556),(1013,62569327638966539927036037),(1014,14093884498192558989367),(1015,15101255881),(1016,84122639171612),(1017,106115355779241),(1018,10268876852),(1019,869295344537821337),(1020,3320765255823988736044),(1021,1878069768117198884),(1022,12617670708),(1023,10000318516),(1024,720662262310944904),(1025,104465886789779),(1026,38388006895676051696123935),(1027,112713432350856),(1029,3416373),(1030,29319919505397767626555414),(1032,3579028655863706599444),(1033,1013428126947205273),(1034,116010759012502),(1036,9445881507353287975065),(1038,14906410399176231149600),(1039,169882936098876),(1040,4612235490570833002516),(1041,30527775292244086355132436),(1042,37782658542149351430856729),(1043,208915733127228),(1044,1445688469291941908),(1045,7416307274094698725521),(1047,1585320401456832529),(1049,905329638242435217),(1050,14899929238),(1051,4686036004055584063548),(1052,127008023093449),(1053,4612235510912603635741),(1054,905311496569036933),(1055,5152286701149998147341654684778638),(1057,711652310518341665),(1058,3137879),(1061,1135033015347019972),(1063,631418941461381932449369677974),(1064,229256563998780),(1065,4612122919274396909628),(1066,4612235510913610252320),(1067,100616321007668),(1068,123625283020393902612987908),(1070,11806488200064608182289),(1073,1148524020133707828),(1074,9408857406568660320428),(1075,4686035998007330529311),(1076,1585336894333050953),(1077,4612172460518827065376),(1078,3578997148810740203545),(1080,37781330218939061262123040),(1081,19647332235247982129446932),(1082,193520556646432),(1084,3579091736498079531030),(1085,140204578291884),(1086,37783433354935644885319712),(1087,37783433354935644281241632),(1088,87971467567254),(1089,1153027619291390109),(1090,140202162643145),(1091,855784546192687254),(1092,435607954119430555184777435430724456038406),(1093,103366375276596),(1094,106115557081140),(1096,1040445326866129032),(1097,3579028655863706583048),(1098,1139536614974136484),(1099,905329638645112884),(1100,3579060207449779937300),(1102,208915733127269),(1104,19647258394216945212899348),(1105,1261089811427696662),(1106,1148557008704118973),(1108,9408852905719288570009),(1109,240188780329932554224498057238),(1110,19647332212729982784610326),(1111,226505905651744),(1112,125909249327237),(1113,4686035992508430213151),(1114,15237402456538739040278),(1115,1843406),(1116,19647258394216945212899336),(1117,4686035980413802307616),(1118,9408965508355497320607),(1119,10330415389651463372805),(1120,100615985537171),(1121,1927609364018274324),(1122,1148548761762881695),(1123,1585320400047841305),(1124,1153060604707446836),(1125,138553499181212),(1126,11437274089915827929119),(1127,208915598884965),(1128,193520556253201),(1131,14430011540),(1132,11806479192864883712025),(1135,9445881489757880590388),(1136,1153027618150424628),(1137,5213094309532466403477882791854132),(1138,1720444884832018526),(1139,127008962560166),(1140,963857191877664901),(1142,1040455223410835663),(1144,9408965501208202059959),(1145,77076954032733892203765910),(1146,91819959591047),(1148,14093884498192089145375),(1149,9445602261084499345565),(1150,97867541979188),(1151,1153045213624926303),(1152,703178656626871830444914221076),(1154,38388006895679900658098201),(1155,11806208975238309601309),(1156,87971199107205),(1158,103366039642164),(1161,9408623198495705374772),(1163,7896026206651404198021),(1165,1148524020133937318),(1166,127008760733831),(1168,1031448570488758405),(1169,124807187562548),(1170,124805576818740),(1171,118210654576692),(1172,3579060197555785949209),(1173,62871559003799304453374097),(1175,100617059221556),(1176,1540282755445891091),(1177,1148541614467260563),(1179,314474552120375782775898505247),(1180,100617260679231),(1181,9408911457463387553982),(1182,1148518521837371444),(1183,9408879922918737567889),(1184,905331838540906661),(1187,3813863041891659485211567396435548138635468822),(1188,1720444885033402430),(1189,1153061709118423103),(1190,1148518520964980788),(1191,9445881505701738938527),(1193,252553672137058330939536588806),(1194,1867817),(1195,140202699579596),(1197,1843228),(1200,1153061709319618748),(1201,2072782),(1202,140204712845513),(1203,122609976574111),(1204,1040435979809529908),(1205,421966752096624259329823143097241952206852),(1206,118208171532420),(1209,193520556679200),(1211,1286240),(1213,1711437685778587708),(1214,3456787022541827419344525176214846723932233750),(1215,968387732828315801),(1216,208915598377019),(1217,114362699284613),(1218,1148557009039663292),(1219,127008492937417),(1220,103365100068916),(1221,1884360),(1222,123709488029855),(1224,11806479192865621934111),(1225,77078319285468826546208958),(1226,127008023060630),(1227,9298167939327006572692),(1230,1148548762098712766),(1232,19647332235236435579551764),(1233,106115154288692),(1235,905303798645293096),(1236,67103316034419602213765266),(1238,8523409191831168762004),(1239,9445881514501657575622),(1240,37782141889190203077427231),(1241,15301664841),(1242,1376359),(1243,4686035980413466574877),(1245,309504657079770810867788259353),(1246,118210989957172),(1247,68723839180832),(1248,968389382498754719),(1249,1040445876621942919),(1250,936859236700397701),(1251,38386900045993434027507756),(1252,1004416529847599240),(1253,38386973832963681350451225),(1255,9445881521098660233422),(1256,4686022494356415168544),(1257,1720444885033402462),(1258,97868213100596),(1259,139654017458353),(1260,7674638256168252850309),(1261,1711437685778194461),(1263,37783433354953239218593817),(1264,87971198992517),(1265,87971199107219),(1267,689133765310586932),(1268,968374535937269908),(1269,1715924790650994720),(1270,1540298698834763798),(1271,4686036000207293308959),(1272,572025878461530172),(1273,1843324),(1274,309514329740850455494674063382),(1275,720660062750679092),(1276,968382783818088601),(1277,110511187443849),(1278,8486470663288422318214),(1279,905311496703254663),(1280,968380033428299924),(1281,87971199090823),(1282,77076658808251026444042385),(1283,37782510954693659118010390),(1284,12986944724889504325663),(1285,129757876101284),(1290,6936816844380297962602180143947780),(1292,16845930644),(1293,7121298999747663880337),(1294,1035925232349929606),(1295,436899197472735254),(1296,4612122909927339950112),(1297,118207768846472),(1298,1126026915805282482),(1299,1585320400517308441),(1300,887312490618208308),(1301,38388006895683748143276049),(1303,38387453493357689371549721),(1304,1585336894332592145),(1306,1148544913740783817),(1307,1441205211435089937),(1308,1711437685778292789),(1312,62871263855893024783581320),(1315,118211594543254),(1316,1148544913002610895),(1318,14899929286),(1319,1148541614467727495),(1320,999917328669073543),(1321,11806353092075787255839),(1322,1040455223410417817),(1323,10330613570575056158737),(1324,37782916652444047657664529),(1325,1387141674270367764),(1326,30829305680793252013326340),(1327,1585320401456799761),(1332,1153061706366836926),(1333,9445746397715199697049),(1334,8523364151432687296644),(1335,93696436884977388666396697),(1337,1148544363515273416),(1340,1040445877025054856),(1341,11806353092076257116189),(1344,118209782145156),(1345,69521425950599287018160262),(1346,96725429056282854917644313),(1347,140202431144086),(1348,84122706968709),(1349,110511187476613),(1350,122060220588185),(1351,31133418946813199529541654),(1353,1148524020133838998),(1354,118207768879236),(1355,1441187618913198097),(1357,96718677692073663508422681),(1358,15237433991081509568534),(1359,139654017433777),(1360,7121298999746992775313),(1361,38386715538020300621275180),(1363,711647912471830561),(1364,15237433991081979469849),(1365,10330415389101976133654),(1366,12986944728737324982289),(1368,4612172460519565484064),(1370,1819489987679658030),(1371,100616656429108),(1372,22065036237469306539098121),(1373,1040449724912951449),(1375,116009483796532),(1376,1139536614974136372),(1378,127008962281581),(1379,37781330218940160975044630),(1380,9445746381771072995481),(1381,100616455241780),(1382,824246153117843588),(1383,1585320400987086873),(1385,1144014920733589556),(1387,115462211051653),(1388,76170591758966837843533957),(1389,11363649242107861958661),(1390,4612140935320965709856),(1391,905311496300535860),(1392,824251650810110004),(1393,1769943792292634630),(1394,1013416029299310728),(1396,100616321048628),(1397,7637744768020833730696),(1398,968389931113570457),(1400,1783478785128718412),(1402,9408965508355497320620),(1403,130857387704455),(1404,87971199082632),(1405,62569032400989367489888392),(1406,1013416029299212421),(1407,15237433991081509568537),(1408,1148544910854865071),(1409,707149264137011332),(1410,5903665252851260653702),(1411,4612140935320965750813),(1413,999917327058518166),(1414,37782510860103223066525728),(1415,120410952949910),(1416,31133418915280302805082134),(1417,11400650846885391155222),(1418,1945623765279318069),(1419,10330505465492771381255),(1420,126457260597391),(1421,11363757328497979400217),(1422,1441220604597608465),(1423,1720444885033345118),(1424,86321931657268),(1425,1787969185918369801),(1426,30829748429675369062522886),(1427,7563903741933061734533),(1429,12987079838375883300889),(1430,1148524020133937302),(1432,106115691372716),(1435,8191336271656999526550),(1436,1153045214564819104),(1437,26296424243129542303260697),(1439,128452353191104577026629649),(1440,725163654659670032),(1443,53199193144132843315757192),(1445,15101182156),(1446,105015642783903),(1448,11363649248705133297709),(1449,100615985488004),(1450,118209782268051),(1451,1013410532143866004),(1452,1144041314113142950),(1454,76170776127303093832450181),(1457,86867928424477),(1459,87421443301508),(1460,139101174472756),(1462,140202699489439),(1464,1040449724912951432),(1465,193527469056032),(1466,37782658398028115705331729),(1467,138554371514557),(1468,87971467567240),(1470,194072191590460),(1471,123709689544861),(1472,140202833862860),(1473,29319661219451688064376857),(1474,127004733988935),(1478,96718751479049958212427805),(1479,1035927981732978822),(1482,1040449725516685447),(1483,1441187618913361952),(1484,9445881522747994783951),(1485,15101206729),(1486,1585320401457127441),(1487,1153061709319626942),(1490,1153061707776221399),(1491,1867849),(1494,8818480529768602697864),(1495,1071983718800367782),(1496,869295345343234214),(1499,100616052613267),(1500,7933045821429597331606),(1501,11363757335096324431892),(1502,12617996332615961337863),(1503,1657421977034260560),(1504,224854490431537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9436d81130479 0xe4a00ec01d023a 0x17ec2cd876d00ca 0x17641786df0f36) (w 0x1cdc3a187210a3e 0xfdc11180e50ed6 0xdec1a780210fca 0xecc00e8b690ee2)) (q (w 0x1c82073c09b06f2 0xd3c3b5873700ba 0x745b4877106f6 0x144c1b787f305d2) (w 0x223407382c90c3a 0x17604d83790766 0x1dcc05a88050e85 0x1dc425081f70ea6))) (q (q (w 0xdec39b872116d2 0x26c02e801d0ed6 0x88c56f839280bb 0x17600e805d01ca) (w 0x1db205ac0b50ed5 0x743b540e7800a 0x147c09b89f4823b 0x843a187530e6e)) (q (w 0x2da43b8837b069e 0x21a08ec11d0136 0x1d3450181870226 0x47404d83ed112e) (w 0x7600e80e500ba 0x253408f878b0e85 0x26ca02ec02110c6 0x1dc42ee877308d6)))) (q (q (q (w 0x21e00e809b16d2 0x1dcc05a84070e85 0x1c243c887d900ba 0x1cdc04385f90dfe) (w 0x2da43b8801d069e 0x8420b809b06f6 0x9bc465843a80bb 0x1944a083630d8e)) (q (w 0x2da401084cd0ec2 0x2cc457480e506f6 0x26c44683b506f2 0x1dba010c01d0606) (w 0x26c44683b500ba 0x1dac010801d0606 0x344f38ae48043 0x8400e81410296))) (q (q (w 0x7601082270302 0x1d2a010c20d13fd 0x1fd400e405d80d6 0x1ae29287da803b) (w 0xb44068847f0175 0x1c4111829105de 0x26e1b585fa810f 0x2d63b08b9501f5)) (q (w 0x1d2a05dc58d0ec1 0x1942df40e5850e 0x2d65ca80b50ede 0x1722089ca23001a) (w 0x15fc2c0841304aa 0x6406a411d8262 0x4961d787ac81ab 0xc0c19a826306e9))))) (q (q (q (q (w 0x5ee50286d482cb 0x23f20d0c4a709ed 0x320d3c303047e 0x69c49e8141156e) (w 0x9da0d3c72915c2 0x6ae4978acb11ea 0x52c0a089f70019 0x7d40f0871d0356)) (q (w 0x69c394894d03b6 0x7460a5800c8367 0x61c0efc9e70d91 0x76c0d9821d8fe2) (w 0x1ca40d381ab0e52 0xf2c3c041a783b6 0x69c0f881e50e56 0x66c0bd41ab8a06))) (q (q (w 0x1ccc38f87410796 0x7fc0fd81db0356 0x6ae0d381f103ca 0x31c03a858b0eb9) (w 0x9dc08a80a90ece 0x55c3b48303143a 0xc0c19a8b530122 0x5943c140758796)) (q (w 0x1d045a983cb00ea 0x6ac28187330e3e 0x7ec0ff81e503e2 0x26d203ac1db034e) (w 0x55c0a8800d156e 0x6ac03a87350e56 0x1d60d381e503e2 0x25a43a5800b12a9)))) (q (q (q (w 0x275208ac0750796 0x59603a83031602 0x69e0f881e10e49 0x69e0d383490e45) (w 0x69c0ed81e10439 0x1c720d5c11502ca 0x1cbc00681f513ee 0x5040d581a703b6)) (q (w 0xc9c0b281a7081a 0x45403a86050606 0x1d040f28726822b 0x7c439441659086) (w 0x6ae28181a78e6e 0x1c9c100817b0e31 0x6ce0b281db0336 0x7ec0ff817b0e3d))) (q (q (w 0x5941e5819b0366 0x4540ed81a70356 0xf5408a83d082cb 0x43c07f800c822b) (w 0x1d40b2840d022a 0x1c438e40758606 0x3fe395800d03ea 0x7a400680710e35)) (q (w 0x61c0a080ff03c2 0x1fd40ed81811406 0x1c43fa8b5680e3 0x3fe0ed818080e3) (w 0x61c0ef80711642 0x1c60388b2103b6 0x344fb8aa7098d 0x76c0a3814b0282)))))) (q (q (q (q (q (w 0x1fd407f407180e2 0x7fc394407180e2 0x276207fc0710ed6 0xb1400680a90342) (w 0xf1c19a815102ae 0xc0c4ea41158606 0x7943944115822a 0x76c07f81150e86)) (q (w 0x1c439440ff80e2 0x4540fd8720822b 0x46456940ff81fe 0x1c40d380ff00ea) (w 0x1d6186837280e3 0x17da07fc54914a1 0x151c26d411588f6 0x55e1818bb082a3))) (q (q (w 0x17b2003c007010d 0xfb447140878766 0x1660f3805882cb 0x1d2a05fc2f9017d) (w 0xbb43a5417b85d6 0x6ce120874a8343 0x1d2a0efc23f0e95 0xbc43a541e585ca)) (q (w 0x7ee173874a83e3 0x1d2a03ec07d0e95 0x20c3a540818102 0x1de03b874a8107) (w 0x1d2a039c0730e95 0x9143a5406f80de 0x8ce131874a843b 0x1d2a11ec2650e95)))) (q (q (q (w 0x9b43a5423f84ce 0x916135874a8483 0x1d2a121c2430e95 0x1ec3a542478492) (w 0x92613f874a80f7 0x1d2a125c2690e95 0xa0c3a5424d850a 0x96e144874a84a3)) (q (w 0x15d2001c1230005 0x9142c142638362 0x99e1af88ba84cb 0xdc2134c2450675) (w 0xedc19d83ef0466 0x14dc0af426b82b6 0x29720afc7ef0976 0x9b601d841702e6))) (q (q (w 0x39419a81b31661 0x68403980d084df 0x3d439842738126 0xd7c3948737034e) (w 0xf342da893a84eb 0x9e60a484e084ef 0x114c2278b370ec1 0x10ac12589f884ff)) (q (w 0x20c0a781830212 0xa1624985228507 0x9a143c8291039 0x113c27e40278a6a) (w 0xa2e122891a8513 0x2cc421a804b0d7d 0xf4066429584ca 0x4640c4403d81a2))))) (q (q (q (q (w 0x1d8c3228752819b 0x1dc57e41898c4a 0x2be40e881848547 0xe342ea838283a3) (w 0xb1c08f833b0672 0xac63d98791048a 0xade0e8805d0019 0x27a4484802b1605)) (q (w 0xaee0a782190057 0xcec576804d13f9 0x6cc128404d829e 0xb1603b8a888583) (w 0xb1e125815d0675 0x182a164c07d0309 0x6b42e381bd037e 0x1ec4d341bd8626))) (q (q (w 0x137c40384c3037f 0x1a2409a80be859b 0x17ec2ef859d0d8a 0x161205fc35f0bf2) (w 0x8b2167c42d0482 0xb460c1818100fa 0x52e0a5824b1525 0xb962b582471161)) (q (w 0x1d5a173c40f11ad 0x2c640eb42e980ba 0x2d625d80b485d7 0x94c14b830904dd) (w 0x96c072817b03ca 0x103c493426f848a 0xbbe4f081d085db 0x43e087821d0649)))) (q (q (q (w 0x27f2178c22f04a1 0x6c419042f38976 0x61a186c555060e 0x2e3c072431b80ee) (w 0x17a412d434382e2 0xa5a1a2c33b0672 0xf0c184833b0466 0x92c00643498dce)) (q (w 0xd4e3e987d10616 0x65c0cc80af0019 0x215a057c1d303ae 0x8bc07241998362) (w 0x1e049800686c3 0xb021b1c30b1659 0x2194006817b00ee 0x9142ea85d70616))) (q (q (w 0xa32160c28b0296 0x11bc268428d86b2 0x16d43d1436f89a6 0xb06160828b048a) (w 0x239a1b1c14106c5 0xd140724373848a 0xdd6125806f068b 0xde4446823302ad)) (q (w 0xb1e1dc82c682af 0x258a089cad70225 0x293c54142a7854e 0x8a446f43798a6e) (w 0x21c1df80068453 0x17c422a84b30a62 0x14dc1d886271152 0x2141218250800f))))))) (q (q (q (q (q (q (w 0x18742418378810b 0x21e29b84bb149a 0x2d2a1bcc22707f1 0x11521c1c7ff08c6) (w 0x11521c5c3010a62 0xe4e45483b114e6 0x89c5db82a3056d 0xebe5cd8566856f)) (q (w 0x15ca1d8c4ff1702 0x32121c5a50486 0x5c21dac05d00ee 0x222a1ebc2a9055e) (w 0x18f41fa43e983be 0x5745654347868e 0xe1c1f4415d8496 0xf2c0ad857c87d3))) (q (q (w 0x2f0422643eb8a96 0xfe600c841a87db 0x66e479819b08a9 0x33c04b80a708a9) (w 0x2da01ec4ad007a 0x9541264097828a 0x5240848180814f 0x14640c940cf8f1a)) (q (w 0x7420a2c1c9038a 0x64e10d8083107a 0x716199828f04a1 0x9420e8c25504a1) (w 0x7c4550428f83e2 0xfdc0f287ce8667 0x7cc4b944018442 0x10360a78b0a880f)))) (q (q (q (w 0x13040a8880708a9 0x9920a8c4290106 0x382132c28b0baa 0xee419d82650096) (w 0x99614585d5048a 0x105e0c3813f0769 0x1e3128151000d 0x107e14585d111e1)) (q (w 0xc72211c5b515ed 0x6840684437860a 0x2972068c207012a 0x10e61d18bbd0b96) (w 0xd12206c5370819 0x239c07080430096 0xb52021c2450ad6 0x8fc1e680a903f6))) (q (q (w 0x81406740a98b6a 0x1cb435d8858819f 0x2602070c493092e 0x228c50c42d586b2) (w 0xffc41a89cf023e 0xd164428ba508aa 0x942090c121068d 0x188c153425384a6)) (q (w 0x293c4768382854f 0x15dc0c343478976 0x76c140807d1446 0x2a04401800c8503) (w 0x12ec3fa84628707 0x2541e280ae879b 0x192414d40af8122 0x4a43ea429b8d72))))) (q (q (q (q (w 0x1924029443b8a4a 0x1d82029c6b90cca 0x1dbc07d858901ce 0x110e25d8a6c8883) (w 0xca212bc35d04ad 0x2eec1c782dd0032 0x2a6c1f0825d0f92 0xd7c35c86a50c92)) (q (w 0x2d34443401985f2 0xca62c8876e84bb 0x942222c5490a85 0x3404682471242) (w 0x9142b5827116b2 0xf4048800c811b 0xaa01ec21f15d6 0x894164402b829e))) (q (q (w 0x1d0c1cf89f0843f 0x9c61ae85130a72 0x2d520fdc1fb168d 0xff2046c08d048a) (w 0x2d540df401b8036 0x2c92164c24504de 0xb2412c439f857e 0x113e172800c8897)) (q (w 0x5d20acc4bb02b2 0x82413544518e1e 0x6c07b831484d7 0xee41c1401b87fa) (w 0x5ec59842c7858e 0x149437b431591f6 0xff60a183b48707 0x2dca229c08d0895)))) (q (q (q (w 0x23438482c90fb2 0x11660f9860513b6 0x1db41648add0ec1 0x47c5dc42c985ca) (w 0x126c04e88110e86 0x27607a81f30ec2 0x11243a187a10921 0x27042898115023e)) (q (w 0x12ec04e8987132a 0x114c3a9409d885e 0xa9c4b18773013a 0x1ca439b876b0882) (w 0x1d842cd80e6813b 0x1b7c38588750136 0x7cc52d86430c92 0xb1a073c36b01ea))) (q (q (w 0x1d4c22c87730592 0x1dc41b5844101ce 0x1ca439b81f3013a 0x1cc57d409d8ed6) (w 0x2ac0eb896d0122 0x97208ac1f10412 0x9ac0ad817b03ca 0x9ae286809c84bb)) (q (w 0x1a2c59188bf08a1 0xda433280ad0006 0x215437486dd06b2 0xe2ee849b10ea) (w 0x2b64c3883912cd 0xeec4b6807308d1 0x10bc055811509c6 0x1c84285819112ce)))))) (q (q (q (q (q (w 0xa039c4bb0412 0x2b43b0807303fa 0x15ec39482cb0e86 0x9ac3b8809d0882) (w 0x4540c840038ed6 0x1d0c390854b077e 0x962039c1e703fa 0x152c0a980ad02b2)) (q (w 0xcbc15f8144822b 0x2c8c334868b0746 0x1e6c14f817505aa 0x3bc35286650cee) (w 0x21d440886e90dbe 0x51609482f90936 0x1d844c3883912ad 0x69408a8743028a))) (q (q (w 0x110403987730e52 0x27439480030ee6 0xe3b5826b0ee2 0x14943b6859b0f3d) (w 0x1ce3b9808d0bba 0x39208ac5930ec1 0x175422582471242 0x79c03982c70516)) (q (w 0x9743a18441048a 0x9ac3b880030ea6 0xe3b58729013a 0x224a039c81f14b5) (w 0x1d84390805f093a 0xd641b4868a80bf 0x1ae43328888813b 0x1ba41ca812d0246)))) (q (q (q (w 0x126c463886d1022 0x95c3b9412d83fe 0x1dc439480f512ca 0x3d4096876101ce) (w 0x4b639481ff06ba 0x16c31e873907e9 0xa6c0bb863b0246 0x1ae424d81ff1022)) (q (w 0x48e46386e90cca 0x26fc586841b1535 0x14343b8835f104a 0x1ba435c812301ee) (w 0x1d640ff8761118e 0x20e43b741238ed6 0x13ec38584550032 0x166c3b9834d110a))) (q (q (w 0x14343b8835f1176 0x1ca40ff80050eda 0x48c3b580030eb2 0x1d64394812d0e6e) (w 0x2ae200cc76b0006 0x5dc15c834101ae 0x2a140d683e11022 0x7fc1ae80f514f6)) (q (w 0x143451c877081af 0x1d8446386df0f36 0x18ba091c7590ed6 0x81c1f5819b0512) (w 0x4843a1412d8796 0x16c0918773025a 0xa6c0bb811f0066 0x1cdc0ff805f1022))))) (q (q (q (q (w 0x1994324867301ae 0x126c46386e90d72 0xce3b587590ec2 0x23043b6844f0881) (w 0x5d409387430b26 0x1c8202fc03100aa 0x56c09e812d14ae 0x1d4c3b584cd0376)) (q (w 0xe4455a8b968243 0x1dcc09087430736 0x18f431b806707ea 0xcc07b80ef00be) (w 0x35c39b875303fe 0x1ae433286490ce6 0x1d8424d88c70dd2 0x1102019c76b0eb2))) (q (q (w 0x93c58a405f815a 0x17ac3b989650ee2 0x143b6805f0e86 0x1dca02fc72901ea) (w 0x2dc42898517068a 0x19943ec84910ab6 0x1c2424b84a10d72 0x166c1a6886b0e16)) (q (w 0x1dc4317876d06be 0x1d640ff850d000a 0xcc02f87370ed6 0xc3ac80190ea6) (w 0x2552001c76b0e52 0x2ac0c84019800a 0x641a880028067 0x2c3c22a40038006)))) (q (q (q (w 0x1e9448088e480bf 0x2343a1876f03ba 0x1d4c33987b3131a 0x17e4039870b0dfe) (w 0x1ca407a87730bba 0xc280877106d6 0x9ec004808480cf 0x57c1f183b90766)) (q (w 0x1e3c15a8685010e 0x19c3128a4f116e 0x2600184bb0e6e 0x199407a81bd1555) (w 0x1ecc38586730c92 0x7741b585fb0dfe 0x296c3a9898d0e86 0x1c2c39480f50c92))) (q (q (w 0x1dc41b5859b0bf6 0x21a033c0030a02 0x1dcc312841f0772 0x192452d875300ce) (w 0x1db42cd85fb0e16 0xdac39480f50012 0xc28087710e6e 0x19e28180028013)) (q (w 0x1fbc1a887590012 0x140400140098006 0x16c0368194810b 0x20841ef808f0002) (w 0x193c336867d0dea 0xb6c1a0868f0d16 0x6bc58e88d907b6 0x198c33886b1035a)))))))) (q (q (q (q (q (q (q (w 0x1dc44618643137e 0x69c3b0856f010a 0x1cdc1ae872901ea 0x15403640018012) (w 0x19244c682fd0e86 0x1c2c16d81ad0ea6 0x198c338807310fa 0x230c1ef834d10fe)) (q (w 0x1db404287710b36 0x69c07a835d0002 0x1ca400480030e6e 0x1dc2000c0670ec2) (w 0x3d41ae8085070a 0x40048737034e 0xc3f780670e52 0xb9c54a8a468003))) (q (q (w 0x258c2de8ba70976 0xe0008761016a 0x52425d8a4712c5 0x15608083b48013) (w 0x16e0a487c11402 0xbcc5398ad91529 0x110c37e40678976 0x12ec03382e5152a)) (q (w 0x1ac3b98067974e 0x2d402d87430502 0x1d8424d87370002 0xc3ac876b0ee2) (w 0x16e08882e68007 0x44a001c3510005 0x400180830976 0x1db2001c0030032)))) (q (q (q (w 0x243b8406b80ca 0x42f589b70e86 0x29244b1400983f2 0x2e54033406d8976) (w 0x243b9806d0976 0x1d8400187370002 0x32004c98b0ed6 0x161a033c433058a)) (q (w 0x175403384e30542 0x2d5419d8339102a 0x243a9814f048a 0x1db2004c98b0002) (w 0x2a3402d87530fbe 0x1f642ae85130be2 0x2417083e10d6e 0x43b0849b1316))) (q (q (w 0xc39b835d03f2 0x151c13f40098ed6 0x1d0c4b3827880cf 0x54440387730bd6) (w 0x1b621480010106 0x1d4a035c7df00d5 0x1104036806b1576 0x43b580030012)) (q (w 0x52417540038e6e 0x1d4c1d387431026 0x2c7c1c68513009a 0x17e437f87b30f4a) (w 0x1dbc1c987730bba 0x42808771044e 0x144c15185f08013 0x1ecc52a87430f0e))))) (q (q (q (q (w 0x1dcc2ee85f90dfe 0x14043b8836b000e 0xadc3a940078002 0x1dc41b58009000e) (w 0x1e00087590a02 0x16c27f80270be1 0xd4400340098002 0xc32689f2800f)) (q (w 0x47c32c8742804f 0x4026c5bb0f62 0x1dcc00382f906ba 0x1cdc0018007004e) (w 0x78413340278ede 0x1d4428087430ee2 0x16e3a980010976 0x402d804d0ee5))) (q (q (w 0x1c3a982f906ba 0x60c0148250809b 0x27e41da818d0866 0x10345aa833b0672) (w 0x53c1228a55043e 0xf54000898b009a 0xa639b8003000e 0xe5c22e80090ed9)) (q (w 0xbe40138a550e86 0xb841ae80010ea6 0x1cdc00180070052 0x2a3413889f28013) (w 0x1cdc00180070002 0x16ec00140078012 0x260008009029e 0x1fbc00480070ee5)))) (q (q (q (w 0xeec1f940038006 0x22041fe8186800f 0x40018219021a 0x3f41da40098eb2) (w 0x412013c1850302 0xe0c3a180298a16 0x1d6415d87530012 0x1363b980010006)) (q (w 0x16e326850d0ee1 0xc00082830ea6 0x1dac3b9804d0b1e 0x1134008863e809b) (w 0x70c28c80c30182 0xa142ae825f0266 0x19443ec88cd0656 0x1abc35a86b70f26))) (q (q (w 0xbe41718a370942 0xb32008c39703da 0x115c008872100fe 0x10f40338a8708aa) (w 0xc14187530012 0x2b1c3b840118002 0x85c0488aeb09fa 0x294c51b82d70e42)) (q (w 0x2a5419587930d5e 0x7b41cb8011023e 0x1d4c17c80cf0e86 0xc04182830012) (w 0x262c026858f0002 0x22008c76f0ed6 0x86c015875300b6 0x1dbc00180010022)))))) (q (q (q (q (q (w 0x5fc07f8108809b 0xc10d814909ee 0x10c45bf405b8002 0x19e00180010212) (w 0x1abc01e82d707b1 0x7a43c984550e42 0x47c563832b0a0a 0x1d0c1cb806702fe)) (q (w 0x141c1da877100b6 0x1dcc53989330a6e 0x1d4c00482f9009a 0x4008821b0056) (w 0x1d843b785910006 0x12c2004c0110fde 0x2bc0688aeb08be 0x291c0c840118342))) (q (q (w 0x642015c4bb0292 0x115201ec7731492 0x142c08f84fb148e 0xe9c38b86a50656) (w 0x1d0c01e84bb0f32 0x143425d802b0ee2 0x1d6415d875305f2 0x1dac00480030002)) (q (w 0xc0158000809b 0x1dc430a803c8003 0x43a1850d0976 0x1dac0048003009a) (w 0x428180028003 0x8240bd80068003 0xfe41ed40039106 0x1b7c35c86430ff6)))) (q (q (q (w 0xd7c4df85610dd2 0x88418a8400800f 0x340a68a468013 0xf61ae8b8c8057) (w 0x1363de86970135 0xa5202dc8850321 0x2d642c082910b6e 0x25ea033c56b048a)) (q (w 0x1ae1b587bd0d2e 0x1102036c1ef02dd 0x1d8c3b8807f8ca6 0x297c24840858002) (w 0x1474158826f0dba 0x43b18773000a 0x124408f806c810f 0x1994137833900a2))) (q (q (w 0xbdc3a9870b048a 0xdac03581c112f6 0x1db42cd85dd01ea 0x1dd4350894880a3) (w 0x38c0dc824c80d7 0xedc59883e502c2 0xc2c03783350672 0x24137807b134e)) (q (w 0x261108001048a 0x296c146812b0751 0x1e1450a80f702e6 0x1b634386ab0586) (w 0x2c5c101849f087d 0x1ef400d826d1646 0xe94196873b04c2 0x1d4c17c81310eea))))) (q (q (q (q (w 0x1b4296859700ce 0x1994352876f0eb2 0x1ecc3c8870b0c92 0x1a3434187050d86) (w 0x11cc34386790d8a 0x1d8c3b987610dfe 0x1ca408a876d0002 0x17e438487d910d2)) (q (w 0x1d843b980850bba 0x25aa00dc0010ec6 0xe8407b80ef053a 0x1cc3ba83a50f92) (w 0xfec3a9845b05f2 0x1d8c2cb884b00ce 0x1a9438385f30002 0x17742fc870b0c92))) (q (q (w 0x12542ce84570ee6 0x1b63b6856b0ec2 0x19c3a981310759 0x1d62039c7730ec6) (w 0x1dbc00d859300da 0x6e3b080850e52 0x271c55185b100d5 0x1ae1b483590a56)) (q (w 0x274375884513a5 0x2a8c1d281730b5e 0x1ac03981250cba 0x165c03387530262) (w 0x1d643b985dd0ec6 0xda400087610ede 0x6c04287290eda 0x256a035c7610b26)))) (q (q (q (w 0x1f64434876b06d6 0x17742ce85f50e12 0x43b187610ee6 0x6e00d806b010a) (w 0x43b1835b12ed 0x24043876a80d7 0x14439b806b0ea6 0x1db446786ff0e52)) (q (w 0x1dcc2ee85f30026 0x17cc009876d0b2a 0x1d6400d876f010a 0x63c11b8b1a8013) (w 0x195435386670c6a 0xd04098812f0752 0x14a449887850586 0x1e443d984e90c0e))) (q (q (w 0x177438586ff0c92 0x43b184b70a4e 0x1b4c2b4809c8037 0x4c40928607074a) (w 0x12dc29385dd05f2 0x1d4c2cb806680a3 0x22742fc876d00a2 0x177439487610036)) (q (w 0x1dcc3b78759010a 0x14600087630012 0x4c3b6801b119d 0x2402885dd0be6) (w 0x263b980850e52 0x2400dc57b0881 0x914029895a8013 0x1dac3528a6f0ea6))))))) (q (q (q (q (q (q (w 0x1c2c38487d9118e 0x43b1835f104e 0x1d842cb87610ee6 0x13fc29983ae80a3) (w 0x72c3b5821300d7 0x4c3b68595048a 0x1b62f980010ec6 0x2143b0805101f5)) (q (w 0x1102028c0090e52 0x1c843a9805100da 0x1ae43528a9714de 0x1edc38586ff0e86) (w 0xf541af88270c56 0x1dcc04285f30012 0x2639480010ec6 0x14609882f912f9))) (q (q (w 0x1d84004859704c9 0x1b4c08e406d8002 0x26742ed88510d3e 0x1cdc0c885b30c3e) (w 0xefc289875301ce 0x43b1851f0e86 0xaf41d540738eb2 0xa7c5548aff05aa)) (q (w 0x1b7c36e81e70f36 0x126c0398559140e 0x1d8400486050ed6 0x4c417c876f010a) (w 0x43b187290ea6 0x1cdc1c68b3a80e7 0x1d8c45b85030602 0x2403986250002)))) (q (q (q (w 0x1ca43a9876f0eb2 0x1ee2d9819080e7 0x6442d988c51435 0x1a8c3318a570e42) (w 0x147c3a18051077e 0x1d843ac86050ed6 0x1ca43a981310012 0xda41a780010ec6)) (q (w 0x144c042836b0e6e 0x2141b587370a06 0x5cc06c8438810f 0x1e445548aff00a2) (w 0x1b7435286650c92 0xda41ac81310dd2 0x2343188976811b 0x1d840048605010e))) (q (q (w 0x1d8c39487530ede 0x1cc1b587370002 0x1b43b74073810a 0x1d842c6875900e6) (w 0xcb4210877480db 0x17ec2ca870b0d4a 0x1ce2cd813105f2 0x9543908491051d)) (q (w 0x1a943ec832d11a2 0x1f243858709045e 0x4c417c85fb0b2a 0x166c00087630ea6) (w 0xdc01d864a810b 0x24fc0c840378d76 0x1a8c3ec88d10e42 0x1d0c302836900a2))))) (q (q (q (q (w 0xee00087630ea6 0xec0398b130109 0x10f43ac851b0a3e 0x13439b81310ede) (w 0x43b182f90b36 0x1a9434040518ea6 0x1ba444c8ae30b2a 0xdc1428493083a)) (q (w 0xde0f3813105f2 0x166c2fd86970109 0x287c01b887880e7 0x1cc01d81e700b2) (w 0x166c026873700a2 0x10f43ac80130eda 0x4c417c87710ede 0xde00087630ea6))) (q (q (w 0x1cdc1c5836b0461 0x22c28184ff01d6 0x194c3b8806d0e52 0x2431280010ec6) (w 0x1d4c01b876b0eb2 0x194c03680090e52 0xde00087630ede 0xa2c18581bf04dd)) (q (w 0x1d64004801312aa 0xdc3b7865300da 0x4e00d80010ec6 0xfb43628b231171) (w 0x4c40ff8a21091e 0x1fe414c894e806f 0x155c289851b04ee 0x166c503886b092e)))) (q (q (q (w 0xdc3b080050eda 0x1cc41ca874301de 0x2b1c4d882ff143e 0x194c3b8862f06be) (w 0x7fc2ab83d50012 0x1ca43a981310026 0xde22080010ec6 0x21ac3b6822f1589)) (q (w 0x1d8424d8825161a 0x194c3b8835f03fe 0x1ca400980010ec6 0x1d0c460892a8077) (w 0xf8439b86cd05ae 0x1c8435c80530fb2 0x1234250870b0e12 0x166c122886b0bf6))) (q (q (w 0xec002876d0b2a 0x1dbc329877106be 0x4c0ff80010ec6 0xde00d80370e52) (w 0xdc3b5850304e9 0x1dbc32987710262 0x1d8c00987530e52 0x1d8a01dc01b0002)) (q (w 0xcf2026c00100fe 0x1c044d088a105f6 0x14e07a895a80a3 0xc9c3b5860500a2) (w 0x1460dd877106be 0xdc3b581ab0025 0xdc394800900a2 0x146009804d0076)))))) (q (q (q (q (q (w 0x2e9a02cc0610565 0x1d0c02c80438086 0x1ca4004876300a2 0x1dc41af803b0002) (w 0x1d843b78013009a 0x10d42cb837280a3 0x84c16c81d7014a 0x439486f90e42)) (q (w 0x4c026877106be 0x14fc01d83cb0ec2 0x14c01b876b0012 0x2e9c01b876b0e52) (w 0x14408f812b0e86 0x439487630ec2 0x224445b403b8ede 0x166c25187210922))) (q (q (w 0x22c3b680eb0b2a 0x243b7803b000a 0xdc3b580130e52 0x2600d804d0ee2) (w 0x2a72009c427003d 0xc4c18884b912a6 0x1b5c26887530b62 0x19243c882b1055a)) (q (w 0x157c20c86e90dba 0x163428e876f101a 0x126c00087630ee6 0x59c1f9401f8ec2) (w 0x1f9410683bf03ca 0x10243a940378c46 0x1ba416086a512c6 0x147c588855f0ede)))) (q (q (q (w 0x7c31180370e86 0x1d8c3b887590012 0xd443b0849b0002 0xa5c03a800c803f) (w 0x161444a823f0482 0x5f201dc2e50ad6 0xec2c28b670492 0x1d0a01dc20d05ca)) (q (w 0x147428f8773006e 0x1dbc1d68234809b 0x13400087630b1a 0x1d8c3b980090ee2) (w 0x1fda028c7610002 0x240288753048a 0x1463b0858d0ede 0x1443a181e30ef5))) (q (q (w 0x2d8c39b40518ee2 0x32029c50d006e 0xec2c281010482 0x14c028403b85ca) (w 0x11a028c0090ee2 0x7a023c83f090a 0x7e1a8875900a2 0x1f040c3811116cd)) (q (w 0x2be40b44051841a 0x123411188331386 0x1b74518855f0e42 0x1d8c02684410da2) (w 0x1443a183a7064e 0x135a02cc7710106 0x1e243068255170a 0x1e4c3c887b30662))))) (q (q (q (q (w 0x1cdc417872080c3 0x1dc402682190446 0x43b180090eb2 0x9041b0831680db) (w 0x61c48b800d01d6 0x1a4c36e806d15f2 0xc9c3b1804d00c2 0x1443a183a705f2)) (q (w 0x43b8801f0106 0x18622080090eb2 0x22944c283d70ea9 0xef40b3406d8bce) (w 0x14240db85a714d2 0x245c006804b12c6 0x144002818515f2 0x1102025c7710bce))) (q (q (w 0x1843b987c700da 0x1dc400f8083000a 0x1102030c0090eb2 0x184036c75304de) (w 0x1400487590106 0x6400f4061803e 0x864085401f80c2 0xb945d34061841a)) (q (w 0x276c3ce863080e7 0x1fe433874280eb 0x1dbc039817d16ce 0x1d439b810d0b1a) (w 0x18428e87610936 0x240008763064e 0xc0f2837080c3 0x1f2c55640039106)))) (q (q (q (w 0x18403e87210f0e 0x1d8c28e87610012 0xc5438640618002 0x18410c87530d92) (w 0x1d439b80030e86 0x1634314876f00e6 0x17cc00486050a3a 0x1d842ab80010ec6)) (q (w 0x1ce0bd829680c3 0x147c3a180510011 0x2163ac80010ec6 0x187c0fb85db10a9) (w 0x75c0cb80b70e6e 0x1f409f872103a6 0x21e00483b500ba 0x144c3b0849b010a))) (q (q (w 0x147c3a183bf041a 0x1843b980010ec6 0x1863ac801f0012 0x1e6c3c889ed0bf1) (w 0x1d8431886df0dba 0x7c03080010ec6 0x26c25089ea80c3 0x86411187370e42)) (q (w 0x1c82042c00903b6 0x20bc044848d0192 0x19cc3ec81af0aba 0x78c04d870b0e12) (w 0x4340b48737008a 0xbbc0c28af901d6 0x166c28f8085030e 0x14028876d0e86))))))))) (q (q (q (q (q (q (q (q (w 0x20c00087630012 0x2400f875900c2 0x1160a38800803f 0x7c00c8351003d) (w 0x2d9c4f1800c803f 0x834028802100f2 0x1d4c1c083488043 0x47c01b8743026e)) (q (w 0x7940b340618ee2 0x13ba03cc3f307ee 0x16dc0eb81cf09e6 0x15ac0b3860105a6) (w 0x122424381d6810b 0x1e404283ef153e 0x90c1dd80470076 0x11e5d3820d0ad6))) (q (q (w 0x16343b781370e86 0x47c3b8876300c2 0x1d8400080090aae 0x2161da817c80f3) (w 0x22615886dd0c61 0x16343b780790ea6 0x1dcc3b8804d0ec2 0x43b1800900c2)) (q (w 0x1cda03cc01f0eb2 0x18a428e80750006 0x1d8c2f985570ee6 0x2df43bb40758002) (w 0x1f02046c49b0ab2 0x7c08f8513010e 0x1d41df849b041a 0x1d64004876100f2)))) (q (q (q (w 0x15140cf81d2810f 0x90400784ef001a 0x15ac3628583026a 0x133c3b68413082a) (w 0x16642cd859d0df6 0x17e42fd85db0b8a 0x1b7c36e879b0f22 0x262c04388530ab2)) (q (w 0x1d8424d8075077e 0x47c0048079041a 0x43b1801f0eb2 0x2cb4289884e801f) (w 0x43b18075011a 0x9a43b78009041a 0x1d640078753076e 0x1e43b0801f023e))) (q (q (w 0x1db42cd8836801f 0x9a40338773071a 0x242c6876f0582 0x4dc3a980010ec2) (w 0x1e400787430a3e 0x47c3ac80010ec6 0x4dc036400f803e 0x1d8c02880050e86)) (q (w 0x14600480830002 0x3a033c2191609 0x3e00f875900a2 0x3c00c87610b2e) (w 0x104c01d8ba6801f 0x2403484d50b56 0x14743b0858d0ede 0x1d8c3d987650e86))))) (q (q (q (q (w 0x11a00fc7910002 0x1d943a1801f023e 0x1dbc36e87910f66 0x242ab87590b1a) (w 0x1d8c3b9876110d2 0x1d403f401f8002 0x1d6424d801f0ee2 0x1dba00fc7730ec2)) (q (w 0x14743b0858d0112 0x7c3a987630ee6 0x7e3b085970002 0xe34198839f0391) (w 0x1ba43528677173e 0x2034547855d0832 0x184029804d0e86 0x1dc43d48753006e))) (q (q (w 0x1d8400485970936 0x1cdc1b383570ec6 0x1ea43a982f90a1a 0xd3c30287c712c2) (w 0x1d643b88001001e 0x25c0ea403b803e 0x642023c7490c3e 0xa5c023804d8a9a)) (q (w 0xccc0f2817b10f6 0x7c1a783bf07de 0xec1b587370432 0x14e0048759001e) (w 0xe8c2b586570661 0x17d4467859f0eda 0x1dbc2e28413082a 0x942fe84d109aa)))) (q (q (q (w 0x1b74352879b0f22 0x4dc31886e90dbe 0xd643b0875305f2 0x1d0c28f800f0076) (w 0x96000876300a6 0x1c8408f81eb151d 0xed419980670ede 0xd8c1dc814b0582)) (q (w 0x14c3a1851f004a 0x1d841a787590012 0xec1b58737003e 0x165c0008763001e) (w 0x11c39b401f8ec2 0x5ec1b5887b052e 0xfbc3b881f103ca 0x24106834f006e))) (q (q (w 0x7a012c759077e 0x1d0c01280198032 0x1d8c28e87730a3e 0x9600785130002) (w 0x7c00480210eb1 0x20c002806c8043 0xde3ac801f0012 0x1d0c39081eb00b1)) (q (w 0x2402880010042 0x1dcc01b8759003e 0xf4c02482528077 0x245c57c83ef02d2) (w 0xec11181f11066 0x1d640418037064e 0x24010800f069e 0x255400f8001000a)))))) (q (q (q (q (q (w 0x20ba01bc01f000a 0xcc439086a30fb2 0xfc412a8223071a 0x1cdc04182510096) (w 0x1d5415482af0a1a 0x1d4c4c280050bce 0x1dc431189630f52 0xbe409b89550eb2)) (q (w 0xdc4b187a90ea6 0x1d640048771000a 0x1d8c00f800f069e 0x843a180250002) (w 0x7c0418b788043 0x841b587370432 0x640048759001e 0x7e43ee803c801f))) (q (q (w 0x14743b0849b0ef6 0x43b187710ee6 0xbe40784019801e 0x143b6877b0732) (w 0x1dcc28e800f0032 0x6600087630ee2 0xe6400c835f0275 0x3c004816b05f2)) (q (w 0x43b187730a3a 0x1b7434d82b08033 0x14740fc835d0abe 0x1f4022401f8936) (w 0x28243908b410e86 0x147415886dd173a 0x1d8c2c6876f0936 0x7c2cb87370ec2)))) (q (q (q (w 0x3c004858d0ede 0x1d8400c87530ee6 0x21200fc0010ec6 0x4340a382051182) (w 0x92c00989628043 0x404515800d0ee2 0x8454581830e6e 0x43b187730a3a)) (q (w 0x240a3801f0106 0x612009c0190ea6 0x51c00987210416 0x7c04180190ea6) (w 0x1dec3b840138012 0x1d0c30a85eb0043 0x1dcc0078013004b 0x147416f85208027))) (q (q (w 0x208a01bc35d03f2 0xdc390882b01d6 0x7e41ae80050eda 0x7c00087630ee6) (w 0x240a3800f0026 0x5fa009c0190ea6 0x51c460810d13f6 0x240098737040a)) (q (w 0x9400f80190ea6 0x11e2009c773001e 0xb8c1f086b70fb2 0x66007835d03f2) (w 0x202c4568b510e71 0x2bc434486b1026a 0x145417c81f90c12 0x102c258401f8a36))))) (q (q (q (q (w 0x24c0d98aeb005e 0x258a012c1a104e6 0x7e424d86e501da 0x24031851306ba) (w 0x1d8400780190e42 0x126c58380068033 0x8bc0e8400783f2 0x640038770805f)) (q (w 0x1e3b0800f0ea6 0x19f418c86f5035d 0x18f434580f915b6 0x2ef41ca838f05ba) (w 0x207453d83e10b96 0x1ae432486730f22 0x126c2af86e90dba 0x1c17c835d03f2))) (q (q (w 0x1d8c3b0800f0ea6 0x22f2003c3510002 0xc2c18485d10346 0x8cc12283cb066e) (w 0x2c9a00cc1470fa2 0x645b680990222 0xd4c1a480770366 0x4c0038597028e)) (q (w 0x3ea003c7610012 0x4c00cc7610086 0x1c3a180170ea6 0x1a6c0008763001e) (w 0xd7400387430a3e 0x1d8c3b0800f03f2 0xde3bd80078002 0x4c30e807b1315)))) (q (q (q (w 0x18bc28980070e6e 0xee00783d50aae 0x2b1c439803901a9 0xec1c6869510e2) (w 0x5ac01b877106be 0x1d4c17c80070012 0x7ec14b4039801e 0x75c5b380250122)) (q (w 0x43403e820503aa 0x1b2c3a180258066 0x1c39b87630ec2 0x3c00080090aae) (w 0x31c0e680108067 0x461e280950342 0x804390807d0066 0x4c2ab85130072))) (q (q (w 0x1d4c3658743040a 0x43b1800f0ec2 0xce00480070e6e 0x2eec3e487131039) (w 0x2ef401b877106be 0x1ae432487910b96 0x1d8c2af86e90dba 0x1d4c3b0849b0002)) (q (w 0x1c82019c033001e 0x1d0c0198201004a 0x1d8c3b087530d96 0x155c00780070e6e) (w 0x81400880010012 0xcc100872100fa 0x1d843a986cb0e86 0x4c00387370ec6))))))) (q (q (q (q (q (q (w 0x40048557001e 0x1d4c3658743009a 0x1d8c3b0800f0026 0x6400387370002) (w 0x1d842cb80010026 0x1f644b9801e800f 0xf8405186b70476 0xa1a008c35d05f2)) (q (w 0xbe400f868901f2 0x7e28d851506ba 0x192409c802f0f91 0xb5c00f89730dd2) (w 0x1d4c00087630022 0xd7400480070106 0xb5c1784011801e 0x4e41f087c904aa))) (q (q (w 0x1d8c37486b90c92 0x2400380830002 0x442ad800f06ba 0x1c002876d0ea6) (w 0x18745348bac8023 0x2d9c5638405071a 0x18bc5b68455023e 0x81427d81810ee2)) (q (w 0x1cdc086850d0a16 0xf542ab80830022 0x1c3a9800f0026 0x143b685950012) (w 0x26c40104011800e 0x1d8c0088743002e 0x4600787530002 0x11545b384050fd5)))) (q (q (q (w 0x43428584fb0302 0x7b439087370e86 0x440ed820103f2 0x46003800f0012) (w 0xd7c1f087c5017d 0x51c5458352803f 0x2400289550043 0x1d0c00880070026)) (q (w 0x9600087630a3e 0xbe2de84c901b9 0x2bd40d080930195 0x271424184850902) (w 0x129401781830d92 0xbe2f3808312c6 0x84017850d0459 0x13a2017c08305de))) (q (q (w 0x1cb40c585df096e 0x15741cd8691092e 0x1f644838991050a 0x1c2c37f87090d72) (w 0x1c82019c09b137e 0xcc39b821714b2 0x1d0c01280010ec6 0x20c17781db0042)) (q (w 0xbc3b8859b06be 0x3c1ea80130022 0x143b680090aae 0x143b68595000e) (w 0xdd42de4005800e 0xba430940078306 0xa8c11381bb16ce 0x1dca007c7590ed6))))) (q (q (q (q (w 0x1dc400087631166 0x1d0c002876b0a02 0xed447a82508023 0x185a009c1010b7a) (w 0xcc2010c5f90bb6 0x8438586a5014e 0xecc0bd83790556 0x22dc23e8a69071a)) (q (w 0x4dc17c851314d6 0x62400887630e86 0xdac004800f0002 0x143b585010ee2) (w 0xeca012c7530eb2 0x2b241bc80130556 0x167459f4013844e 0x1c2c38386770142))) (q (q (w 0x4c26583fb0042 0xe341d9829902f6 0x12b453487a70e42 0x14ec062848d08fa) (w 0x9427a88b709fe 0xdac11381890022 0x1dac3ac85010ee2 0x140078743026e)) (q (w 0x43b187530012 0x275c12d400f8e6e 0x25dc00740118892 0x12b447f400f800a) (w 0x26dc0fa87210de2 0x83c27a85010ee2 0x1d8c39b80170e86 0x24002876b0002)))) (q (q (q (w 0x4c1ce862a8027 0x3c3b9800507aa 0x3e400f40138ea6 0xb8c1c68873137e) (w 0x1c842368a6903ea 0x140425684550ee2 0xbe427a8b391032 0x1d0c29f820f06ba)) (q (w 0x1dac0008763002e 0x2d72010c009000a 0x5fc5b3840f048e 0x7c07c8642804b) (w 0xb8c58e89bf0d62 0x9403e872103ea 0x22dc236834b0b7a 0x5c3a1820f06ba))) (q (q (w 0x18843b880090ec6 0x400787370042 0x143b580130ea6 0x260c5b3401f84b2) (w 0x158c1a585bd0302 0x7c04183b1116e 0x1cdc00b8743041e 0x400787630ea6)) (q (w 0x2400280130ed6 0x3e002876b0a06 0xbba009c5b3175d 0x5e1078b5700aa) (w 0x1dca00fc0050739 0x7c3b889370032 0xbbc112872105c6 0x7841ae80010ec6)))))) (q (q (q (q (q (w 0x1d6400b87430e6e 0x1dac0078009056e 0xa4c2784019800a 0x1dc449b87730692) (w 0xc2c02b850101d2 0xed408084bf0282 0x1cdc1ae81e10032 0xadc3ac80010ec6)) (q (w 0x1dac00780170e86 0xed200cc009000a 0x86c01382ef0282 0x3c002876b0032) (w 0x2c44f940198012 0x20c003401f8e86 0x28644a58b74800f 0x13fc2028b810aca))) (q (q (w 0x1dc400386c902f2 0x1c8400f87730a02 0x1d640ed822506ba 0xadc00b82ef0eda) (w 0x20c0008763097a 0x1dac00c81930e6e 0x6004800f000a 0x1db2003c7610b2e)) (q (w 0x40048595097a 0x600380050ed6 0x1627c80dd08a9 0x1ca003c2330669) (w 0x16cc275400983ca 0x12ac05e400f946a 0x3e0078190802f 0x115200cc21500d5)))) (q (q (q (w 0x18a4001401f87fe 0x5244bf805e8043 0x3941e0825a804b 0xc3401540278676) (w 0xbb425d80650fea 0x37c006402b8002 0x1d3a017cb95085e 0xbc3b7802b00ca)) (q (w 0x425d896305da 0x8fc3d1402b8ee2 0xe643e6876f0b56 0xbe24d851d0b1a) (w 0x2db438186010ae5 0x41c381b1078a 0x104c376876e8067 0x1a744068a8f04aa))) (q (q (w 0xcc3a181370a3e 0x7e424d802f0ee6 0xddc1c3830505ee 0x40d883890e6e) (w 0x168c3b08753073a 0x215c1908325124a 0x403287f50362 0x1d8c03287610b2e)) (q (w 0x743b8802b0eb2 0x2474128402b8002 0x1bc223402f8482 0x420180d30856) (w 0x26242ff8a248067 0x11140ac8037860e 0xe62b58a0b0aea 0x39201bc001006d))))) (q (q (q (q (w 0x1b8201dc241123a 0xc0c0ae81990c06 0xac394403d8002 0x116019898a8087) (w 0xe6421d87430072 0xf43a981b10976 0x1dc4021849b0eb2 0xce00080330ec2)) (q (w 0xdc14b84230019 0x282c172837f112a 0xcc3b980450ad6 0x40d887710976) (w 0x3401d80448067 0x262449183250236 0x6c43b8803316d2 0xce3b8839d0002))) (q (q (w 0x4019804106a1 0x402080ba8067 0x1d4c1ad8710806f 0x7fc01b876f0016) (w 0x402087610a3a 0x1d8c0158729073a 0x204201cc7710066 0xc8a01dc1ff0262)) (q (w 0x9dc1bb8297060a 0x1d0c01d8b6d01d6 0x168c3a98ac10d96 0xdc3b7856b0016) (w 0x1043b085570936 0xcc3b1802b0e52 0xe43b981b10ee2 0x1dc41ce80010eb2)))) (q (q (q (w 0x402087610b2e 0x3ac24d816c806f 0x143419287530e6e 0x1043b081b101b6) (w 0x4280876b16d2 0x4c400587528073 0x14742c688ab0ede 0xca2005c0010936)) (q (w 0x1f9c4b08b6d1732 0x7cc00587c70ee6 0x2e0c3a1850d0e6e 0x14043b580390936) (w 0x1d8c01b83d516d2 0x1ca43b880410ec2 0x2e00080330056 0x17cc5058b770ae9))) (q (q (w 0xae00081b10016 0xce18381070641 0x3201bc0010199 0x16a44c482a9005e) (w 0xb94015826308ca 0x17cc07d856b1416 0x1043b081b10016 0x4019400b8002)) (q (w 0x1d842cb800a8057 0x8a2005c0010082 0xd0a017c0010c4a 0xa5a019c00d00ee) (w 0x232411e8377086e 0x402e817101ca 0x39411f83768073 0x340198077021e)))))))) (q (q (q (q (q (w 0xce00081d90072 0xc8201cc0010639 0x418f403b8002 0x1060008324807b) (w 0x41a021c0010231 0x408d40458002 0x1260008306808f 0xc12025c0010605)) (q (w 0x45b4404d8002 0x14e00087f480a3 0x223202ac0011115 0x449340578002) (w 0x17e000875e80b3 0x1b62030c00106ed 0x43dd40638002 0x19e00089d480cb))) (q (q (w 0x28a2034c0010c65 0x4320406d8002 0x1d600089bc80e7 0x40a03cc0011225) (w 0x4486407b8002 0x1fe00087fc80fb 0xf42042c001061d 0x455f40878002)) (q (w 0x23600081648113 0x268a047c00106f9 0x447040918002 0x256000837a8127) (w 0x6a200ec0010039 0x410e40978002 0x1c600080708133 0x43a04dc00103bd)))) (q (q (q (w 0x41f4409d8002 0x28e000815c8143 0xd1a052c00102ad 0x41e640a78002) (w 0x2ae04a803c8003 0x52401180250821 0x12ec02980590002 0x177441d40238016)) (q (w 0xa400a87370ee2 0x1fc034800c804b 0x114023800c8053 0x11c04c803a80d3) (w 0x1140aa80868077 0x12c051803b001a 0x340da831a808b 0x291c0a6814300da))) (q (q (w 0x16402984bb0322 0xb4019877080db 0x14940a6814313de 0x1b4011874305a2) (w 0x1db43a986050c5a 0x2c394805900a6 0x154a016c00b12aa 0x124422089871122)) (q (w 0x1c844aa86050ec2 0x149428786af10ba 0x2c3a187530252 0x16424d843a80b3) (w 0x1663a983990e86 0xb402c802504b1 0x1d8c00587530732 0x112012c7590ed6))))) (q (q (q (q (w 0x1d8c005802512aa 0x12ec00e89a8804b 0x272400a805100fe 0x6fc03a847512c6) (w 0x10200ac05100fe 0x294014402d8132 0xb2014c04b0146 0x2aa016c00d008e)) (q (w 0x1fc01640418086 0x11e0058954805b 0x79c29283a70cb5 0x1d0a02cc01d0e52) (w 0x1c22001c0590006 0x24c4678721022e 0xc9c31480030216 0x74394876d0c0a))) (q (q (w 0x2c3b587710bba 0xc01487528007 0x2c012876312aa 0x1c840f88a408007) (w 0x2cac518809f091a 0x1c5433b87d90392 0x4a41d3860b0e2e 0x5202cc01d0e52)) (q (w 0x1d8c00582590052 0x2c4aa80250006 0x56005876c8007 0x9611983c70675) (w 0x8cc12580610059 0xcfc1b683e68053 0x168432d89d110f2 0x14740f98a1f140e)))) (q (q (w 0x175c20840618bba 0x10c020809900eb 0x1f5a03fc00b006e 0x8b400b8891003e) (w 0x1dbc019809916ce 0x20c0c381830b12 0x14c00a83270ec2 0x181431684f90e52)) (w 0x542c987710a1a 0x3f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14430085273),(1,15033426006),(2,9334971346135089815687),(3,855784546461147176),(4,106115355779112),(5,229),(7,9408879919619464487069),(8,76775607994528573653319720),(9,1148544912465666214),(10,100),(11,119860794826897),(12,1153045213155434655),(13,103),(14,1581209),(15,67706930020168864339656728),(16,76776087713454532282523688),(17,14429708441),(18,824254949747769384),(19,6752256015937081245736),(20,139100503203880),(21,1343635),(22,12617564200),(23,140202833617041),(26,309514329482496960372060397585),(27,12953354397),(28,12617924772),(29,11946467368),(30,12617924756),(32,12953469085),(33,1286293),(34,118210386386984),(35,41),(36,1466515),(37,1499315),(38,1532083),(40,16980123837),(41,1253525),(42,12617965732),(43,12953559214),(44,262724076121103952510153188362627322216479),(45,140202162593949),(46,84121834545192),(47,11946795156),(48,314474552637028746869973655574),(49,1148555906574942356),(50,14094508165),(51,11946803357),(52,1220742),(53,1153045213155164319),(54,118208037330984),(55,110510113611816),(56,12281454625),(57,10335994003),(58,1026930678216949892),(59,84121834528808),(60,1148513574035120285),(61,12617752723),(62,12617924761),(63,109964116074536),(64,110510650499112),(65,110511187370024),(66,140200686051463),(68,14161313940),(69,1148541613527728276),(70,77681158625073230251171976),(71,1148557008502792340),(72,12953510045),(73,140750441668753),(74,12953559197),(75,140204712763585),(76,11074052136),(77,11611185192),(78,103364361756712),(80,139100503253032),(82,106115557154856),(83,140203236532439),(84,9408879905323732836392),(88,38388006913694299167621151),(89,71939277558301698171461791),(104,62870525909568882736169000),(112,56826565865772297699424396912852254724),(138,1638501),(168,9408879927316784029736),(177,963870386419859607),(197,23576857594774246954082331),(206,623979815212817127169307402387),(211,85772108046369),(223,110510717607976),(226,57733181580107307199561768),(248,106114751537192),(281,100617059360808),(284,2576140871672402891056360156561430),(286,96218475716648),(288,127004801294376),(290,127005875298344),(293,100616522227752),(300,1867976),(301,96768164429864),(318,1819489987679600669),(322,1585320400450224159),(338,4612235510914549817373),(344,124830114095201073207369768),(359,1071983718397173800),(378,8523377657286786998407),(426,11843201538727830822919),(439,1540278906820091926),(481,140200551833772),(487,623979815286680679502962737308),(494,37782658398028115705462816),(502,3320765255824458596401),(515,1585320400315981849),(520,1026936177184374916),(523,5903674260050582601768),(544,230),(572,193520556285969),(584,110510112833552),(588,38387453493357688700248089),(596,123709689569481),(608,140202431144134),(627,1040449725517078678),(665,123710025072799),(670,1540298698364862486),(723,633901773896604295776607633568),(772,792308828851619089900059754525),(803,3579028674008131698720),(818,3547417),(836,222657145061452),(850,3547447),(860,3547457),(861,30830929165428868883472390),(868,100615582834820),(871,4686036000206823546911),(887,3481969),(889,33249444896445931912036384),(930,1148544911861473446),(931,137454121574547),(968,3383639),(973,3416445),(985,3383679),(993,88517129011230),(995,141295700901952),(1004,3514721),(1014,14093884498192558989367),(1015,15101255881),(1051,4686036004055584063548),(1086,37783433354935644885319712),(1096,1040445326866129032),(1104,19647258394216945212899348),(1111,226505905651744),(1114,15237402456538739040278),(1115,1843406),(1120,100615985537171),(1123,1585320400047841305),(1127,208915598884965),(1140,963857191877664901),(1148,14093884498192089145375),(1154,38388006895679900658098201),(1172,3579060197555785949209),(1180,100617260679231),(1187,3813863041891659485211567396435548138635468822),(1194,1867817),(1195,140202699579596),(1200,1153061709319618748),(1201,2072782),(1202,140204712845513),(1213,1711437685778587708),(1219,127008492937417),(1225,77078319285468826546208958),(1227,9298167939327006572692),(1238,8523409191831168762004),(1239,9445881514501657575622),(1245,309504657079770810867788259353),(1252,1004416529847599240),(1253,38386973832963681350451225),(1263,37783433354953239218593817),(1273,1843324),(1295,436899197472735254),(1299,1585320400517308441),(1303,38387453493357689371549721),(1316,1148544913002610895),(1340,1040445877025054856),(1364,15237433991081979469849),(1368,4612172460519565484064),(1382,824246153117843588),(1383,1585320400987086873),(1449,100615985488004),(1459,87421443301508),(1468,87971467567240),(1486,1585320401457127441),(1487,1153061709319626942),(1491,1867849),(1496,869295345343234214),(1503,1657421977034260560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x4c44e58239145d 0xe64001851d03fe 0x542ca801e8067 0x22ba00fc7590066) (w 0x14742c4876f0562 0x1d4c3ac8071002a 0x7e0238003003e 0x1c8402e821716f1)) (q (w 0x1f641a78b9d005a 0xa9438a88370e6e 0x166c3ac87ed0732 0x177428e8729002a) (w 0xcc48287588067 0x20da019c01f0006 0x8cc01e834f1272 0x12c39b80670086))) (q (q (w 0x166c3ac8753054a 0xc28e8033002a 0x2c4aa801f0bba 0xb3c2d58498803f) (w 0xb42c4876f04b2 0x2c286873700a2 0xa40508bb08067 0x1dc401987530096)) (q (w 0x740018729002a 0x1ca2014c047003e 0x79c02c401d803a 0x8403d8743037e) (w 0x1db40308737012a 0x17742f9851d0c0a 0xc014801d0262 0x1cda010c00b003e)))) (q (q (q (w 0x8403f801500c2 0x7c014801d0262 0x8600589550006 0x1d4c04889df0e6d) (w 0x7401080150b36 0x177400f80030a3a 0x26b2001c76b0052 0x7e25d805309ea)) (q (w 0x92010c4170301 0xec03388c1159a 0x14c01040258096 0x10c39b4021841e) (w 0xa61a78365007a 0x9e125806f004d 0x3402f819d00e5 0x9c01d802d00d2))) (q (q (w 0x12c01d802516a6 0x7600e8758804b 0x9e00187ef0ec5 0x9e013800b04b1) (w 0xb3a019c5010005 0x1814120842d0022 0x1b3c3a9401180de 0x9c39480210e86)) (q (w 0xc0198771002a 0xf628180028043 0x1cdc0d3836510f9 0x17743a98399007a) (w 0x5401987710b36 0x542ca802102d6 0x864f98002802b 0xb42c980110ec1))))) (q (q (q (q (w 0x6c3b7876d069e 0x16dc05940338016 0x14cc2b188b7084a 0xb402b800309fe) (w 0x164c3b0806b0022 0x1ecc47c87c30e86 0x1dbc019897b0dfe 0x8400185570036)) (q (w 0x1d6401387530eda 0x2c4aa800b002a 0x5635d88b48007 0xa405880250e85) (w 0x17cc3b6802707aa 0x2c001804b0042 0x96052802c8043 0x1d6422080030022))) (q (q (w 0x2c3b681150042 0x192001c00b12aa 0x60c5b380990112 0x1d2008c0530106) (w 0x86005807d013a 0x26ea013c3971251 0x62a014c36503fe 0x71c142855d092e)) (q (w 0x1d1a019c6750dbe 0x1a01ec00d00c6 0xf2003c04b0792 0x71402a403d80d2) (w 0xcd401f83c30136 0x19c01e824b0672 0x1e003804b0076 0x5c05480d100f1)))) (q (q (q (w 0x12a453c40178102 0x1341e7403d88aa 0x18c01d89631326 0x842088a4912ae) (w 0x1b425d800100a6 0x1ca43b187730046 0xf542ab80030016 0x1d8c00d876f02a2)) (q (w 0x600187290ee6 0x1ca4000801f0ed5 0x63b1801b0ede 0x1d8c3b9805b04b1) (w 0x1dca00fc0030016 0x964001876312ca 0x1d82010c00b0ee2 0x152c3ec88c7130e))) (q (q (w 0xa42fd87430e12 0xd943b6859b0ee6 0x8e001800b0e6e 0x8401180a70ed5) (w 0x1dcc3b18001003e 0xc00d876f0ea6 0x10944e489ae8003 0x13ec31784550b66)) (q (w 0xca00fc50d0a16 0xf743cd82dd05b6 0x1dc42cd83650bf6 0x1cdc116889112c6) (w 0xe5c28f81ed003e 0x20c3a18187026e 0x1dcc3b683d50022 0x155c00d876f0ea6)))))) (q (q (q (q (q (w 0xc39480530002 0x4600582590016 0x1dc401a838d001d 0xc01387430ee6) (w 0x13ec00b87210a1a 0x4401387430ee6 0x6c3b787530002 0x1e444a3400f8006)) (q (w 0x1b7435c86a50cca 0x2aa200bc1310dd2 0x156c36e8017072a 0xb6c00b401f83fe) (w 0x860ff85610c8e 0x182435783550029 0x4c450f8021092e 0x5600f851b03fe))) (q (q (w 0x22843c880f301c1 0xfb413e86af06aa 0x101c2b086890c12 0x541ca838f002e) (w 0x1cdc50f801f0a36 0x4c400d8761001e 0x1d4c000801103fe 0xf2000c00b174e)) (q (w 0x96427a808309fe 0x1dac00d876f0e52 0x1bca007c00b0002 0x1dc4171859b06ca) (w 0x123425785010e42 0x1bc16784490b56 0x1cdc0d38069085a 0x1dcc3b685030116)))) (q (q (q (w 0x43b5801b0ede 0xc005800f02d6 0x272000c00b04b2 0x3e3648077038a) (w 0xe4006803f0389 0x23a4006c04b0056 0xf2c04d800f008a 0x91419c83350786)) (q (w 0x402587730ede 0x600183d50036 0x1a2007c0030ee5 0x10a4260899705ea) (w 0x110402d84bb09ce 0x462ab800f12ca 0x2e7c00283bf0455 0x258401685a70992))) (q (q (w 0x14404785e7012e 0x3c3e387710a1a 0x43ac801d02d6 0x96a001c0030016) (w 0x6fc0048297047a 0x124026802d0136 0x1d640208095006e 0xfba002c7610002)) (q (w 0x84404983bf011a 0x1c84248874303e2 0x289c23c8acf091a 0x400e8759001e) (w 0x96c24b8bbe8013 0xb3c12086bb0b56 0xdbc016803100de 0x11042e2853d069e))))) (q (q (q (w 0x1bbc46785fb0b12 0x1b74371879b0f22 0x7cc55880090dbe 0xc2cd80050e6e) (w 0x1d8400887630262 0x43b6801d0ea6 0x2c5d3800b0aae 0x13c3a280b88007)) (q (w 0x1bc120842d0026 0x22c0b180690882 0x5ac3b087ef0032 0x1dac00e802f0c4a) (w 0x3c00087590006 0x32000c00b174e 0xcd419c83c30136 0xe025803b048a))) (w 0x15b400380850049 0x2c00780010006 0xb12aa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h64 h92 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122) u123 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z797,Z1750,Z3199⟩,⟨Z186,Z1027,(R u101 Z1995 101),Z3500⟩,⟨(R u106 Z489 106),(R u57 Z1251 57),(R u110 (R u106 Z2367 106) 110),Z3874⟩,⟨(R (R Z614 u92 92) u108 108),Z1541,(R (R Z2642 u116 116) u123 123),(R (R Z614 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z64 65),Z819,(R Z1788 u33 33),Z3293⟩,⟨Z308,(R u21 Z1086 21),(R u56 Z2031 56),Z3575⟩,⟨Z513,(R (R Z1338 u92 92) u122 122),Z2390,(R (R Z3915 u60 60) u124 124)⟩,⟨(R Z668 u69 69),Z1566,Z2770,(R Z668 u69 69)⟩⟩,⟨⟨(R u65 Z117 65),Z921,(R (R Z1865 u108 108) u116 116),Z3328⟩,⟨Z377,(R u21 Z1142 21),(R u121 Z2102 121),Z3649⟩,⟨Z541,(R u21 Z1461 21),Z2420,Z3972⟩,⟨Z740,Z1591,(R u56 (R u52 Z2871 52) 56),Z740⟩⟩,⟨⟨Z161,(R Z959 u17 17),(R u101 Z1934 101),Z3434⟩,⟨(R u65 Z441 65),(R u56 Z1200 56),(R (R Z2221 u108 108) u123 123),Z3760⟩,⟨Z560,Z1514,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R Z4111 u60 60) u124 124)⟩,⟨Z780,(R (R Z1632 u28 28) u64 64),(R u57 Z3112 57),Z780⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z806,(R u106 Z1755 106),(R (R Z3233 u59 59) u64 64)⟩,⟨Z247,(R (R Z1040 u92 92) u116 116),(R u101 Z2000 101),Z3519⟩,⟨Z496,(R u121 Z1274 121),(R u110 (R u106 Z2372 106) 110),Z3878⟩,⟨Z618,Z1545,(R u56 (R u52 Z2648 52) 56),Z618⟩⟩,⟨⟨(R u65 Z69 65),Z823,Z1799,(R (R Z3311 u120 120) u124 124)⟩,⟨Z334,(R u85 Z1106 85),Z2048,Z3609⟩,⟨Z518,(R (R Z1363 u28 28) u59 59),Z2395,(R (R Z3937 u60 60) u124 124)⟩,⟨Z692,Z1574,(R (R Z2803 u117 117) u120 120),Z692⟩⟩,⟨⟨(R u65 Z128 65),Z925,(R (R Z1869 u108 108) u116 116),Z3339⟩,⟨Z401,(R u85 Z1159 85),(R u110 (R u106 Z2161 106) 110),Z3668⟩,⟨Z545,(R u85 Z1482 85),Z2426,Z4026⟩,⟨Z749,Z1597,(R u57 Z2928 57),Z749⟩⟩,⟨⟨Z174,Z970,(R u110 (R u101 Z1940 101) 110),Z3445⟩,⟨Z455,Z1216,(R Z2299 u46 46),Z3764⟩,⟨Z564,Z1518,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4134⟩,⟨Z785,Z1646,(R u121 Z3137 121),Z785⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z811,(R Z1761 u97 97),Z3251⟩,⟨Z284,(R u85 Z1060 85),(R u56 Z2017 56),Z3525⟩,⟨(R u106 Z500 106),(R (R Z1310 u28 28) u58 58),(R u110 Z2379 110),Z3882⟩,⟨(R Z642 u5 5),Z1556,(R u52 Z2657 52),(R Z642 u5 5)⟩⟩,⟨⟨Z88,Z894,Z1809,Z3317⟩,⟨Z344,(R u85 Z1110 85),(R Z2058 u120 120),Z3615⟩,⟨Z522,(R Z1367 u59 59),Z2411,Z3946⟩,⟨(R u110 Z704 110),Z1582,(R u56 Z2815 56),(R u110 Z704 110)⟩⟩,⟨⟨Z141,(R Z932 u81 81),(R u101 Z1891 101),Z3395⟩,⟨Z405,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),Z3716⟩,⟨Z550,Z1501,Z2431,Z4050⟩,⟨Z772,Z1603,(R u121 Z2941 121),Z772⟩⟩,⟨⟨Z178,Z980,(R u37 Z1970 37),Z3456⟩,⟨Z465,Z1225,(R u110 (R u101 Z2311 101) 110),Z3830⟩,⟨(R (R Z588 u28 28) u44 44),Z1529,(R (R Z2588 u116 116) u122 122),(R (R Z4165 u60 60) u124 124)⟩,⟨Z789,(R Z1654 u92 92),(R Z3155 u117 117),Z789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z815,Z1774,(R Z3259 u123 123)⟩,⟨Z292,Z1076,Z2026,Z3569⟩,⟨(R u106 Z504 106),(R (R Z1314 u28 28) u58 58),Z2386,Z3895⟩,⟨Z647,Z1560,Z2753,Z647⟩⟩,⟨⟨(R u1 Z102 1),Z901,(R Z1815 u97 97),Z3322⟩,⟨(R Z350 u69 69),(R u21 Z1131 21),(R u57 Z2080 57),Z3619⟩,⟨Z532,(R (R Z1391 u92 92) u123 123),Z2415,Z3960⟩,⟨Z718,Z1586,Z2852,Z718⟩⟩,⟨⟨Z155,Z944,(R u37 Z1915 37),Z3424⟩,⟨Z429,Z1190,Z2209,Z3733⟩,⟨Z556,Z1507,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z4076 u60 60) u124 124)⟩,⟨Z776,(R (R Z1628 u28 28) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z776⟩⟩,⟨⟨Z182,(R Z986 u81 81),(R u101 Z1985 101),Z3472⟩,⟨Z476,(R u57 Z1239 57),(R u110 (R u106 Z2361 106) 110),Z3861⟩,⟨Z592,Z1537,(R (R Z2593 u116 116) u122 122),Z592⟩,⟨Z793,(R Z1658 u92 92),(R (R (R Z3181 u46 46) u58 58) u64 64),Z793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z801,(R u106 Z1752 106),(R Z3206 u122 122)⟩,⟨Z187,(R Z1036 u92 92),(R u101 Z1996 101),Z3501⟩,⟨Z491,(R u121 Z1265 121),(R u110 (R u106 Z2368 106) 110),Z3875⟩,⟨(R (R Z615 u92 92) u108 108),Z1542,(R (R Z2644 u116 116) u123 123),(R (R Z615 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z65 65),Z820,Z1796,Z3294⟩,⟨Z309,(R u85 Z1103 85),Z2042,Z3578⟩,⟨Z515,(R Z1339 u122 122),Z2391,Z3918⟩,⟨(R Z669 u69 69),Z1570,Z2796,(R Z669 u69 69)⟩⟩,⟨⟨(R u65 Z118 65),Z922,(R Z1866 u108 108),Z3331⟩,⟨Z378,(R u21 Z1144 21),(R u121 Z2106 121),Z3654⟩,⟨Z542,(R u21 Z1462 21),Z2421,(R (R Z3978 u60 60) u124 124)⟩,⟨Z742,Z1592,(R (R u56 Z2883 56) u64 64),Z742⟩⟩,⟨⟨Z164,Z967,(R u110 (R u101 Z1936 101) 110),Z3437⟩,⟨(R u65 Z443 65),(R u56 Z1202 56),(R Z2222 u123 123),Z3761⟩,⟨Z561,Z1515,(R u110 Z2475 110),(R (R Z4130 u60 60) u124 124)⟩,⟨Z781,Z1640,(R u57 Z3117 57),Z781⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z808,(R u106 Z1756 106),(R (R Z3234 u59 59) u64 64)⟩,⟨Z261,(R (R Z1041 u92 92) u116 116),Z2009,Z3521⟩,⟨Z497,(R u121 Z1277 121),(R u110 (R u106 Z2373 106) 110),Z3879⟩,⟨Z621,Z1550,(R u52 Z2650 52),Z621⟩⟩,⟨⟨(R u65 Z70 65),Z825,Z1800,(R (R Z3312 u120 120) u124 124)⟩,⟨Z335,(R u85 Z1107 85),Z2050,Z3610⟩,⟨Z519,(R (R Z1364 u28 28) u59 59),Z2399,Z3940⟩,⟨(R Z693 u46 46),Z1577,Z2806,(R Z693 u46 46)⟩⟩,⟨⟨(R u65 Z129 65),Z927,(R (R Z1870 u108 108) u116 116),Z3341⟩,⟨Z402,(R u85 Z1166 85),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3670⟩,⟨Z546,(R u85 Z1487 85),Z2427,(R (R Z4031 u60 60) u124 124)⟩,⟨Z751,Z1598,(R (R (R u57 Z2929 57) u58 58) u59 59),Z751⟩⟩,⟨⟨Z175,Z971,(R u101 Z1941 101),Z3446⟩,⟨Z459,Z1219,(R u110 (R u101 Z2304 101) 110),Z3769⟩,⟨Z565,Z1519,(R u121 Z2516 121),(R (R Z4138 u60 60) u124 124)⟩,⟨Z786,Z1647,(R u121 Z3138 121),Z786⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z812,Z1765,Z3252⟩,⟨Z285,(R u85 Z1062 85),(R u56 Z2019 56),Z3563⟩,⟨(R u106 Z501 106),(R (R Z1311 u28 28) u58 58),Z2382,Z3883⟩,⟨(R Z643 u5 5),Z1557,(R u56 (R u52 Z2659 52) 56),(R Z643 u5 5)⟩⟩,⟨⟨(R u1 Z90 1),Z897,Z1811,Z3318⟩,⟨Z346,(R u85 Z1111 85),(R Z2060 u120 120),Z3616⟩,⟨Z524,Z1384,Z2412,Z3952⟩,⟨(R u110 Z710 110),Z1583,Z2849,(R u110 Z710 110)⟩⟩,⟨⟨Z149,(R Z934 u81 81),(R u101 Z1895 101),Z3399⟩,⟨Z406,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),Z3718⟩,⟨Z551,Z1503,Z2432,(R (R Z4062 u60 60) u124 124)⟩,⟨Z773,Z1605,(R u121 Z2942 121),Z773⟩⟩,⟨⟨Z179,Z981,(R u37 Z1971 37),Z3458⟩,⟨Z470,(R Z1231 u120 120),(R u101 Z2317 101),Z3832⟩,⟨(R (R Z589 u28 28) u44 44),Z1530,(R (R Z2589 u116 116) u122 122),(R (R Z4166 u60 60) u124 124)⟩,⟨Z790,(R Z1655 u92 92),Z3158,Z790⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z816,Z1782,(R Z3260 u123 123)⟩,⟨(R Z297 u69 69),(R u21 Z1077 21),(R u56 Z2028 56),Z3570⟩,⟨(R u106 Z505 106),Z1319,Z2387,Z3896⟩,⟨Z648,Z1561,(R u56 Z2764 56),Z648⟩⟩,⟨⟨(R u1 Z104 1),Z903,(R Z1817 u97 97),Z3323⟩,⟨(R Z352 u69 69),(R u21 Z1133 21),(R u121 (R u106 Z2093 106) 121),Z3620⟩,⟨Z533,(R (R Z1392 u92 92) u123 123),Z2416,Z3965⟩,⟨Z724,Z1587,(R (R Z2855 u117 117) u120 120),Z724⟩⟩,⟨⟨Z156,Z945,(R Z1931 u46 46),Z3427⟩,⟨(R u65 Z434 65),(R u56 Z1191 56),(R (R Z2217 u108 108) u123 123),Z3756⟩,⟨Z557,Z1511,(R (R (R Z2458 u44 44) u46 46) u64 64),Z4078⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),Z3105,Z777⟩⟩,⟨⟨Z183,(R Z988 u81 81),(R u101 Z1986 101),Z3488⟩,⟨(R Z481 u42 42),(R u57 Z1242 57),(R u110 (R u106 Z2362 106) 110),Z3866⟩,⟨Z596,Z1538,Z2594,Z596⟩,⟨Z794,Z1712,(R (R (R Z3184 u46 46) u58 58) u64 64),Z794⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z804,(R u106 Z1753 106),Z3211⟩,⟨Z189,(R (R Z1037 u92 92) u116 116),(R u101 Z1997 101),Z3505⟩,⟨(R u106 Z492 106),(R u121 Z1268 121),(R u110 Z2370 110),Z3876⟩,⟨(R (R Z616 u92 92) u108 108),Z1543,(R (R Z2645 u116 116) u123 123),(R (R Z616 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z66 65),Z821,Z1797,Z3300⟩,⟨Z331,(R u85 Z1104 85),Z2044,Z3579⟩,⟨Z516,(R (R Z1340 u92 92) u122 122),Z2392,Z3919⟩,⟨Z671,Z1571,Z2797,Z671⟩⟩,⟨⟨(R u65 Z125 65),Z923,(R Z1867 u116 116),Z3333⟩,⟨Z379,(R u85 Z1156 85),(R u110 (R u106 Z2150 106) 110),Z3665⟩,⟨Z543,(R u21 Z1467 21),Z2424,Z3980⟩,⟨Z745,Z1595,(R u57 Z2924 57),Z745⟩⟩,⟨⟨Z172,Z968,(R u101 Z1937 101),Z3439⟩,⟨(R u65 Z446 65),Z1213,(R u37 Z2291 37),Z3762⟩,⟨Z562,Z1516,(R u110 Z2477 110),Z4132⟩,⟨Z783,Z1641,(R u57 Z3118 57),Z783⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z809,Z1757,(R (R Z3236 u59 59) u64 64)⟩,⟨Z262,(R u21 Z1044 21),Z2011,Z3522⟩,⟨(R u106 Z498 106),(R u121 Z1280 121),(R u110 (R u106 Z2374 106) 110),Z3880⟩,⟨Z622,Z1553,(R u56 (R u52 Z2653 52) 56),Z622⟩⟩,⟨⟨(R u65 Z71 65),Z827,Z1801,(R (R Z3315 u120 120) u124 124)⟩,⟨Z336,(R u85 Z1108 85),Z2052,Z3611⟩,⟨Z520,(R (R Z1365 u28 28) u59 59),Z2401,Z3944⟩,⟨(R Z694 u46 46),Z1579,(R u56 Z2811 56),(R Z694 u46 46)⟩⟩,⟨⟨(R u65 Z130 65),Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3351⟩,⟨Z403,(R u85 Z1168 85),Z2170,Z3675⟩,⟨Z547,Z1496,Z2428,(R (R Z4047 u60 60) u124 124)⟩,⟨Z767,Z1599,(R u121 Z2939 121),Z767⟩⟩,⟨⟨Z176,Z972,Z1958,Z3447⟩,⟨Z460,Z1220,(R u110 (R u101 Z2307 101) 110),Z3823⟩,⟨(R Z586 u28 28),Z1520,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4145 u60 60) u124 124)⟩,⟨Z787,Z1648,(R u121 Z3143 121),Z787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z813,Z1770,Z3257⟩,⟨Z287,(R u85 Z1066 85),(R u56 Z2023 56),Z3564⟩,⟨Z502,(R (R Z1312 u28 28) u58 58),Z2383,Z3885⟩,⟨(R Z644 u5 5),Z1558,(R u56 (R u52 Z2660 52) 56),(R Z644 u5 5)⟩⟩,⟨⟨(R u1 Z91 1),Z898,(R Z1813 u97 97),Z3319⟩,⟨(R Z348 u69 69),(R u85 Z1112 85),(R Z2061 u120 120),Z3617⟩,⟨Z528,(R (R Z1389 u92 92) u123 123),Z2413,Z3954⟩,⟨(R u110 Z713 110),Z1584,Z2850,(R u110 Z713 110)⟩⟩,⟨⟨Z150,Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3401⟩,⟨(R u1 Z408 1),Z1180,(R (R Z2195 u44 44) u59 59),Z3719⟩,⟨Z554,Z1504,Z2433,Z4064⟩,⟨Z774,Z1606,(R u121 Z2943 121),Z774⟩⟩,⟨⟨Z180,Z982,(R u37 Z1974 37),Z3462⟩,⟨Z471,(R Z1232 u120 120),(R u110 (R u106 Z2356 106) 110),Z3835⟩,⟨(R (R Z590 u28 28) u44 44),Z1532,(R (R Z2591 u116 116) u122 122),(R (R Z590 u28 28) u44 44)⟩,⟨Z791,Z1656,(R (R (R Z3179 u46 46) u58 58) u64 64),Z791⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z817,Z1783,(R Z3262 u123 123)⟩,⟨(R Z298 u69 69),(R u21 Z1082 21),Z2029,Z3572⟩,⟨Z506,(R (R Z1336 u92 92) u122 122),Z2388,Z3897⟩,⟨Z656,Z1562,(R u56 Z2767 56),Z656⟩⟩,⟨⟨(R u65 Z115 65),(R Z906 u17 17),Z1818,Z3325⟩,⟨Z353,(R u21 Z1140 21),(R u121 (R u106 Z2096 106) 121),Z3635⟩,⟨Z538,(R Z1393 u123 123),Z2417,Z3966⟩,⟨Z736,Z1588,(R (R Z2856 u117 117) u120 120),Z736⟩⟩,⟨⟨Z158,Z954,(R u101 Z1932 101),Z3432⟩,⟨(R u65 Z437 65),(R u56 Z1197 56),(R (R Z2219 u108 108) u123 123),Z3758⟩,⟨Z558,Z1512,(R (R Z2459 u46 46) u64 64),Z4105⟩,⟨Z778,(R Z1630 u64 64),(R u57 Z3106 57),Z778⟩⟩,⟨⟨Z184,Z989,(R u101 Z1987 101),Z3491⟩,⟨Z486,(R u57 Z1245 57),(R u110 Z2365 110),Z3868⟩,⟨(R Z612 u92 92),Z1539,Z2639,(R Z612 u92 92)⟩,⟨Z795,(R (R Z1737 u33 33) u42 42),(R u110 Z3187 110),Z795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z805,Z1754,(R (R Z3232 u59 59) u64 64)⟩,⟨Z190,(R (R Z1039 u92 92) u116 116),(R u101 Z1998 101),Z3517⟩,⟨(R u106 Z495 106),(R u121 Z1271 121),(R u110 Z2371 110),Z3877⟩,⟨(R (R Z617 u92 92) u108 108),Z1544,(R Z2646 u123 123),(R (R Z617 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z67 65),Z822,Z1798,Z3306⟩,⟨Z333,(R u85 Z1105 85),Z2046,Z3608⟩,⟨Z517,Z1341,Z2394,Z3931⟩,⟨Z688,Z1572,(R (R Z2802 u117 117) u120 120),Z688⟩⟩,⟨⟨(R u65 Z127 65),Z924,(R (R Z1868 u108 108) u116 116),Z3337⟩,⟨Z400,(R u85 Z1157 85),(R u106 Z2152 106),Z3666⟩,⟨Z544,(R u85 Z1475 85),Z2425,Z4022⟩,⟨Z747,Z1596,(R u57 Z2925 57),Z747⟩⟩,⟨⟨Z173,Z969,(R u110 (R u101 Z1939 101) 110),Z3443⟩,⟨(R u65 Z447 65),Z1214,(R u37 Z2296 37),Z3763⟩,⟨Z563,Z1517,(R Z2486 u108 108),Z4133⟩,⟨Z784,Z1642,(R u121 Z3132 121),Z784⟩⟩⟩,⟨⟨⟨Z35,Z810,(R u106 Z1758 106),Z3245⟩,⟨(R Z270 u5 5),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2016,Z3524⟩,⟨Z499,Z1288,(R u110 Z2375 110),Z3881⟩,⟨(R Z639 u5 5),Z1554,(R u56 (R u52 Z2654 52) 56),(R Z639 u5 5)⟩⟩,⟨⟨Z87,Z883,Z1808,(R (R Z3316 u120 120) u124 124)⟩,⟨Z343,(R u85 Z1109 85),Z2055,Z3614⟩,⟨Z521,(R (R Z1366 u28 28) u59 59),Z2409,Z3945⟩,⟨(R Z697 u46 46),Z1580,(R u56 Z2814 56),(R Z697 u46 46)⟩⟩,⟨⟨Z139,(R Z930 u81 81),(R u101 Z1889 101),Z3378⟩,⟨Z404,(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),Z3680⟩,⟨Z548,Z1500,Z2429,Z4049⟩,⟨Z771,Z1600,(R u121 Z2940 121),Z771⟩⟩,⟨⟨Z177,Z979,(R u37 Z1969 37),Z3452⟩,⟨Z462,Z1222,(R u110 (R u101 Z2310 101) 110),Z3829⟩,⟨(R Z587 u44 44),Z1527,Z2541,(R (R Z4151 u60 60) u124 124)⟩,⟨Z788,(R Z1653 u92 92),(R u121 Z3144 121),Z788⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z814,Z1773,(R Z3258 u123 123)⟩,⟨Z288,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u56 Z2025 56),Z3566⟩,⟨(R u106 Z503 106),(R Z1313 u58 58),Z2385,Z3886⟩,⟨Z645,Z1559,(R u56 (R u52 Z2666 52) 56),Z645⟩⟩,⟨⟨(R u1 Z92 1),Z900,(R Z1814 u97 97),Z3321⟩,⟨(R Z349 u69 69),Z1129,(R u57 Z2076 57),Z3618⟩,⟨Z531,(R (R Z1390 u92 92) u123 123),Z2414,(R (R Z3958 u60 60) u124 124)⟩,⟨(R u110 Z715 110),Z1585,Z2851,(R u110 Z715 110)⟩⟩,⟨⟨Z152,Z941,Z1905,Z3412⟩,⟨(R u1 Z417 1),Z1182,(R Z2196 u59 59),Z3722⟩,⟨Z555,Z1506,Z2435,Z4070⟩,⟨Z775,Z1608,(R u121 Z2944 121),Z775⟩⟩,⟨⟨Z181,(R Z985 u81 81),Z1983,Z3467⟩,⟨Z473,Z1235,(R u110 Z2359 110),Z3854⟩,⟨(R (R Z591 u28 28) u44 44),Z1533,(R Z2592 u122 122),(R (R Z591 u28 28) u44 44)⟩,⟨Z792,(R Z1657 u92 92),(R (R Z3180 u58 58) u64 64),Z792⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z818,Z1785,(R Z3263 u123 123)⟩,⟨Z300,(R u21 Z1083 21),(R u56 Z2030 56),Z3574⟩,⟨Z512,(R (R Z1337 u92 92) u122 122),Z2389,Z3909⟩,⟨Z657,Z1563,(R u56 Z2768 56),Z657⟩⟩,⟨⟨(R u65 Z116 65),Z920,(R Z1840 u44 44),Z3327⟩,⟨Z372,(R u21 Z1141 21),(R u121 (R u106 Z2100 106) 121),Z3645⟩,⟨Z539,(R u21 Z1449 21),Z2418,Z3971⟩,⟨Z737,Z1589,(R u56 Z2869 56),Z737⟩⟩,⟨⟨Z159,Z956,(R u110 (R u101 Z1933 101) 110),Z3433⟩,⟨(R u65 Z440 65),Z1199,(R (R Z2220 u108 108) u123 123),Z3759⟩,⟨Z559,Z1513,(R (R Z2460 u44 44) u64 64),Z4106⟩,⟨Z779,(R (R Z1631 u28 28) u64 64),(R u57 Z3111 57),Z779⟩⟩,⟨⟨Z185,Z1018,(R u101 Z1988 101),Z3495⟩,⟨Z488,(R u57 Z1248 57),(R u110 (R u106 Z2366 106) 110),Z3873⟩,⟨(R Z613 u108 108),Z1540,(R (R Z2641 u116 116) u123 123),(R Z613 u108 108)⟩,⟨Z796,(R u106 Z1749 106),Z3193,Z796⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
