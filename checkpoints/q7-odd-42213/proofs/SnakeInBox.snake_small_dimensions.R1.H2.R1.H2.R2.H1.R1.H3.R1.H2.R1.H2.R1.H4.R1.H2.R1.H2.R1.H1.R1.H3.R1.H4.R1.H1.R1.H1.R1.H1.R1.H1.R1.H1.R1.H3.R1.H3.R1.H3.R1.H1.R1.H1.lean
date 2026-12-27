import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2753632 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 35736342732817) (lf 876611) (lf 35736342732817) (lf 35736342732817)) (lf 139100905906333) (lf 123709890928797)) (node (node (lf 11342520455) (lf 3391829) (lf 11342520455) (lf 11342520455)) (lf 26940786663461) (lf 14295867589) (lf 59930162274341)) (node (node (lf 15944596496389) (lf 3506559) (lf 15944596496389) (lf 15944596496389)) (lf 7449468943) (lf 15906480325) (lf 140203773452495)) (node (node (lf 101715631349909) (lf 14362001443) (lf 101715631349909) (lf 101715631349909)) (lf 170428463464486) (lf 12544200348022960848916) (lf 139104127525053))) (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 138552693194836) (lf 123708011454609) (lf 123708011454609)) (lf 8523341883) (lf 69825498701911)) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222821) (lf 14430101703) (lf 13208364209916567371846)) (node (node (lf 99516339626131) (lf 16644177936) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 14966989007) (lf 811091)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120764072) (lf 122609976533143) (lf 140203773386943))) (node (node (node (lf 1543577607) (lf 3522871) (lf 1543577607) (lf 1543577607)) (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047702576) (lf 140202833862863)) (node (node (lf 113261375774854) (lf 3457383) (lf 113261375774854) (lf 113261375774854)) (lf 1925293) (lf 13289160840) (lf 1007723)) (node (node (lf 1237015) (lf 10201423896) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 14027448465) (lf 16712130791)) (node (node (lf 103914654638229) (lf 13087703092) (lf 103914654638229) (lf 103914654638229)) (lf 35738222026781) (lf 14832853203) (lf 3416479))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 17047576702) (lf 1368103) (lf 1368103)) (lf 869299194036617376) (lf 123709890896033)) (node (node (lf 5570224147) (lf 3539315) (lf 5570224147) (lf 5570224147)) (lf 11879686309) (lf 1053962173398220994) (lf 15906480301)) (node (node (lf 117657945956498) (lf 126454307012636) (lf 117657945956498) (lf 117657945956498)) (lf 1387141674136125476) (lf 5704933395) (lf 8255135803)) (node (node (lf 10551960982613844508686) (lf 125357211287616) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (node (lf 53328528744465) (lf 2031811) (lf 53328528744465) (lf 53328528744465)) (lf 9298010295745849426076) (lf 139103053717709)) (node (node (lf 11342520453) (lf 3539285) (lf 11342520453) (lf 11342520453)) (lf 57727649128487) (lf 14295801989) (lf 13134568224772871192612)) (node (node (lf 46730922074117) (lf 9663963152) (lf 46730922074117) (lf 46730922074117)) (lf 11879702671) (lf 15906480269) (lf 16040960209)) (node (node (lf 720660063086346376) (lf 15301640227) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149972701069334) (lf 120960574963860) (lf 1139548160517701820))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 126458199326806) (lf 303139) (lf 303139)) (lf 1040447) (lf 8523620447)) (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 14430036103) (lf 13208364209366475784230)) (node (node (lf 99516339658901) (lf 10200834072) (lf 99516339658901) (lf 99516339658901)) (lf 11215841098488869093392) (lf 16040714439) (lf 2056439)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 1108007568553951382) (lf 1148555359906676926))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441187618913386528) (lf 1144037465621479630)) (node (node (lf 44533509398537) (lf 3342697) (lf 44533509398537) (lf 44533509398537)) (lf 1532067) (lf 745549) (lf 2056427)) (node (node (lf 5838675991) (lf 139648178307096) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 15101206733) (lf 16577781975)) (node (node (lf 8117288054694580748428) (lf 125356405981236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977645) (lf 14967070875) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 13745036271623) (lf 13745036271623)) (lf 6912548903) (lf 581699) (lf 1013431976714698912)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 11611185293) (lf 7315529805) (lf 1957999)) (node (node (lf 18143619768341) (lf 139648446742556) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 102157552558725185994768402) (lf 17114816731)) (node (node (lf 2214830097) (lf 16644571200) (lf 2214830097) (lf 2214830097)) (lf 103916399665309) (lf 68725718556701) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 106113677893785) (lf 17047249022) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 8265136760400524181660)) (node (node (lf 11342651529) (lf 3473751) (lf 11342651529) (lf 11342651529)) (lf 10920940892388331929636) (lf 125908377182341) (lf 129757741858980)) (node (node (lf 46732801187861) (lf 9664225296) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 6376005711) (lf 15973843120)) (node (node (lf 828750302635262088) (lf 1335403) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973658265) (lf 1761367) (lf 69826438225983))) (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 105565935583406) (lf 69825364418639)) (node (node (lf 5301739535) (lf 3375461) (lf 5301739535) (lf 5301739535)) (lf 828759099802173576) (lf 127008023044231) (lf 1108012517094375590)) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783057) (lf 8781650092566125265038) (lf 2056419)) (node (node (lf 51129505521685) (lf 126455112319016) (lf 51129505521685) (lf 51129505521685)) (lf 94905178124558541550665754) (lf 1794139) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 125906229469349) (lf 16644882534) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 1585320401457348688)) (node (node (lf 7674566190327676371080) (lf 3211631) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 1679555) (lf 68726792233005)) (node (node (lf 188435) (lf 98966515908636) (lf 188435) (lf 188435)) (lf 483379) (lf 14027432081) (lf 16712122552)) (node (node (lf 8117414157133615890572) (lf 16644472884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311917) (lf 53332555817045) (lf 3211529))) (node (node (node (lf 22541666164741) (lf 3293515) (lf 22541666164741) (lf 22541666164741)) (lf 96218610196615) (lf 1630403) (lf 6913040483)) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 5167947789) (lf 13503516619794991923246)) (node (node (lf 1261021641035644936) (lf 12080930868) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973625493) (lf 14698602707) (lf 2072701)) (node (node (lf 4362346521) (lf 14228676692) (lf 4362346521) (lf 4362346521)) (lf 106115557138589) (lf 123709890978005) (lf 3490073)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 126458065109076) (lf 123708011454621) (lf 123708011454621)) (lf 4362592303) (lf 53332690034775)) (node (node (lf 42333143965709) (lf 3490139) (lf 42333143965709) (lf 42333143965709)) (lf 97318121824421) (lf 56630151012359) (lf 1892455)) (node (node (lf 83418980840616371454885892) (lf 123154966773776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1450033) (lf 7449731143) (lf 15839396016)) (node (node (lf 6107144219) (lf 16912449571) (lf 6107144219) (lf 6107144219)) (lf 136902151184553) (lf 1540282755446259734) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 123710025195735)) (node (node (lf 113809185431687) (lf 3539301) (lf 113809185431687) (lf 113809185431687)) (lf 10994736881380318609442) (lf 14027382921) (lf 1925227)) (node (node (lf 117110136283269) (lf 117657945423896) (lf 117110136283269) (lf 117110136283269)) (lf 11879686313) (lf 1513262256791076940) (lf 1859763)) (node (node (lf 85837127663781805736280076) (lf 138549740404776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16845856923) (lf 8255168603) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 125906229436549) (lf 2031851) (lf 125906229436549) (lf 125906229436549)) (lf 106115288670369) (lf 1585320401457250336)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 1794255) (lf 15906676941)) (node (node (lf 5838659591) (lf 116558702215196) (lf 5838659591) (lf 5838659591)) (lf 12550824083) (lf 15101206673) (lf 8389615707)) (node (node (lf 6375858203) (lf 13087801408) (lf 6375858203) (lf 6375858203)) (lf 68723570810909) (lf 68725718605853) (lf 3293453))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (lf 1035923583082487970) (lf 55531042086981) (lf 1876069)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 14832771277) (lf 16040911023)) (node (node (lf 88520954929289) (lf 1335363) (lf 88520954929289) (lf 88520954929289)) (lf 828761849185206420) (lf 51132995510293) (lf 14020088513050138345532)) (node (node (lf 6510092321) (lf 15033983072) (lf 6510092321) (lf 6510092321)) (lf 139101174472861) (lf 121510733455517) (lf 3391773))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 1925187) (lf 53328528777233) (lf 53328528777233)) (lf 7084401006900703232156) (lf 139103322218701)) (node (node (lf 9731907717) (lf 3424597) (lf 9731907717) (lf 9731907717)) (lf 22542605918217) (lf 15369609413) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122137102) (lf 13758931085) (lf 140203773452463)) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (lf 170428463464470) (lf 1531274456545656852) (lf 139105000063196))) (node (node (node (lf 4630618117) (lf 3457327) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 139652204838996) (lf 864779649611399312) (lf 864779649611399312)) (lf 8523341883) (lf 6510338135)) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (lf 97318121808009) (lf 15503843527) (lf 13208364209916567371814)) (node (node (lf 117108525670547) (lf 138548129792016) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 16040730831) (lf 811059)) (node (node (lf 102265051635858) (lf 105564391079976) (lf 102265051635858) (lf 102265051635858)) (lf 1116998273120764056) (lf 135804653068439) (lf 1148555360443678942))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 1441187619047702560) (lf 140202699612375)) (node (node (lf 26939175854089) (lf 3506535) (lf 26939175854089) (lf 26939175854089)) (lf 1433763) (lf 13960265864) (lf 1941739)) (node (node (lf 1677910035) (lf 15771828248) (lf 1677910035) (lf 1677910035)) (lf 11879653521) (lf 15101206735) (lf 16712130775)) (node (node (lf 103914654638221) (lf 116560312827956) (lf 103914654638221) (lf 103914654638221)) (lf 68723839311931) (lf 16846135515) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 16913465468) (lf 3154452519) (lf 3154452519)) (lf 869298094524989600) (lf 123709958095056)) (node (node (lf 5570256915) (lf 3252619) (lf 5570256915) (lf 5570256915)) (lf 12685025453) (lf 1679437) (lf 139104127590605)) (node (node (lf 117657945956486) (lf 10469859356) (lf 117657945956486) (lf 117657945956486)) (lf 1387141674136125460) (lf 6107619411) (lf 17114833147)) (node (node (lf 10551960982613844475918) (lf 126456722931776) (lf 10551960982613844475918) (lf 10551960982613844475918)) (lf 106115557187765) (lf 68725987057693) (lf 3391763)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 16912449603) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 121510330736797)) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (lf 26940786647049) (lf 15369543813) (lf 13134568226422339960868)) (node (node (lf 46732801155093) (lf 10939924496) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 8707854109071898083468) (lf 16040960177)) (node (node (lf 828750302635278484) (lf 15302156388) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288703145) (lf 117112082825364) (lf 139104060407996))) (node (node (node (lf 78582687194285503361908741) (lf 3375413) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 319523) (lf 14362173526) (lf 319523) (lf 319523)) (lf 8523341871) (lf 69825364451415)) (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (lf 828759099802173604) (lf 15503777927) (lf 1108016365720846534)) (node (node (lf 117108525703317) (lf 10939990040) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681342992) (lf 16040845519) (lf 2023651)) (node (node (lf 33537051025429) (lf 117659019165736) (lf 33537051025429) (lf 33537051025429)) (lf 4094124083) (lf 1108003719927611542) (lf 1148553160883421374))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 99517413531813) (lf 139653278580836) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 1144036915530088654)) (node (node (lf 82209907356971112272592904) (lf 3178861) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1925307) (lf 745551) (lf 1941613)) (node (node (lf 1677910023) (lf 10469269532) (lf 1677910023) (lf 1677910023)) (lf 434227) (lf 1712333) (lf 2040054)) (node (node (lf 8117414157133615939732) (lf 126455917625396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 16846119067) (lf 3383707))) (node (node (node (lf 22541666164743) (lf 3195211) (lf 22541666164743) (lf 22541666164743)) (lf 56627600613383) (lf 680003) (lf 123709957996704)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 5436448781) (lf 69826438291535)) (node (node (lf 10330320810210796666888) (lf 11274616867) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996995749) (lf 14430150867) (lf 17114816699)) (node (node (lf 4362346525) (lf 138551351017536) (lf 4362346525) (lf 4362346525)) (lf 139100906021045) (lf 68725718491165) (lf 3408153)))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 117661971955796) (lf 123705863938201) (lf 123705863938201)) (lf 4362592303) (lf 9298167940976811278492)) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940888539839889416) (lf 8412670172895966150788) (lf 125909249589412)) (node (node (lf 46732801122309) (lf 13087408144) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 7449747535) (lf 130857723101360)) (node (node (lf 1269787) (lf 1925283) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 1540282755446358086) (lf 1720444884832075870))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (lf 139650863194298) (lf 6376054863)) (node (node (lf 5301723143) (lf 3391845) (lf 5301723143) (lf 5301723143)) (lf 828759099802157192) (lf 8486466157489704943750) (lf 1108016365720617126)) (node (node (lf 99516339626117) (lf 10201096216) (lf 99516339626117) (lf 99516339626117)) (lf 12953460911) (lf 1712209) (lf 2056403)) (node (node (lf 51131384602653) (lf 11275165736) (lf 51131384602653) (lf 51131384602653)) (lf 12819341499) (lf 6376104027) (lf 3195139))) (node (node (node (lf 79187223900077411688054791) (lf 3506497) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 125905424130181) (lf 138553901154406) (lf 125905424130181) (lf 125905424130181)) (lf 106115557171377) (lf 12986944728738600452128)) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 1794253) (lf 13429720636300764741676)) (node (node (lf 5838659603) (lf 105563585773596) (lf 5838659603) (lf 5838659603)) (lf 417811) (lf 1843409) (lf 2039992)) (node (node (lf 6375858209) (lf 138550545711156) (lf 6375858209) (lf 6375858209)) (lf 68723839311901) (lf 68725987057755) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 1728707) (lf 106993846205060452603936802)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 7315628109) (lf 13503584176538449985582)) (node (node (lf 1261025489527685128) (lf 12885426211) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103915996881045) (lf 14430134419) (lf 1711436586065690716)) (node (node (lf 6509830169) (lf 14362001475) (lf 6509830169) (lf 6509830169)) (lf 139101174472885) (lf 139103322218715) (lf 3522841)))) (node (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 14227955796) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956079) (lf 69825498701915)) (node (node (lf 9887797121270329483268) (lf 3178845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 101716168335525) (lf 56630687883271) (lf 57731273482279)) (node (node (lf 86321931657363) (lf 125353990062096) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622121) (lf 7449862223) (lf 1007715)) (node (node (lf 6107127827) (lf 16912769148) (lf 6107127827) (lf 6107127827)) (lf 136902151184537) (lf 12617996332616565440534) (lf 1720444884026638398))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260897) (lf 140202833862875)) (node (node (lf 113811198713999) (lf 3359079) (lf 113811198713999) (lf 113811198713999)) (lf 1433773) (lf 13960265924) (lf 893035)) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460909) (lf 1513254010252525584) (lf 1728691)) (node (node (lf 85837127663781805736230924) (lf 139649252048936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 6376087579) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 869299194305118384) (lf 1585320401323032608)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 1925327) (lf 15906676909)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 1728595) (lf 8389615675)) (node (node (lf 6375858199) (lf 116561118134336) (lf 6375858199) (lf 6375858199)) (lf 68723570745373) (lf 53332555767885) (lf 3326221))) (node (node (node (lf 9731907719) (lf 3342673) (lf 9731907719) (lf 9731907719)) (lf 1035920284480454790) (lf 55531042021381) (lf 59930430972003)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 15906513101) (lf 17114718415)) (node (node (lf 101715631349911) (lf 1597603) (lf 101715631349911) (lf 101715631349911)) (lf 846776247694688404) (lf 1531274456545771588) (lf 1711436585126035516)) (node (node (lf 18143888220177) (lf 15302418532) (lf 18143888220177) (lf 18143888220177)) (lf 103915996946589) (lf 139103053766813) (lf 3440925))))) (node (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 1597547) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 123709890863261)) (node (node (lf 92919001325701) (lf 3473749) (lf 92919001325701) (lf 92919001325701)) (lf 57727112241189) (lf 13758931077) (lf 13134568226422340206628)) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 15906611405) (lf 140203773255855)) (node (node (lf 101715631349897) (lf 15033172003) (lf 101715631349897) (lf 101715631349897)) (lf 170427658059798) (lf 121510330671253) (lf 139105000063164))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837687255184) (lf 123159664394326) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 516143) (lf 69825498701903)) (node (node (lf 95118293049477) (lf 3440993) (lf 95118293049477) (lf 95118293049477)) (lf 101716168319113) (lf 13893165191) (lf 13208337187768711561254)) (node (node (lf 117110136283283) (lf 139647641436176) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605713) (lf 14027448463) (lf 679987)) (node (node (lf 119859250954395) (lf 11274838056) (lf 119859250954395) (lf 119859250954395)) (lf 1116994424494424216) (lf 1108007568553951430) (lf 1148555360443678910))) (node (node (node (lf 4764803079) (lf 3178813) (lf 4764803079) (lf 4764803079)) (node (lf 55528894341157) (lf 15772450916) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238779502624) (lf 140202699579599)) (node (node (lf 44531361898505) (lf 3539303) (lf 44531361898505) (lf 44531361898505)) (lf 1532079) (lf 13960249480) (lf 1958123)) (node (node (lf 47830433718291) (lf 16644243480) (lf 47830433718291) (lf 47830433718291)) (lf 12953460881) (lf 123709085573265) (lf 17114783975)) (node (node (lf 121508719763613) (lf 117659824472116) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860085) (lf 14832853147) (lf 3457285))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628003282983) (lf 17047683198) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 1013431976714698912)) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906250925) (lf 5436448837) (lf 139104127590573)) (node (node (lf 117657878806662) (lf 16644276252) (lf 117657878806662) (lf 117657878806662)) (lf 1387137825643986964) (lf 5839151123) (lf 16980599003)) (node (node (lf 1318945) (lf 12885778496) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 68725718556749) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3375401) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 16913031292) (lf 53330676293649) (lf 53330676293649)) (lf 4362592315) (lf 139103053717661)) (node (node (lf 10268844169) (lf 3408215) (lf 10268844169) (lf 10268844169)) (lf 57727649128457) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 29139004465157) (lf 98965710602256) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 1695823) (lf 16040730801)) (node (node (lf 828746454143238280) (lf 15435874339) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703129) (lf 990909030104334484) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 15772336214) (lf 417827) (lf 417827)) (lf 140200686117051) (lf 6376087639)) (node (node (lf 1140973575) (lf 3309923) (lf 1140973575) (lf 1140973575)) (lf 792726454291169416) (lf 127008023109831) (lf 1108016365720846502)) (node (node (lf 99516071190661) (lf 92369177608216) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 14966972559) (lf 2023635)) (node (node (lf 51129237069845) (lf 123156577386536) (lf 51129237069845) (lf 51129237069845)) (lf 4094124059) (lf 1108007568553853078) (lf 9408965512754617893054))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 125905692598437) (lf 15435915366) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389105) (lf 1843297)) (node (node (lf 97317584773257) (lf 3309933) (lf 97317584773257) (lf 97317584773257)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 47830433718279) (lf 10940022812) (lf 47830433718279) (lf 47830433718279)) (lf 3959857203) (lf 15101206733) (lf 16712122552)) (node (node (lf 8117414157133615939724) (lf 12080472116) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311925) (lf 9224371956933029675162) (lf 3490055))) (node (node (node (lf 13745036271621) (lf 3244363) (lf 13745036271621) (lf 13745036271621)) (lf 6912598055) (lf 811075) (lf 123709823778976)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 6241755205) (lf 69826438291503)) (node (node (lf 10330320810210796666888) (lf 11275624488) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916265447589) (lf 14698586323) (lf 16846119099)) (node (node (lf 6509830173) (lf 139650862661696) (lf 6509830173) (lf 6509830173)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3424537)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 532543) (lf 9298154428528259072156)) (node (node (lf 15944059559941) (lf 3539287) (lf 15944059559941) (lf 15944059559941)) (lf 10920940892388331929608) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 116557896908816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452239) (lf 5436465167) (lf 130857723101360)) (node (node (lf 1946378259) (lf 2031651) (lf 1946378259) (lf 1946378259)) (lf 136901614280857) (lf 1540282755446358038) (lf 1720444884832075838))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 139650863194286) (lf 8523604055)) (node (node (lf 9961593105863934074886) (lf 3424613) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 385069) (lf 14027382981) (lf 57731273498665)) (node (node (lf 117108525670533) (lf 13087473688) (lf 117108525670533) (lf 117108525670533)) (lf 11879702673) (lf 53331750412305) (lf 2056371)) (node (node (lf 51131384569877) (lf 15771959336) (lf 51131384569877) (lf 51131384569877)) (lf 12685107355) (lf 6241869851) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 139653412798566) (lf 99517413499013) (lf 99517413499013)) (lf 106115557171361) (lf 1585320401457348640)) (node (node (lf 7674638256168252850316) (lf 3309935) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 1925325) (lf 13429788191944845393964)) (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 12550840499) (lf 15101206673) (lf 2056315)) (node (node (lf 4228079639) (lf 139650057355316) (lf 4228079639) (lf 4228079639)) (lf 33538661785629) (lf 53332555816989) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3178833) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127004935774343) (lf 1859779) (lf 15504023779)) (node (node (lf 15944596496403) (lf 3506557) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 7315496973) (lf 17114718439)) (node (node (lf 1261025489527668744) (lf 12886237248) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846777897163571364) (lf 14698569875) (lf 1711436586065690684)) (node (node (lf 4362346513) (lf 14362894422) (lf 4362346513) (lf 4362346513)) (lf 106115557073053) (lf 123709890977949) (lf 3244315)))) (node (node (node (node (lf 1409359877) (lf 3260715) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 15772319828) (lf 123705863905425) (lf 123705863905425)) (lf 8523358271) (lf 6510338139)) (node (node (lf 9887797121271134789636) (lf 3277149) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 92919941079177) (lf 12027664488512300269574) (lf 57731273252903)) (node (node (lf 99516071190675) (lf 126453501706256) (lf 99516071190675) (lf 99516071190675)) (lf 26941189333009) (lf 7449731087) (lf 1007699)) (node (node (lf 10404369013426366930962) (lf 17046683683) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614182553) (lf 122609976631447) (lf 14093884496544365527102))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 16644833376) (lf 55528357437477) (lf 55528357437477)) (lf 35738221944865) (lf 123710025162959)) (node (node (lf 113259362508934) (lf 3408231) (lf 113259362508934) (lf 113259362508934)) (lf 1417379) (lf 114362498449544) (lf 909419)) (node (node (lf 7822122132367603810436) (lf 125354526933016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686289) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 88521223397525) (lf 105565196386356) (lf 88521223397525) (lf 88521223397525)) (lf 1548349) (lf 104576584825608357357961242) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 869299194305118368) (lf 123710025212065)) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (lf 7315365933) (lf 1794243) (lf 16980484301)) (node (node (lf 118207768879239) (lf 123155772080156) (lf 118207768879239) (lf 118207768879239)) (lf 33538661720085) (lf 5839167571) (lf 8523833435)) (node (node (lf 10551816850932691550222) (lf 117660629778496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 95507501207548606221221916) (lf 68725987057749) (lf 3293455))) (node (node (node (lf 92919001325703) (lf 3277139) (lf 92919001325703) (lf 92919001325703)) (lf 1035923583015338118) (lf 11953868503918561476612) (lf 59930162520101)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 14027432077) (lf 17114718383)) (node (node (lf 101715094462601) (lf 14227767331) (lf 101715094462601) (lf 101715094462601)) (lf 846777897163456660) (lf 1531274456545771540) (lf 139105067180253)) (node (node (lf 35736342732825) (lf 15435874371) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971885) (lf 123709890928845) (lf 3490077))))) (node (node (node (node (node (lf 1204357) (lf 3522847) (lf 1204357) (lf 1204357)) (node (lf 35736342700049) (lf 2031683) (lf 35736342700049) (lf 35736342700049)) (lf 9298023808194401632412) (lf 139103322218653)) (node (node (lf 10268778629) (lf 3490133) (lf 10268778629) (lf 10268778629)) (lf 26940786663433) (lf 15369674949) (lf 13134550210374361710628)) (node (node (lf 29138736029701) (lf 85771570872336) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 6789122479188201341064) (lf 15033720928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463366166) (lf 120960574963908) (lf 139104999932092))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453062800) (lf 125358687682646) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 8523341871) (lf 6510338127)) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (lf 101716705222793) (lf 15503909063) (lf 13208364209916567142438)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 35737416572945) (lf 14966972615) (lf 1666398938913718322)) (node (node (lf 119859250946194) (lf 13087604776) (lf 119859250946194) (lf 119859250946194)) (lf 1116998273120665752) (lf 999917328870719638) (lf 1148555360443547838))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 55528894275589) (lf 16644866148) (lf 55528894275589) (lf 55528894275589)) (lf 1441187619047604256) (lf 1008928926708973774)) (node (node (lf 26939175837705) (lf 3309929) (lf 26939175837705) (lf 26939175837705)) (lf 1925295) (lf 647245) (lf 1925347)) (node (node (lf 204823) (lf 138548666662936) (lf 204823) (lf 204823)) (lf 7084346957107568115856) (lf 14027448465) (lf 17114783959)) (node (node (lf 6936696433977169445004) (lf 123157382692916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860061) (lf 14967070931) (lf 3514795))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 2751782919) (lf 139654889193596) (lf 2751782919) (lf 2751782919)) (lf 565315) (lf 123709958095008)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 138548935098396) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 6107586579) (lf 16980598971)) (node (node (lf 2214830105) (lf 15772155968) (lf 2214830105) (lf 2214830105)) (lf 139101174472891) (lf 51132995575837) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3408169) (lf 1335431) (lf 1335431)) (node (lf 88521223381137) (lf 17046683715) (lf 88521223381137) (lf 88521223381137)) (lf 4362592315) (lf 139103053652125)) (node (node (lf 11342585993) (lf 3424599) (lf 11342585993) (lf 11342585993)) (lf 10920688686960707141640) (lf 125907840311429) (lf 129757741859012)) (node (node (lf 46731190509573) (lf 105562780467216) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 5436465223) (lf 15973843152)) (node (node (lf 828750302635278472) (lf 15436374118) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184565) (lf 120960574849172) (lf 69827243532351))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 811043) (lf 16644751446) (lf 811043) (lf 811043)) (lf 140200686117039) (lf 8523604059)) (node (node (lf 3154255887) (lf 3342691) (lf 3154255887) (lf 3154255887)) (lf 828755251310133384) (lf 118211393151111) (lf 1071983720075411622)) (node (node (lf 117108257235077) (lf 98966247473176) (lf 117108257235077) (lf 117108257235077)) (lf 11879702697) (lf 16040714383) (lf 2023603)) (node (node (lf 51131384569883) (lf 125355600674856) (lf 51131384569883) (lf 51131384569883)) (lf 8254890043) (lf 9076798001593970114710) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 99517145063557) (lf 15772467302) (lf 99517145063557) (lf 99517145063557)) (lf 106115691389089) (lf 53332690051105)) (node (node (lf 6493974569610265067656) (lf 3342701) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 1695949) (lf 68726792429613)) (node (node (lf 5838675991) (lf 92369446043676) (lf 5838675991) (lf 5838675991)) (lf 3557187603) (lf 123709085556881) (lf 16712122552)) (node (node (lf 8117414155484147122316) (lf 15772057652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738221912093) (lf 1810525) (lf 3178761))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 22541129293829) (lf 22541129293829)) (lf 6912532487) (lf 1614019) (lf 1859683)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 15906218125) (lf 7315497029) (lf 69826438094895)) (node (node (lf 1261025489527685140) (lf 12080021539) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103916265447573) (lf 14295916691) (lf 9372081034554964132026)) (node (node (lf 2214797329) (lf 14227767363) (lf 2214797329) (lf 2214797329)) (lf 106115557138605) (lf 105181121517887267174711324) (lf 3473689)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 8523358271) (lf 1826911)) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331913224) (lf 56630687948871) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 117657408552976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715618958) (lf 6375989319) (lf 15973613744)) (node (node (lf 3959660571) (lf 2031779) (lf 3959660571) (lf 3959660571)) (lf 106115288604825) (lf 1540278906820018198) (lf 1720444884831944766))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 1859747) (lf 126458870415456) (lf 1859747) (lf 1859747)) (lf 139650796044462) (lf 8523604047)) (node (node (lf 96216999387271) (lf 3457381) (lf 96216999387271) (lf 96216999387271)) (lf 876591) (lf 13356277897) (lf 197919140266024)) (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 53331750395921) (lf 1859795)) (node (node (lf 85837127663781805736280084) (lf 16644374568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824091) (lf 6376087635) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 2031723) (lf 125906229502117) (lf 125906229502117)) (lf 106115557105825) (lf 12986944728738600452128)) (node (node (lf 7674638256168252850312) (lf 3342703) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 1695939) (lf 16980484325)) (node (node (lf 712727) (lf 13087506460) (lf 712727) (lf 712727)) (lf 12148170899) (lf 1712273) (lf 8523849851)) (node (node (lf 6375563287) (lf 12885450816) (lf 6375563287) (lf 6375563287)) (lf 68723570810925) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 783718705347707014) (lf 1613893) (lf 8634112179769926238370)) (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 3288719375) (lf 14027432133) (lf 16040911055)) (node (node (lf 88520954929301) (lf 548899) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 1744981) (lf 1711436586065559612)) (node (node (lf 6509830161) (lf 15033172035) (lf 6509830161) (lf 6509830161)) (lf 139101174472877) (lf 139103053766869) (lf 3326235)))) (node (node (node (node (lf 2483101701) (lf 3309867) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 16644735060) (lf 123708011454617) (lf 123708011454617)) (lf 516155) (lf 53332690001999)) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222823) (lf 12027736546106338197510) (lf 61029808136231)) (node (node (lf 117108257235091) (lf 15771762704) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622097) (lf 14027448519) (lf 1007667)) (node (node (lf 102814874558611) (lf 17046986878) (lf 102814874558611) (lf 102814874558611)) (lf 864792845361676440) (lf 135804653068487) (lf 140204578824415))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 29139809902597) (lf 138553498501216) (lf 29139809902597) (lf 29139809902597)) (lf 11806208975238779502624) (lf 140202833862871)) (node (node (lf 113261375783055) (lf 3424615) (lf 113261375783055) (lf 113261375783055)) (lf 1532077) (lf 114362498449544) (lf 876643)) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751733905) (lf 1712335) (lf 17114800375)) (node (node (lf 103914654638235) (lf 12080144436) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 14967087323) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 17046683755) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 869299194305052832) (lf 123710025113761)) (node (node (lf 5570207763) (lf 3506547) (lf 5570207763) (lf 5570207763)) (lf 7315234829) (lf 1925339) (lf 16980484269)) (node (node (lf 83573018345606) (lf 125354795368476) (lf 83573018345606) (lf 83573018345606)) (lf 11363464594523139899412) (lf 6107603027) (lf 8523833403)) (node (node (lf 10551960982613844508694) (lf 123158187999296) (lf 10551960982613844508694) (lf 10551960982613844508694)) (lf 95509714830349899919622172) (lf 53332555767837) (lf 3457297))) (node (node (node (lf 10268778631) (lf 3375445) (lf 10268778631) (lf 10268778631)) (lf 1384489) (lf 11953940561512599404548) (lf 57731139018789)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 14832738501) (lf 16040714415)) (node (node (lf 88520954912905) (lf 14228414548) (lf 88520954912905) (lf 88520954912905)) (lf 4228177943) (lf 1531270608053633044) (lf 139105067049149)) (node (node (lf 53328528777241) (lf 15436636262) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 139103322218709) (lf 3522845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29a60f584150885 0x29ae24b861f0b25 0x29b63f688e51149 0x93c1be4a6f8caa) (w 0x1d5c3cb4a718266 0x165253ac42914e7 0x1c742bd4a778aba 0x10bc1664a798ee6)) (q (w 0x1c743cb4a7b885a 0x29fe47788b294fb 0x1fa43e5888b0b31 0x1662541c1731503) (w 0x42c1b14a858c46 0xe341bb4a878696 0x19142d24a8987e2 0x23ec4454a8b8e8e))) (q (q (w 0x2a3e47d8836951b 0x5bc1c18a918fd2 0x2a560858a938696 0x23b254bc62914e9) (w 0x2a6e4518a9991de 0x2a7628184ff039d 0x2a7e03580710005 0xae421382630701)) (q (w 0x1edc404881b0492 0xc3d787b50f62 0x1cbc39c86ac9013 0x2a8e0a7816e9543) (w 0x138405480b901a5 0x1cb439987a2954b 0x6f407481a2954f 0x7441da81a6837b)))) (q (q (q (w 0x2a343f44aa98392 0x1e5c38f83829557 0x1f1c47f883f155b 0x2abe44788930f86) (w 0x1622558c7250b29 0x2ad63c18ab38e66 0x2ade0ab834b0705 0x15f255cc7630f05)) (q (w 0x1d1c2d44abb8aba 0x2afe47d88f8957b 0x1ddc3cb8ac191d6 0x1652561c7570c6a) (w 0x15740ab8635155e 0x169c39685ac958b 0x16b631e84a10b4f 0x4e4563c4890b15))) (q (q (w 0xd8a565c7331593 0x5245424acd8206 0x2b3e186827c950b 0x2b464f4839d1345) (w 0x2b4e4e986d71391 0x2b5651086d7142d 0x1e0a56bc3930ea1 0x19c43504ad98e52)) (q (w 0x1fe647787f88d43 0x162256dc7630f0d 0x23ec43f4add8262 0x23943fd4adf9116) (w 0xd7e1af81bb105e 0x2b42570c8ef1099 0xe643a94ae38736 0x2b9e474886a95cb))))) (q (q (q (q (w 0x2b445718397136d 0x2b8e2a9866295a3 0x2282574c3f315b5 0x2bb647c8aeb91f6) (w 0x236c3934aef8cb2 0xe544db48db8f96 0x1d043a54af18722 0x2bd6472882e95e7)) (q (w 0x19257bc3930ea5 0x236444840658952 0x20aa57dc8c115f3 0x23bc4404afd951e) (w 0x222a580c8a315ff 0x2c0e2c98aeb95d6 0x214c453c8a9114d 0x2c1e570882c960b))) (q (q (w 0x228c32b4b09887e 0x2c3625385aa9617 0x24b449883991289 0x23944414b0f95a2) (w 0x2c4e38e87929623 0x161a58ac8f50eed 0xe744e84b178902 0x1e1258ccaf11342)) (q (w 0x12a42d34b1b8ec6 0x2c7e20b8796963b 0x130a590c8fb1095 0x2a3c4254b238aa6) (w 0x213c57a8368964b 0x16d43294b27887e 0x1cbc1bb4b298b76 0x2cb619b82cc9657)))) (q (q (q (w 0x118a597c4810b1d 0x20dc1c04b318682 0x2cd62a9866c9667 0x28ca59bc34b06c9) (w 0x268259cc73f0e86 0x287a59dc9a90262 0x1e2a59ec9d10262 0x1cd43c24b3f8dae)) (q (w 0x1ff63e387fc9683 0x133440f889f10e1 0x1bf41664b438572 0x2d1e3a1874e968b) (w 0x4945a4c35706ed 0x2d361a0845a9697 0x1c425a7c4a9002d 0x1e1a5a8c6d70dfa))) (q (q (w 0x1efc4104b5387e6 0x29f42c048218572 0x2d5e2b5858896ab 0x1a1a5acca7d0b25) (w 0xffc3c34b5b8e46 0x2d7e3b382cc96bb 0x29d25b0c40b088d 0x16225b1c65715da)) (q (w 0x13dc2614b658c1a 0xb841664b678982 0x2dae477882c96d3 0x28264cb8a09002d) (w 0x183c5b6c6dd0f15 0x2dc6454883296df 0x2dd61b28b73910e 0x23644424b778afe)))))) (q (q (q (q (q (w 0x1a1c2bf8b79916e 0x182c091858e96f7 0x1d8c5ae4b7d8902 0x4dc1ff837696ff) (w 0x2c8659088f89703 0x1d325c1c8a9110d 0x11c45a74b858e7e 0x2e1e1a082b2969f)) (q (w 0x2e26109821113bd 0x2e2e1188233055d 0x2c725c6c6cb0f15 0x23ec45d4b8f8c72) (w 0x2e463ae87969177 0x198a5c9c6d70e1d 0x1c942bf4b958c06 0x207e40f82b8972f))) (q (q (w 0x2d725ccc5ff15b5 0x14a43834b9b8c0e 0x2e7e280870e973b 0x149c2df84ff09c1) (w 0x17325d0c66b0cda 0xaca0d0c5750342 0x1e1a5d1c3370496 0x2e9e3a58ba58e52)) (q (w 0x29f42ca4ba98c0e 0x84409481909757 0x2ebe2f181ba975b 0x118a5d8c3410561) (w 0x110a5d9c21107f2 0x20dc1c24bb5964a 0x2bd44784bb78f96 0xf643bb83631773)))) (q (q (q (w 0x1dda5ddc1030bc6 0x178c3bb4bbd9772 0x2f062e1873c977f 0xd8a5e1c60b165d) (w 0x2340c44bc5960e 0xc640f28448978f 0xe0454788ea9793 0x2f2e3ab84170eee)) (q (w 0x110a5e6c4170701 0x2ed41c04bcf9096 0x2b844764bd1882e 0x203a5e9c44315c3) (w 0x6425eac82d11de 0x23944274bd7824e 0x1f2444a4bd99022 0x1a4a5edc8410b36))) (q (q (w 0x1db439e4bdd890e 0x1ddc3e488f68edb 0x2f862a584c497bf 0x1c941b14be38902) (w 0x2f9e0fc865497cb 0x1bc42668ae711a1 0x23fc4498b5895cf 0x20ec41f87c30f8e)) (q (w 0x2d6620b86210702 0x23fc5f4c8e5111d 0x1c9458f859317d7 0x2d663108b590e3e) (w 0x7e45f6c41d088d 0x2fc63b187a297df 0x20ee47f88e51075 0x1ed25f9c7970702))))) (q (q (q (q (w 0xc40d8bf591c6 0x2fe61fe82cc97ef 0x2fe2408c8e51021 0x10745394bf987d6) (w 0xc5fa886c97f7 0x23b43bb4bf5899a 0x2a6c3bb4bfd8f82 0x30061a5836097ff)) (q (w 0x21b2601c8ed0ee9 0x18842c94c0591c6 0x30261a58380980f 0x302e1f684010599) (w 0x1e5a606c2410d0d 0x1efc3de4c0f95da 0x1efe1ab80f08f7b 0x22cc2bd87210d05))) (q (q (w 0x2a5a459c7c11102 0x23e647587cb11f2 0x18c608c23304ed 0x305654688ea9827) (w 0x20fc60bc8a91125 0x2d2260dc5931833 0x1d543cb4b498242 0x1ddc21d8a72983b)) (q (w 0x228447588ff0caa 0x222c44787cb0f86 0x17743ab855d0b26 0x222e20b8c088877) (w 0x1cf2447c41717e5 0x4442be4c1f8eca 0x1b2c3874c218bbe 0x30963ab87769847)))) (q (q (q (w 0x18a4613c42917e5 0x2a6c32d4c298eae 0x308e2998c229857 0x110a616c8eb0eed) (w 0x1952617c655160a 0x20fc1c34b039606 0x30ce392857a9863 0x1dda61ac3bd08bd)) (q (w 0x2c1c2214c3797a6 0x195261dc3631873 0xb943874bff97fe 0x2bac32a4c3d8e2e) (w 0x310660c8598987f 0x310e3878c3d0dcd 0x3116182829f04ed 0x1dd2623c76b0599))) (q (q (w 0xf342248c4995c2 0x313660c83849897 0x73a601c7c11805 0x1f243f94c4f81e6) (w 0x31461a58c288fe7 0x314e119830504ed 0x23c262ac10512a1 0x1dcc2c18c579622)) (q (w 0x1a4434986cb08ee 0x316e38e857c98b3 0x23c44438c5d8eee 0x20bc41987c30f8e) (w 0x1edc3da80028f8f 0x221e3e58b32905f 0x1c943e188830af9 0x1f1c3bb836311e2))))))) (q (q (q (q (q (q (w 0x317e392857c9667 0x1c4438b84fb0dcd 0x318e314865498c3 0x5ca632c3bd0eed) (w 0x30cc1c04c6780e6 0x1f2c3e188371106 0x1db23e1c8eb11e2 0xf3459947cb8ae2)) (q (w 0x208446b48378216 0x30ce27787729107 0x2052634c0f30b05 0x1f2442048158f92) (w 0x2cde0858b369083 0xae23e4c7c91069 0x1b2c3b9483597ee 0x1f1e3e3836297ef))) (q (q (w 0xf340858c6b8e3e 0x206c15c4837906e 0x31b639183809037 0x1dcc637cc570af9) (w 0x15f438e877298e3 0x1a0a639c87f11d6 0x21b42664c758e36 0x31de1f182cc90db)) (q (w 0xfee1fd83e90599 0x15ec63cc71d0eed 0x31ee3e0888111da 0x1faa63ec6d70d21) (w 0x203a63fc82d11de 0xb9c1bb4c8194fe 0x321608583649907 0x321e0a384291529)))) (q (q (q (w 0x42c62a4c8983fe 0x322e38f8b1e98ab 0x742646c1f3190d 0x213c2234c8f813e) (w 0x324e536865a9923 0x1ed63db87b5153d 0x15fa3dbc6e50d21 0x51c1c34a9f88ee)) (q (w 0x325e5488174992b 0x254a64cc7410e99 0x1e5a64dc20b03fe 0x2a440b94c9d8e3e) (w 0x328657f87ea993f 0x1ebe3d887af0005 0x15f23d8c4291929 0x20aa440c7c11102))) (q (q (w 0x23644094ca3951a 0x165a652c7ef1027 0x15740a78aa31556 0x32a62ef8654994f) (w 0x165a655c1ff0ca9 0x53c1a58cad989a 0x32c60f98aa2995f 0x311a21dc6210875)) (q (w 0x32840b74c478d92 0x15f265ac57d1967 0x11dc2bd4cb79942 0x32ee0a581729973) (w 0x213c3f6c8e50fd9 0x32fe20a8386997b 0x33063108c3f180d 0xa3a661c55d1969))))) (q (q (q (q (w 0x1d8c3d24cc58472 0x31161198c44998f 0x33260ba8c7f06c9 0x5ca665c34b0709) (w 0x173c2c44ccd80ce 0x12443494ccf81e6 0x334e392859699a3 0x30da5efcbdf10a9)) (q (w 0x5d266ac757082e 0x2ed46044cd7820e 0x336e38f877699b3 0x20b44768cdd86c6) (w 0x2dc41b147c18f82 0x12442c748ed8fe2 0x26ac31089ba96e3 0x23d44198cdc99bf))) (q (q (w 0x33862148ac499bb 0x1d4a5e2c1111789 0x4443e34ce3873a 0x105460447c787b2) (w 0x30e661c836099cb 0x339e1ec81ed17fd 0xede1dc83b70e79 0x6421dcc3b50809)) (q (w 0x33a61ce84058122 0x165a675c3270891 0x30642cb4ced911a 0x1d42678c38919df) (w 0xd246144cf3872a 0x31de1f78c7699eb 0x1dca67bc2e7080d 0x2bf41b147c38f86)))) (q (q (q (w 0x111c592838699f3 0x33f6548816e99f7 0x20b4477883919c9 0x33fe23b858e905b) (w 0x329a680c60112d1 0xa42681c10503fa 0x15ac2c54d05902a 0xf4c0fe84489a0f)) (q (w 0x1f1e2f487c69a13 0x1a12685c635163d 0xe6c3a84d0d8e46 0x1c5c27d87109a1f) (w 0x327e64f8c949a23 0xcc463b4d13828e 0x4f268ac46108ba 0xb841ba4d1781ce))) (q (q (w 0x346617287850e6a 0x15f268dc33308c1 0x6645a14d1d8bd2 0x239447f4d1f832e) (w 0x348e31e85a49a43 0x34962b886390b49 0xdf2693c5730b55 0x2992694c46305c2)) (q (w 0x2b7c2be4d2b8c6a 0xfd41664d2d94ee 0x1fcc0b643e587ca 0x34c619d84629a5f) (w 0x1dda0b6ccb702d9 0x31be3ab85e918de 0xafc1aa825d06e9 0x34ce10c8462996f)))))) (q (q (q (q (q (w 0x34d637586ed1685 0x131269bc7210d49 0x1640c74d398aa6 0x34f631a8a749a77) (w 0x1c8c45488c30d49 0x224e2cb8cf11126 0x19b2678c3ef1a61 0x34fe3018d318a92)) (q (w 0x1a0a45ac8e51169 0x1b2c3c24b7996f2 0x348669088be9a83 0x19aa6a1c8d91181) (w 0x18f43354d458a86 0x17d43334d478a86 0x21c5eb4d498c72 0x35360578d1e9a97))) (q (q (w 0x65405680af1069 0x7a40ef81e3032e 0x354643f857a9a9f 0x354e518863514cd) (w 0x22da6aacb730b01 0xecc67b48b791b2 0xdf267bc37906ee 0x34dc2cb4d578252)) (q (w 0x356624a86a49a6f 0xdf26adcbeb14ed 0x9da6aec02d005e 0x1e1213bc30d00be) (w 0xc1c5b44d5f8dae 0x18d46ad8d3c96d3 0x16c3584d3d82ae 0xdf41aa8b689ac3)))) (q (q (q (w 0x162a6b1c46306ee 0x23f43ca4d658262 0x346e53d8d1a9acf 0x1e8a6b4c73906e9) (w 0x1ce41bc4d6b8dea 0x35be2b58d649adb 0x1c5a6b8c30b0f49 0x14240544d738aa6)) (q (w 0x1ef63de80029aeb 0x6dc0dd80971a3d 0x9a45284d7783d2 0x35ee3a286ac9af3) (w 0x35da6bec6390b4d 0x2c40578d1f07b6 0x1fec40181e303be 0x1d24358480383d2))) (q (q (w 0x10745614d778cea 0x35fe33886a29587 0x2af2641cc8306f1 0x140b24d818c7e) (w 0x305c2cd4d83800e 0x17a45614d859202 0x215c42a4ac387a6 0x361e2ac80d890ab)) (q (w 0x18d46858beb0b29 0x1e926c4c75717d7 0x2be453b4d8b988e 0x121c12e48c19182) (w 0x58257cc3790b16 0x22fa0b0c163001a 0x17fc2c4416391ca 0x239630b8666917f))))) (q (q (q (q (w 0x36361fb83e70599 0x10226c7c1111a39 0x1aaa204c2bb058a 0x15746964d918cea) (w 0x364e018858a9a5b 0x1e52403c857100d 0x12ac5914d958eae 0x36663ab8d0a9b2f)) (q (w 0x1eac3d386fd188d 0x1334602885a9b37 0x1b0c3c24c0588fe 0x11741bb8d630e6a) (w 0x1ca43d54d6387e6 0xd5c0b247a98f52 0xcc174825c8f57 0x9de119827685d3))) (q (q (w 0x9ea174c23105d1 0x8cc13c427b8466 0x1dbe364876e84f3 0x12ca383c6c50e0d) (w 0x11d433b44b388e2 0x124e23784928cef 0x1b9a13ec23304f9 0x8c412e46e78d86)) (q (w 0x96e118825a84bb 0x2b3a12fc23104bd 0x1b145ce4acf8466 0x36763a1874a973b) (w 0x2a225b4c23116d1 0x1aec36a4a898252 0x1b4e35d86d28dab 0x11fa2b4c46b0ad1)))) (q (q (q (w 0x11a424e447f88ce 0x127e234849e893b 0x11f2379c6bd0de5 0x1af4378447d88ce) (w 0x19ce35f86728de3 0x2eb2124c2290491 0xe2c5d14bad871a 0x367e0ab8cbe9747)) (q (w 0x2e8268cc3fd1a31 0xb2465b4ba188de 0x339e2f18ce6996f 0x2a9269ac6bd1a69) (w 0x8a44044aa58022 0x1eee3dd80029013 0xa3d9c7b30005 0x1f1401540038f72))) (q (q (w 0x14e3e680528057 0x3923dcc7e101c9 0x205c15c40e58fc6 0x1f3640c82b88f8b) (w 0xc0a15cc81d0571 0x210c1d843039046 0x1f8643484cc8763 0x13323f1c86b0999)) (q (w 0x21c4266481790de 0x133643984cc9033 0x16f22b4c87d0ad1 0x22642de481d912e) (w 0x208e45786728b7b 0x1c9a339c8ad0ce5 0x2384393484391ba 0x1c9e46f872690d3)))))))) (q (q (q (q (q (q (q (w 0x1ee2400c8fb1001 0x23bc07247b991f6 0x2076477881c81cb 0x1f7a421c8ef1085) (w 0x236401547df91b2 0xc0e46c83028057 0x20123f8c8a90fe1 0x22a402948059152)) (q (w 0x16f645485bc80a7 0xec23ffc8570ffd 0x239c3e243b190ae 0x1f8647387e08f8b) (w 0x1f323d9c8e90f65 0x23a43f147cd91d2 0x1f4e47187d28fc7 0x219242bc8e310b5))) (q (q (w 0x234c42e485b91c6 0xe469800290bb 0x205a15cc8d30571 0x227c3ec481791a6) (w 0x1f7644f87dc8fb3 0x1eea42fc89f10bd 0x227c40c47bb913e 0x1fde42487f69033)) (q (w 0x1f6a3eac8490fa9 0x135c00b47db9092 0x11ce239801689af 0x5a237c46f002d) (w 0x119400b4849940a 0x11c6238801688cb 0x5a23ac475002d 0x137400b44d189a2)))) (q (q (q (w 0x21964d3801689bb 0x5a435c9fb002d 0x276400b486f93e2 0x21ce506801690e3) (w 0x5a43eca11002d 0x27fc00b489793ea 0x227e49a80169133 0x5a454c9f9002d)) (q (w 0x244c00b48ad9382 0x5e4ab8016915f 0x138200ac01509c1 0x2c27048d392f6) (w 0x4600884e08017 0x19da270c99311a5 0x26444244677846e 0x11964bc84649093))) (q (q (w 0x208a23ac23708e9 0x8bc3394823845e 0x21964b688648ce7 0x21ba435c98b10d5) (w 0x25d4438486f92fe 0x21ce4cd887290e3 0x225a43ec99f10f9 0x263c44c48979306)) (q (w 0x227e495889e9133 0x22b2454c9871151 0x242c45748ad92e2 0x5e4a68016915f) (w 0x11ca469c0051549 0x1bec46cc0110016 0x10fa46ec56f154e 0x237e20a8ab7164a))))) (q (q (q (q (w 0x23861208b5b06c1 0x1b7446e864111b1 0x2ad42b7856d0d86 0x365a46cc5ff0b12) (w 0x122423948dd80fe 0x17fc2c4858f0ade 0x239e24384c491c7 0xbc12e48e98aa6)) (q (w 0x23ee1bc8c8311df 0x23865b58a7f11c1 0x2c00880151411 0x122c262490b94b2) (w 0x55c1c149138aa6 0x21041c14935882a 0x101a4abc903129b 0xde434883550db6))) (q (q (w 0x25ee1288d6d06fa 0x264636c854d0e1d 0x264e31d86410021 0xdda4d3c429156d) (w 0x1cd43b58c83080e 0x27061ab83788ed7 0x11dc2c549d984a2 0xb5c2778b4293e3)) (q (w 0x27d634286870d76 0x2fc43d383130861 0x18b440c49f98ec6 0x93c1bc49fb8c66) (w 0xf341e9895093ff 0x28362a18662940b 0x1ee61a781950f71 0x78a508c6f51541)))) (q (q (q (w 0x78c05881df1a9a 0x237e1e588de9543 0x2a961a58cf9156d 0x2abc53b4ab5882a) (w 0x35360a3838296b7 0x3626d0c42f08c1 0xd241c14da385de 0xc1c18880ce9b4b)) (q (w 0x36a601b83749b4f 0xb3465bccb706aa 0x118c22e8d19060e 0x216423e4dab9ac6) (w 0xdf417481d09b5b 0x15842af8bf49b5f 0x5d465085829b63 0xbec1d48b429b67))) (q (q (w 0x1124223855f047a 0x213c2be8297052a 0x1fbc3f68aff1026 0x1a1a6dac1750fd6) (w 0x3cc390837d0472 0x2bfc53f85830af6 0x2bfc5cb83629b6f 0xb945af4b9796d6)) (q (w 0x2cca5afc78b0f0e 0x9ac41a4b3398d6 0x1d8c3d3426584ca 0x36ae1f98daa98d7) (w 0x9726d2c1471b49 0xdd41bb803705d6 0x36e63c587870e6a 0x32de1aa8cb706ed)))))) (q (q (q (q (q (w 0x2e426ddc143105d 0x1ccc2d54b918c36 0x36fe08081749b7b 0x19526e0c2691afd) (w 0xe409e4dc38c3a 0x5cc1bf82949b8b 0x173c3aa87869b8f 0x20d26e4c6510f2e)) (q (w 0x8a41484dcb86a2 0x1fcc6e34dcd8456 0x52c3de4dc7902a 0x5d40b9810901f2) (w 0x50c07c816e9b9f 0x1c403587bc9ba3 0x373e6e88dcf1ba7 0x2e446eacaed0ca9))) (q (q (w 0xe0a6ebc5d10c36 0x20843de83510286 0x90c11e826704c6 0xe0a6ecc297052a) (w 0x37760a18ddb86a6 0x374e6ee8dd31bb1 0x37662e8861b0ca9 0x370a6efc74718d5)) (q (w 0x29f42be4dc38ba2 0x228c4508aff157e 0x190c4854de18caa 0x331c6ef852b1bc7) (w 0x1c941c14de58e8e 0x2bfc547857d1bcf 0x51c0b787eb0fd2 0x37ae3b387869bd3)))) (q (q (q (w 0xf861f082b9108d 0x5ba3f3c0030fcd 0x206a6f6c14301ea 0x10342098dc70f6a) (w 0x215422483cf088e 0x1fcc6f688151b9a 0x371e13486a48f6b 0x37b621486290f35)) (q (w 0x16ac30b81411559 0x4dc2c44def8b4a 0x1e1a6f9c60d1be3 0x12845454df58a0a) (w 0x14142fb890a9bef 0x37e63b18b1b0f0e 0x16226fdc609162d 0x544384dfd8272))) (q (q (w 0xe026ffc00b0022 0x99c1c24e018e3e 0x2c008887c9c07 0x20c06c4e0594c2) (w 0x173c2be4e07813e 0x382e21187969c13 0x36ea65dc06b1975 0xa1c0b94dbb8296)) (q (w 0x240c40381de9c1b 0x210455f8aac9c1f 0x196a556c8ab1142 0x1dd452d4e118bba) (w 0xf72709c6bb0d82 0x1b043b943dd908a 0x38563ad8776908b 0x1d1c3d643c7878e))))) (q (q (q (q (w 0x17e4305890a9c2f 0x4dc2b585891bee 0xbd417c87949c33 0x11ac233857a9c37) (w 0x387e37487149c3b 0x1aec3f088cb0da9 0xbcc7008e1a9c43 0x1f144124e0185ea)) (q (w 0x1a2a195c32b1c47 0x1f8443a468b804e 0x10841c04e258a76 0x1d2425385a49c4f) (w 0x1b5616b86d49c53 0x2182713c3511c4d 0x119c013847d0f7a 0x1b141878bf89c57))) (q (q (w 0x1aec4224e2d8466 0x8ac1148292908b 0x38c6169877a9c5f 0x38ce36684791165) (w 0x1dca70ac3c31c29 0x31d636684e518ea 0x195208cc7e70231 0x13c35247e783e6)) (q (w 0xbe41798d7e9c6b 0x1c4084817485f3 0x160c23c8db09c6f 0x38d271cce1d0afa) (w 0x20bc4144e35809a 0x38ee272847c9053 0xe0271ec4e90da9 0x1bd438b4e3f8816)))) (q (q (q (w 0x1a2e121868a9c83 0x390e26584c90a75 0x227407c80f50bdd 0x39164368817105e) (w 0x391e1bd87350f0d 0x1af43c94e4987e6 0x1d7c3cb4e4b8d82 0x13cc3414e4d8822)) (q (w 0x39460ce81de9c9f 0x1bd4729c4a70d55 0x110c1d681e09cab 0x32ec417881b081e) (w 0x395e2ab84be875b 0x189432c85130f25 0x396e20884429cb3 0x196272ec56b1be1))) (q (q (w 0xec2374e5f8a2a 0xf0c20784429cc3 0x398e36f825c881f 0xa4a732c0f306f5) (w 0x3842be4e67804a 0x7640dc40e181f2 0x54008886a8373 0xb5c71841d98016)) (q (w 0x39a637a87ac9c63 0x39ae1218071052d 0xe12736c419088d 0x10542234e6f8506) (w 0x39ce3f8816e9ce3 0xa5a73ac8130529 0x1bd43594e77994a 0x51c0b74e798e8e))))))) (q (q (q (q (q (q (w 0x73c00381a69cf7 0x3982174c2e904ba 0x76c0b74e618462 0x37fe4f38dfe83b7) (w 0x14ec07c882f10f1 0x387403580731c72 0x139427488b29cfb 0x16e434087729167)) (q (w 0x20bc6d8886d0af6 0xa5c14a80e1009a 0x38dc4228e7d02e6 0x1e5a070c5111c3a) (w 0x1f6c43d45b98c4a 0x1f6e275809b0a76 0x184a73fc1470709 0x2fc2740c58b09fe))) (q (q (w 0x1b7c58d4e838df6 0xb32743c3fd1d0b 0x542384e89996e 0x13942748a789d17) (w 0x32ec6e88bf49d1b 0x1b4a5face371b86 0x1bc2747c819119a 0x14cc26148d791ae)) (q (w 0x32ec6e888349d23 0x21543f9840f1c6e 0x2d0a749c3210636 0x370c70a8e8d0a22) (w 0x22ac47b865b0caa 0xc8418d8e931112 0x1b2c38c4e938bba 0x29b40b94e958ee6)))) (q (q (q (w 0x16ac30b81410caa 0x396a74bc56b0b4a 0xc8440f4e5b8786 0x2dfc4ad4e998636) (w 0x2dfe2ee85df1462 0x540058011112d 0x2afc3cb4e9b945a 0x3a4c50f4e9d9096)) (q (w 0x281c52b89951c32 0x3854570840e9d27 0x6e4221440f9686 0x1dec47b88550ffe) (w 0x6e61e986cd09d6 0x111c1e88419081d 0x2fd43f6884f0892 0x23c470a87cc97eb))) (q (q (w 0x39f429d8b1110ee 0x1aaa73ec07100e6 0x129c37a85af0e6e 0x38545708e5a9d3f) (w 0x287c70c89649d43 0x29a2751c5dd0bc6 0x3a961e988ab10aa 0x23dc20683510761)) (q (w 0x16ec43b87770f9a 0x6e4207853b0eb2 0xf4c752865b0a22 0x295c4ca8e9312ca) (w 0xc9c5328a2f140e 0x299475183210636 0x6e65238a2f13d2 0x207c50f8dd10f75))))) (q (q (q (q (w 0x385420983d11c32 0x112465d8e6b12ca 0x20543da8a99088e 0x22ac45188550fe6) (w 0xec65038a57132a 0x1b3c20782631cfd 0x1ddc3bd871f0eb2 0x2a3c53f8a9918ea)) (q (w 0x1444224884b109a 0x38cc4268e70881f 0x16ee32d851117ea 0x20bc11c8e771975) (w 0x3cc07c810906fa 0x1ed640d8e7d1b6a 0x2a643f6881101c1 0x111c426884f15fe))) (q (q (w 0x16ec26487b50826 0xf444b28e19143e 0x103c1de83c307a6 0x26541d8865b0a22) (w 0x29947518a0714ae 0x27a452381b9145e 0x3860b3827f074e 0x19547528e9312c9)) (q (w 0x3a8c32a83b11d46 0x28bc5238a6501c2 0x39744b240e193d2 0x173c2ee85e3143e) (w 0x1c4345802a8373 0x20bc27284eb0486 0x229c6ee8cbb0cb6 0x23d442087f3116a)))) (q (q (q (w 0x1dcc47b88f111e6 0xc8440d8b430d9a 0x1b34266402b8636 0x2a6440887731ba6) (w 0x212c426884f151e 0x189430d802b088e 0xae75084170eae 0xac1d8cdd5163d)) (q (w 0x265407087570372 0x28bc5238a0714ae 0x1cc43d6402b93d2 0x39e474f86ab04ee) (w 0x38625387490dea 0x1c6413bc5571241 0xe1a207c319064e 0x22ac20a81471082))) (q (q (w 0x38413086170caa 0x1f0a264c4a71cf2 0x2d0c3658a1f08f2 0xc6c190840f1d2e) (w 0x295c4ca828d0512 0x1d5c2538749140e 0x186c3128ea1082e 0x1ad452884c914ca)) (q (w 0x1ba4611428d84fe 0x229c3ca87730cb6 0x21344298abf1532 0xec2207c7571096) (w 0x105c2078447051a 0x6e42648a650eae 0x9fc01586b514a2 0xae4f48a47145e)))))) (q (q (q (q (q (w 0xd5c0928c8315f1 0x120425e428d9592 0x190c02b890b0a96 0x1d1c6fb85a50b56) (w 0x110a1d8c4a90ad6 0x3a74221440f90aa 0x1d7c2f783c10993 0x1f845a1889b0822)) (q (w 0x16ee7268b4289d7 0x1e0a345cbf91d11 0x242c36e871509f2 0x1e943218645060e) (w 0x3a1c34586fd17e2 0x29644cb87470ec6 0x213c22147ad94c6 0x1fcc6e747b58fda))) (q (q (w 0x16ec26684eb1206 0x3692275c3210636 0x25944818b811082 0x17442ea8b91143e) (w 0x281c52b899509d6 0x1eb4532841714c6 0xe9c3d644eb84fe 0x175665e81748b77)) (q (w 0x14741f0875f0f31 0x10746e883ad0886 0x22ac40387f310aa 0xc8418d88a1157e) (w 0x281c52b899506b6 0x1eb655f879a8f33 0x1f0e2238b210f35 0x21de30785fb1215)))) (q (q (q (w 0x22ac3cc87f31c6d 0x38dc6e883ac8f33 0x240c42a87f3100e 0x144c28a841d0f36) (w 0xc6c19087990cb2 0xeb65038a57132a 0x110a3ccc41d0f85 0x200442781df035e)) (q (w 0x51c0b787e90fda 0x15ac2e7858901e6 0x1d246bc8bcc916b 0x2afc58f8def0e3e) (w 0x195445588a11082 0x28244b284a9116a 0x15ac1468ac91be6 0x22d620b899704fe))) (q (q (w 0x177c2ed83ad09d5 0xeb653188b5143e 0x373c32c85130999 0x213c42987ed114e) (w 0x176c1d684470f86 0x375c5038a57132a 0x105c53188b5143e 0xc843af83e0875b)) (q (w 0x111c2218b1f0636 0x22840828855157e 0xeb432a8de11156 0xe9c31488b5143e) (w 0x295c4ca835b082e 0xac2dd8a6514c6 0x27a40b3827f145e 0xeb6690879a8057))))) (q (q (q (q (w 0x20140f144eb9b82 0x2afc64583828b77 0x29ec6cd48b5951e 0xccc53d8d8a91e7) (w 0x32041494af98676 0x2e0633882690d0e 0x1e743ee88d50de1 0x9a4131871f016a)) (q (w 0x78c3d883830092 0x1fa44008a8f157e 0x126214814702e6 0x2d620f84250655) (w 0x1f766e086cb1c3d 0x20f453f8d430d0a 0xa2c05a83871072 0x242a05ac2690ce2))) (q (q (w 0x2d0c37d876909c6 0x107c21287a90f4e 0x281c52b89950816 0xdd422780d88517) (w 0x1ea438a873505de 0x370411c86e90f46 0x20f44098d430522 0x2d4145838717eb)) (q (w 0x155c0a3861d0c4e 0x265403380731242 0xfbc167843914ae 0x296430b88f30676) (w 0x327a611c269132e 0x51c30e86270516 0x1d1c47982cf1846 0x2944134899714b2)))) (q (q (q (w 0x9fc30b8a6501c2 0x38452886b5145e 0x185c517827f14ca 0xa2e0158a470c52) (w 0x1ad46e085190d49 0x20d230ec2690ce2 0xe1c1a88353084a 0x2fd4313c1471cfe)) (q (w 0x1cc4908557016a 0x2654033807100d6 0xb3c21c8a0714ae 0x9a435a833b07de) (w 0x51c4cb8a5911e6 0x3cc11c837a816b 0x39fc0b582930692 0x51c42087f3102a))) (q (q (w 0x1ea42058c9e97eb 0x2fd44628dc10dd2 0x23cc1f78147016a 0x1ad44cb8a590e8e) (w 0x9fc0708a5104d2 0x38637a8d10816b 0x8f414882d70d09 0x210440a8a7f0c4e)) (q (w 0x1c9a313c8c5117a 0x1d642e9819b0b7a 0x1f8c53183530ace 0x1c5443186dd0f66) (w 0x1a9430e86e9093a 0x295c4ca86271b82 0x9a433884e3140e 0x384528819b8d6a))))))))) (q (q (q (q (q (q (q (q (w 0x1ac0398921068a 0x3822dec54b00e2 0x14a070c6f515f2 0x90c0cd80b30932) (w 0x205414a82930632 0x51c30e88c51186 0x8f4441405384d2 0xa4c1a884250de6)) (q (w 0x204c73f83871b82 0x1fa43f78a8f1176 0x1ad40298269028e 0x16f40708a5102e6) (w 0x191448581470a96 0x29943a380b50c86 0x296452b8995132e 0xa2c0158a2f148e))) (q (q (w 0x2ce2b58e2880a7 0x2a6445d87dd0ee5 0x6e432a88a31142 0x234c50440b58eae) (w 0x1e1c36f81250eca 0x37cc52c878b0b12 0x1e14731837a8337 0x12f4394872f0b0a)) (q (w 0x17dc48584a10b4a 0x298c1f98dfb0336 0x2b240598a51016a 0x19c523827f0ad6) (w 0x1cc4908557068a 0x1084213881e816b 0x1dcc3cb87bb0d9e 0x1c5c37487928933)))) (q (q (q (w 0x19544508abf0b7b 0xdea393c7570372 0x124c1aa80390076 0x1be436f86dd059a) (w 0x129c38b8719097e 0x242c05d80d68fbb 0x1d9c3b28215059a 0x1e1c4b286df0dba)) (q (w 0x265c2e785df0f16 0x1272431c34514b2 0x373c30e86a510ce 0x22ac45087f31176) (w 0x1a92441c2690ce2 0x389424e88b3117a 0x21ec72188670ce2 0x2654313861c893b))) (q (q (w 0x9a43388a0714ae 0x1fac57f8e388c4f 0x12743de8dcf01f2 0x218c44186530c4e) (w 0xfcc3ee8a5104d2 0x127650f872714c6 0x295c4ca8997016a 0xa2c5238a0714b2)) (q (w 0x1c40338053145e 0x155c015834500d6 0x16ba05ac0731242 0x15c4003800502be) (w 0x1bdc280890b0926 0x2cc25f87170e32 0x1ad45288749094e 0x24841a28557016a))))) (q (q (q (q (w 0x291c0b3806700e6 0x169a05aca2f0056 0x5cc3528141092a 0x22ac45087f31176) (w 0x1f760dc86548c4f 0x1d942d284a11215 0x2a443d848638e52 0x169c0a0887b82e6)) (q (w 0x1e1c2fb890b0942 0x298c1f98dfb10c6 0x19c413486270fba 0x189e2b580b314a2) (w 0x32ec6e88e370931 0x22843f98a99157e 0x6e43ee88ab1146 0x281c52b89950eae))) (q (q (w 0x1aac18782cc8373 0x1b7c39887670d62 0x242a24cc78b0f0e 0x15c430786ab0dee) (w 0x4142d789650e6e 0x1d240b981750282 0x4142058de88fbb 0x17141aa89650776)) (q (w 0x1be448582cd0bf6 0x1b7c36e877d0dee 0x29644cb87190e2e 0x1e12431c5cf07e6) (w 0x9843b386b30e16 0xcec1998295059a 0x14cc32948838632 0x220c45288631167)))) (q (q (q (w 0x1f743f787ed1026 0x1d2425384990b9e 0x220e1f98a59132e 0x9a443dc14710f5) (w 0x298c44188c394a2 0x28bc3138a1f0372 0x14c402e8c108c4f 0x1b74385890b0d66)) (q (w 0xd541dd87850b8a 0x1a2c166844d0ece 0x14cc431833b0666 0x1f743f688a50ca6) (w 0x298c1f984990b9e 0x129c0598a1f0372 0x189c35a8a510e92 0x29644cb827f016a))) (q (q (w 0xa2c0158a2f148e 0x129c261405d80a6 0x34c36f80a8816b 0x1924295852d0e2a) (w 0x37ec6f9819b0bee 0x2b243938a6307e6 0x1e34517864d0ad6 0x265c24e8557068a)) (q (w 0x281c52c8a57132a 0x28bc145805d148e 0x1ac038806700a6 0x24842ab802b068a) (w 0x2d4528419b80e6 0x155c0cd86b5093b 0x291c03380731242 0x1ba43ce419b945e)))))) (q (q (q (q (q (w 0xe0c359871f0c4f 0x21ec5478abf04c2 0x5040b987e90852 0x129c3a4856b0b56) (w 0x14fc2a5890a8d17 0x1acc130887a8e4f 0xb343b387850e16 0x1c9c431833b0666)) (q (w 0x298c1f984990b7e 0x129c3458a1f0372 0x230c52c89970e92 0xa2c02e8a470336) (w 0xae0298a2f0056 0x1ec4029c83b152d 0x66e45d8d5880bb 0x3092015c1f30055))) (q (q (w 0x1d9c3c241b997a6 0x111c14387b08517 0x29ca345c8551082 0x144432a47dd9baa) (w 0x17562ea844690c7 0xb345fc86df0f09 0x374471b882e90f7 0x1d5c5ff48839976)) (q (w 0x39825e9c6291187 0x57c2d54bf58022 0x31d642088c49847 0x30de2f183d3186d) (w 0x2062624cc490885 0x21b2640c6250c36 0x78a645c6250c36 0x1fb440088a51cbe)))) (q (q (q (w 0x22960a381730fd2 0x32f62ef81051bc1 0x1243f683271921 0x1260a388a502e6) (w 0x344a452c8871019 0x547024d13882a 0x1eb44504d2194c2 0x3566481879a8f5b)) (q (w 0x19526bcc6e90f35 0x2dba582c447160a 0x1fc40b54d8b87fe 0x5ca6dac83f1b4b) (w 0x5aa652c295194a 0x177432a4dd38fda 0x37be29b865a9bab 0x37ce19d83330599))) (q (q (w 0x381611a823106e9 0xde270cce8714f5 0xef463d4e1f8e6a 0x4e400b4e439b6e) (w 0xd142314e4d826e 0x247e1a2891e9cbf 0x39ae25084a91d15 0x39de4258a8f0705)) (q (w 0x39e661b84430e3e 0x12432a868b1155 0x11c2024c4290c52 0x18a445a468b824a) (w 0x15ac5644e7d882a 0x3a2e57084489d13 0x3a4e254807b0985 0x3a5e5b384930981))))) (q (q (q (q (w 0x22d2726c1251c99 0x1fb464848b5882e 0x50455686589923 0x3a7e2ab84c29d3b) (w 0x1b1c33b4ea180f6 0x130c01884ba8cef 0x3a96134805c9d47 0x111a753c4930975)) (q (w 0x3aa620b88b51096 0x162a755c26919f5 0xef43bd4ead824a 0x2c06580857c9d5f) (w 0x36a41bb4eb18caa 0x3ace13482909b53 0x3ad627d84f90f11 0x2c6a75bc1051101))) (q (q (w 0x105467d4df59bea 0x3aee1de8d409d73 0x11ca75ecd9d0055 0x2bb43c94ebf8ae6) (w 0x1d5c3c94aed8caa 0x3b0e1c7874e9d83 0x1e92762c6fb1885 0x182455c4ec78dfa)) (q (w 0xfec1bb4ab98dba 0x18a43cc4ec9826e 0x3b2e39f874a8f33 0x1fa47064ecd8056) (w 0x18a402e8e7d1d52 0x3af44ee820b028e 0x3af45188ecd1466 0x1e1c1b785889c1b)))) (q (q (q (w 0x1d2c3a987290e5a 0x373c18c8c909d53 0x14fc37f84cd0e2e 0x1b7c74d82cd0a1a) (w 0x2d743c587670eca 0x256c20b8d8b07fe 0x177c2ed85d11466 0x173c7548a1316fe)) (q (w 0x27cc4c08983145a 0x1cf25bfc20b1456 0x19dc1aa8adb0b82 0x1bd443d8bf91d36) (w 0x1c5c36e86fd0df6 0xc9c48b85570e32 0x1cfc4c18a2d0632 0x185c5824dcf8ec6))) (q (q (w 0x2c166638bf10816 0x37d439e85c11d35 0x2fe433b835515b6 0x1bf437d86f510f6) (w 0x1cfc3b18dcf160a 0x28ca2e0c983145a 0x38345bf85c10092 0x3af44ee820b0056)) (q (w 0x2ce47528a288093 0xe3c75e874d0e82 0xdd22e0c02b0092 0x1cbc3c28da91cc6) (w 0xfcc3a8887b8e52 0x3af413f85c11462 0xae0158049071e 0x3992024c31f1cd9))))))) (q (q (q (q (q (q (w 0x1706221816f077a 0x1a0a516c2f9088d 0x38744f74b058d9a 0x51c20a838296ff) (w 0x11fc42f88cc9b9f 0x11e453c4df58da6 0x383654c8aff0d9a 0x398e0a384151cf1)) (q (w 0x78a431c8630cb5 0xca2732c147082a 0x9b41c04e239c46 0x9bc1c24e6d8826) (w 0x206c3dd8dbb1cf3 0xc641584ebd903e 0x1122766c06704c2 0x190c2d24ecf864a))) (q (q (w 0x3b4e37a86aa9da3 0x32fa72ac7471ca9 0x4242c14cbf828e 0xf343ba4ed588f6) (w 0x32a61028ca89daf 0xdda76cc5370cad 0x210c47e4edb8252 0x10cc16284349dbb)) (q (w 0x10d629384b28867 0x3b7e043812d0321 0x34a653d83ef1a51 0x163a770c65d0f0d) (w 0x1b5c3c14ee38bfe 0x3b9e01d825c9dcb 0x2be63a286f515f1 0x1a5a6b0c0591ac1)))) (q (q (q (w 0x1b6438c4ee98db2 0x2a6e54d86569dd7 0x1652776c71d0b29 0x2c6a575c65515d6) (w 0x1bf46c6845b0e16 0x1d5c6734eef998e 0x2ff447e4ce78c52 0xf6453987571de3)) (q (w 0x1b7c3c54ef38bc6 0x3bde03f84729deb 0x117277cc62315d5 0x64277dccf114f6) (w 0x2baa77ec18b00ae 0x1a4a77fcbff0e3a 0x216423f4f019ada 0x30ac3bd48598f5e))) (q (q (w 0x3c0e641825c9857 0x3c1636d82570d21 0x34b2783c1571a59 0x188c32c4f098222) (w 0x19d43484f0b83f2 0x3c3e33a868e9e1b 0x3bba788c56b0b55 0x183456d4eef9c32)) (q (w 0x195278ac3f91e27 0x2b643a64c0f981e 0x2bec3524f178dae 0x3c6639f8c6a95f7) (w 0x161a78dc33308b5 0xc2c3d44f1d890e 0x3c862a987189e3f 0x29da791c1af03bd))))) (q (q (q (q (w 0x158c5754f258c2e 0x1122793c5d30c32 0x372a718c3d11c62 0xe1c1c18ddd04da) (w 0x3ca62a9866a9b97 0x3cae2d985b70af9 0x2cc2796c14f0b2d 0x19d439e4b318716)) (q (w 0x3cc61a583629e5f 0xd8c739ce731065 0x161c01c85889e67 0x3cde10986669e6b) (w 0x398279cc1ff0cb5 0x3cee1be837706ae 0x5ba79ec34b1269 0x82c0b74f3f8206))) (q (q (w 0x4142ef85829e83 0x188420b8aae9e87 0x366431a8d849e8b 0x3616235846902ae) (w 0x3d1e23584691e59 0x3872654c6211951 0x2dcc1b14e1d8bd2 0x3d2e37e87a89e93)) (q (w 0x3d3631181ed15d5 0x12242c74f4f82ae 0x31941bd4f51826a 0x3d4e2ac866898cb) (w 0x1992489c0871225 0x1d147344f558aa6 0x3d5e25186aa9cd3 0x35aa7acc7450e02)))) (q (q (q (w 0x236c6164d6b8e8a 0x11b4235834b079a 0x29e0538aa8985b 0x1ea2554c7491ca5) (w 0x3d7637d8f5b8c82 0x119600a800b08c9 0xd8a6aacd5506c5 0x1d242d54f5f8222)) (q (w 0x3d8e243858a9ec3 0x1e2a7b2c2eb04b5 0xd045d94f6787f2 0x3dae048818c9ed3) (w 0x1e1a586c7491619 0xe2c1be4f6d87f2 0x154c7514f6f84a2 0x3a8c7534f71894e))) (q (q (w 0x3c842a986dd1d4f 0x1d8c1fb87849ee7 0x1d8c5cd4f758dca 0x25364a688949eef) (w 0x2aba7bcc5cf15b5 0x11a40a78c070c42 0x3ad40054f7b88d6 0x3ad626284c10a3e)) (q (w 0x283a682cd051171 0x15143354f7d9d96 0x3dfe3e488b88a8b 0x16aa7c0c39b0ea5) (w 0x16a27c1c5a90a4e 0x2ab432a4f858e86 0x3e1e1058415028e 0x329a7c4c39506ed)))))) (q (q (q (q (q (w 0x20ac1b14f8b820a 0x15643364f8d91b6 0x3e461c783769f1f 0x35327c9c60916ad) (w 0x210455b4f958696 0x11ac0888d549f2f 0x36744f94d5588ce 0x213457f8f429f33)) (q (w 0x340e68189549f37 0x3e762c484ff0b15 0x1312740ce810b11 0x1bec3d44f9f8a66) (w 0x3e8e73b84429f43 0x33627d2c327088d 0x3e9e20a8cd9879a 0x27cc20a8c1b156d))) (q (q (w 0x185c23584690c7e 0x1d5c76e8bfa9837 0x11ac30b8c1b141e 0x118276ec34b08da) (w 0xd2c4214fa98816 0x3eb61e98cd49f57 0x11ac234814f0b35 0x3ec62148f949f5f)) (q (w 0xd2c4348fb39082 0x3ed63ab846d08d6 0x19a27dbc38f0ea5 0x7c40b94fb98432) (w 0x169403085a89f77 0x15342a180109f7b 0x3f0630286669f7f 0x169a7e1c07f031d)))) (q (q (q (w 0x7e422344af895e 0x15ac7de4fc5882a 0x57458e4fc78e86 0x3f26402883e963b) (w 0x51c6e7841503be 0x3f361a182ac9f97 0x22fa7e7c05f0b55 0x1ca4396878706de)) (q (w 0x3f462ff874b0ea6 0x1e147e9c36d0d21 0x1d4c394872b1fab 0x275a7ebc6d70e96) (w 0xe3c5cd89331a06 0x1d2c3a98729072a 0x185c3314d0388d2 0x3f6e3aa88429fb3))) (q (q (w 0x340e6818fd113dd 0x24cc4d28269195d 0xe3c1cd8399137e 0x2d62657c46b08d2) (w 0xe744d28fdd84d2 0x275c20b8f7b1266 0x1d2c39f8a0f195e 0x37ea657c4690ea6)) (q (w 0x4ac5b24f7b8ad6 0xd8a7f0c56b1fbf 0x14fc2624fe387b2 0x3f9e03f81889fcb) (w 0x117a7f4c7330f0d 0x3f241c1470b8e16 0x36145054feb83be 0x3f8e1a58fe29b0b))))) (q (q (q (q (w 0x3fb62a484830979 0x3dba7f7c63f1e51 0x7c42214f6f87e2 0x163a7f9c4151fe3) (w 0x15cc0784ff5890e 0x3fde0ad811d06ae 0x2e3e2d68b8f0021 0x2c327fcc56f0b11)) (q (w 0x2afc53a4ffb8ad6 0x1196008846494eb 0x1192145c6d70515 0xc1c38a44659406) (w 0x12be0ae84ae9407 0x3fb45c74ffd8c7a 0x2e3e03f815d0952 0x1a4a7f6c56f1ec5))) (q (q (w 0x84c59a4fff8cea 0x18e431e8464a003 0x30b63ab8c2ca007 0x269a802c3d91aa9) (w 0x1e0a4d3c15717b6 0x13ec2c38bdb8e66 0x129c359500789ee 0x2b0c4eb50098e92)) (q (w 0x19ac5a3821f13e6 0x282c1ca8b85141e 0x40161a590049587 0x282c4aa8ac3137e) (w 0x17f4301860513de 0x282a561c6630b9e 0x2b7c70e5005a00a 0xe545a389f30b26)))) (q (q (q (w 0x282c4aa9005137e 0x17f4301860513de 0x185c23584690b9e 0x2d1c3254adf9586) (w 0xe545c284d3099e 0x2f1421f4e1d9586 0x26947c9832713de 0x192c5a3839d0302)) (q (w 0xf2c76e8c1b1416 0x275c4888955082a 0x79410f821d0426 0x38744df834b0cda) (w 0x134c2678ac315be 0x3ebc0a7894c9587 0x105c7cc8adf8696 0x281c4998c1b141e))) (q (q (w 0x1cc6da4bc58c2e 0x2d1c1cc89a51f2a 0x2b7c4f94c1b828e 0x2b6a56fc6171836) (w 0x10a45078b8508aa 0x24444aa810315be 0x2f144eb82210432 0x180c331866d03ca)) (q (w 0x2b7e5038ac31266 0x282c5038fb51ef9 0x281c561893315be 0x173c2fe8b7e95bf) (w 0x2bdc03989a496ff 0x2a0c4aa82171222 0x7940a784691f16 0x5bc0798b2e978b)))))))) (q (q (q (q (q (q (q (w 0x19b40f28bc513de 0x22343f98aff16fe 0x24cc7d7814f112a 0x2dfe30b8f991586) (w 0x21fc5468f471f31 0x27bc4aa81050b02 0x198c2e785fd0c0a 0x24cc56f89bf16fe)) (q (w 0x281c233846b1586 0x84c10c839e9587 0x2dfe20b838295bf 0x283a5e2c4290f39) (w 0x11a431d89a7934e 0x269a60dc61708d6 0x11a460d84650c82 0x400c4f9861708d6))) (q (q (w 0xe1c20b8f7c88cb 0x53c7d788951082 0x269449989d704d2 0x26fc1c98395071e) (w 0x185c80189f308ca 0x27cc6818d8488cb 0x275c7658d9d141e 0x325c73f49a7871e)) (q (w 0x2554488810300e6 0xe7c56f82690442 0x26fc1a581e5134a 0x30b450749119266) (w 0x173c2ff8ecb1416 0x42c6538f9895bf 0xe644eb8adf13de 0x281c23489331222)))) (q (q (q (w 0x27ba488c9bf03ca 0x255456f83cb1aaa 0x24441cd821313ae 0x26fc1a585cf140e) (w 0x1194331866b134e 0x281c5618af313fa 0x11962a98a070ea6 0x3562488c3cd06c1)) (q (w 0x15cc58649339082 0x269e577879a92ab 0x27f24f7c1410705 0x27dc3a58caf0e82) (w 0x11966ce89f308ca 0x2d5a4fbc7631abd 0x28c06c49fd8256 0x32840b84ac38aa2))) (q (q (w 0x2bbe1ff8b3e95bf 0x2c363b183ff1abd 0x1c4260dc53f0e2d 0x388a616c7190a46) (w 0x281a4bbca0112ee 0x121c25d446588ca 0x325e250853f1403 0x110a657c6ff0e21)) (q (w 0x148425e4d03840a 0x35560ae85a700fe 0x110a6acc6230ca9 0x4c45ab4d8583f2) (w 0x38762b885a89b6b 0x1a3a711c7370d1d 0x1cdc76ec6931eca 0x3d9608f8fec9e8f))))) (q (q (q (q (w 0x161a7bec7631dc9 0x4c41bc4f938bfe 0xc401c818c9f2b 0x3e6626986488063) (w 0x3ebe128811d06f1 0x110a741c6411d05 0x20c25e4fb5879a 0x3fb60a78b0e8107)) (q (w 0x12ec75185010925 0x40160858aa2a007 0x3b1626785431d89 0x21ba805cab10709) (w 0x2874008800b002a 0x474096886e943b 0x16a42588ebea01b 0x20d275fc7490b4e))) (q (q (w 0x39b41c2840d01b6 0x193c5f9500f8702 0x105c3ab8bd11796 0x9441aa83748c9f) (w 0x2cb61968b2ca023 0x302c37c832f0e21 0x16c25950138f16 0x405625d84c50a52)) (q (w 0x405e01c85850925 0x133280cc7450d55 0x1aca80dc4f30b66 0x96a80ec6f50e8a) (w 0x1a3c173901f8076 0x1cc4811c6912043 0x409636b8b3f0f06 0x2bb62ee875715d9)))) (q (q (q (w 0x409e07f81130f79 0x227a814c5dd18f5 0x250c0058011002a 0x15bc09287bea057) (w 0x53c5588382a05b 0xb32817ca8d151e 0x1e1c3c182ed0766 0x40ce0f38f3ea063)) (q (w 0x40d601b802d0551 0x3b463a385711da1 0x2efe3ab83d9177d 0x2c5a81bc3d70eed) (w 0xb6c3bd4b178bfa 0x2a645b583d706c2 0x40e6287849e85b7 0x40ee20b86211755))) (q (q (w 0x19c24a8e9f1211 0x373414986a5064e 0x1ad441e88131a86 0x1d044ce898d179a) (w 0x8b4115874b0e7e 0xe3c4b9822f0452 0x29da484c39312d6 0x8b44884dcd8c46)) (q (w 0x305c53b49118452 0x40f60ab8e9f907e 0x1774575503f956e 0x410631181f90aba) (w 0x410e2f183d317fd 0x17523dac7b502dd 0x27fa2eac073064e 0x7ac22149ff8272)))))) (q (q (q (q (q (w 0x35de2538d76a08b 0x411e2ac821d01ad 0x1652824c1f302dd 0x1a1c4c44b139626) (w 0x413633a8e54a097 0x2c6a827c07302e9 0x1cec1bc50518dba 0x41563a98994a0a7)) (q (w 0x1d2c4c487291abd 0x415e4ca87531212 0x1d2c4c4872b18f9 0x1d4c82b836d1212) (w 0x53c1c24909932a 0x31366268594a0af 0x41663a5872d1ec5 0x1eda82dcd9d1301))) (q (q (w 0x55c1c2505d84ae 0x41862b58f62a0bf 0x1bd4831c745198d 0x394e33a8e52a0cb) (w 0x1a8a833c8170ad1 0xe545a343ad875a 0x41ae41d8794a0d3 0x3cb2836c0f318b1)) (q (w 0x1574421506f911a 0x3d8a838c22f045a 0x1ad44c48bdd06e2 0x12540338b22a0e7) (w 0x263483986a51c5e 0x1d2c395872d0e82 0x8bc3ab907112fa 0xe4c4b589091332)))) (q (q (q (w 0x20f46a188131072 0xe54494814f070a 0x8ac3a98d9d1302 0x3b2c4ce4e2f845a) (w 0x417a717ce2f20e3 0x415a839c22d0456 0x3e5282bc22d0456 0x1e4a83ac7510e5e)) (q (w 0x223a83bc7570c42 0x3b2c4ce87570c42 0x36744c0822d0456 0x24244cc8e2f130a) (w 0x223c7db8972911f 0x24262ee8aba911f 0x3182146c56f0519 0xf8c80849818dea))) (q (q (w 0x346c63b4abb8716 0x265268dcefb19e2 0x24444b7488f911e 0x11dc8254e2f911e) (w 0x8bc114858b1ec6 0x1ad4579898c9df7 0x26264ca8f631312 0x154c30082190cd9)) (q (w 0x25ac5728994931b 0xd940798efb1312 0x210c2ad8e2f12e6 0x25bc1178229045a) (w 0x29fc5b5897d111e 0x25ae0f98d588ab7 0x41c24c4c6fb1835 0x156e2ad89950eae))))) (q (q (q (q (w 0x156e2ad883920e5 0x25bc4888f8112e5 0x41cc41c8b6b111e 0x2bf482b4911932a) (w 0x223c4b78229166e 0x2444494855b1837 0x24462e78cb88ab7 0x61a5c6c3bd1719)) (q (w 0xe6c82a4cb98122 0x306e4ca8c1b1252 0x210c4ce88391115 0x8b411587550ec6) (w 0x8be447896f045e 0x11dc24a85330975 0x15ec5ac86211b92 0x1e1c30385cf130a))) (q (q (w 0xd8408883bd1296 0x2bfc453890306ca 0x20e441f884116d6 0x1cfc4ce888b082e) (w 0x8a4116822b0e96 0x306c4b9822f132a 0x26642ae888f12de 0x181c3c3422f8ab6)) (q (w 0x1e1c306894a930b 0xd941de81031297 0x8a4116872906c2 0x8bc4be888f12de) (w 0x2dac3a5855b1332 0xe6c49490571072 0xf2c4a549298ea6 0x20e45b58361077a)))) (q (q (q (w 0x1ca439f899d179a 0x25bc114822d0456 0x2664117897d111e 0x1d2c49489730ab6) (w 0x8ae399858c8453 0x417a116c0f319fd 0x1e1a117c82b151e 0x1bf46c6455b8c1a)) (q (w 0x8a61148994911f 0x17ba494c5210cd9 0x7cc32c45ef89ce 0x143c38e8c069297) (w 0x14cc32c496f9cb2 0x25f65b9857c92e7 0x26667908bc90cd9 0x1dda114c22920b5))) (q (q (w 0x193a4cec75711ee 0x3cc4f8464f879a 0x2d662ee8b3293e3 0x1c1a4aac15b12a9) (w 0x1c4438c8bc98a46 0x1b742a687189837 0x8a6114899499ff 0x265610e85590cd5)) (q (w 0x381a6acc3f916dd 0x19ca6e4c2170aaa 0x11b4411467388da 0x208e27f901688db) (w 0x4032717c56b1f09 0x1cfc7614efb8262 0x401e27c90069f0b 0x3eba806c6bb2035))))))) (q (q (q (q (q (q (w 0xe5483a4faf8722 0x1ee607d87b8a02f 0x1daa46fc1eb11bd 0x4c146476b8ec6) (w 0x38362f28e0c851b 0x122732c1f11cc9 0x136c762404983ea 0x30de1028c369d8b)) (q (w 0x1e62070c74501c1 0x7c47e5479983f2 0x175610385d49f97 0x2e02275c6b509d5) (w 0x7fc65e4b818d6a 0x1abc39586b2997b 0x1ace1ab8fae8d5f 0x3826e0c6b51b81))) (q (q (w 0x179471940e189aa 0x3a362f28e8c9c67 0x3ebe26080391d2d 0x406e4db808f1241) (w 0x412e4db80811411 0x1332693c0e71a4d 0x303282ac5d10bb6 0x181c5774c0d8ce2)) (q (w 0x2fd600a8bf4a0af 0x183409b8ab316b9 0x36c71a8834a0b7 0xd941b082f50752) (w 0x1f2460483850522 0x9a41a58841102a 0xb4c1b048358452 0x20543e488350522)))) (q (q (q (w 0xa4241ac2690696 0x1ad417c82ff114a 0x1eea17ccdc104d2 0xe140138e3501b6) (w 0x29fc54783650d0e 0xd2c407880d16d6 0x1ad4120867108ca 0xd92452c22904d2)) (q (w 0xd2c3e48835003a 0x1584434483588ca 0x1b543dd847d0eb2 0x1a144fa802109de) (w 0x11441a88b90d0e 0x232c45282930522 0x119440f87c510be 0x9a435a86a50c3a))) (q (q (w 0x9041a582f90ce2 0x1b561148dc10d7a 0x159e3b0856710d1 0x1d6c23e8db110d1) (w 0x13bc4368e2110ae 0x157c6d648578452 0x1d842b388690f5e 0x13bc16b86d510ae)) (q (w 0x20d445c86870d0a 0x370435e861d08ca 0x1a9414980450522 0x8a433882690d6a) (w 0x11b623688da8abf 0xa4a2b3c24706c9 0x2162135c26b00d6 0xcf438c47618452))))) (q (q (q (q (w 0x2dcc1b448358dbe 0x1e142e783bd0afa 0x9a41c248578f06 0x217e0a78d2c90b3) (w 0x181c4a948699262 0x36b657989e293eb 0x38861a4838504d2 0x1bdc25f8c3d11dd)) (q (w 0x2d72477c53f0946 0x1d2a71ac7650bf6 0x41ce5ae90718e52 0x1d4c1ca862310d1) (w 0x277c30689db0b9e 0x1a42434d0730c0e 0x41d636b8d5f0e62 0x3cc1b888690056))) (q (q (w 0x24c41c989a307fe 0x181c4ef8753072a 0x36744ee4869a0e6 0xffc8388d5ea0f3) (w 0x1ba46e089e2a0f7 0x268c3be870f11de 0x3ad2477c53f13c2 0x1e1436f825d005e)) (q (w 0x41ec2bd847711de 0x2bfc6a18e2106f6 0x225444688911082 0x188c2ae814f14ee) (w 0xffc4f3886920f2 0xe5449883931346 0x18344ed85cf0ea6 0x37fc839860713be)))) (q (q (q (w 0x402a434ce351b16 0xdea477ca8f151a 0x1c3c7b1825d0f02 0x130c4878529106a) (w 0x5bc033807301e6 0x9a447787e902e6 0x37fc56489e30a7e 0x17dc396872f0e82)) (q (w 0x268c754874b0c12 0x277c31188691936 0x36744ee814f1fa2 0x3e3a710caf71262) (w 0x15f448789df0b9e 0x5bc0f281fb1936 0x225444687f315fe 0x53c2ae8953020a))) (q (q (w 0x11dc0f28db2921f 0x12ec33585cf00ce 0x277c2a986630986 0x29dc24a86170c46) (w 0x254c082890f1e5a 0x276c0a7855d10d2 0x21a683c89311c42 0x21a4487c3950ea5)) (q (w 0xd947bf868690d3 0x2aae5558a769937 0x315c68e4e2182de 0x315e38f87250eee) (w 0x8a419489771051 0xea41d583809053 0x31b663686a292ef 0x1e2a0ecca4503b1)))))) (q (q (q (q (q (w 0x2652754c6df07fa 0xe4476d4eb58c7e 0x3dfe0a285949db7 0x4fe0068005027d) (w 0x1624345c1390d15 0x1d1c2b885ae9fa3 0x13342eb857a8b5f 0x402e11487bd0ec2)) (q (w 0x41ce0a983530709 0x2bfc2f28c330af5 0x1f9408a4c339532 0x62a08ac2290f5e) (w 0x3e5283dc15b023a 0x2b22781c1311e06 0x41f61c689ff0e76 0x16325e9c5e317a5))) (q (q (w 0x134426e846f0c26 0x18a43118a32a0ff 0x420e2f18964a103 0x642842c2710551) (w 0xac2843c4570546 0x4c41c690870122 0xb341878c60a10f 0x2cb484282cca113)) (q (w 0x3a0483f84df00fa 0xfc411a873b06ae 0xde41f783f307c6 0x41f41c6813106fa) (w 0x41fe239907ea10b 0x15bc74084df2111 0x41f41f983e320fe 0xa6412582510462)))) (q (q (q (w 0xa740c6805f175a 0xa661c68131210a 0xddc79d8d6f0f55 0xa740c6805f0532) (w 0xa66842838d0262 0x162c237807d1761 0x4c41bb873b06ae 0x4214118907d071a)) (q (w 0x421414c90870532 0x7b40fb89068533 0x193e1a5864e920f 0x452494c9290ccd) (w 0x53c83ec15302b2 0x3b3e1038ecea0ff 0x105c1a58e770881 0x15c02d85a69cef))) (q (q (w 0x1d242538d24a10b 0x10a40ab83869a4b 0x20e2448082a10f 0x42260a4862d0b29) (w 0x2d0a845c867093d 0x4236114862b0c62 0x1952847c1491f75 0x353a848c65909ce)) (q (w 0x8a468f4d4f8452 0x200e11488029a3f 0x99269ac2291a69 0x8a43d742658452) (w 0xe11480028f5f 0x36c23d9c2290f65 0x8a43de4db18452 0x20be114882e8f7b))))) (q (q (q (q (w 0x207a3ddc2290f75 0x8a4550481f8452 0x208611488209543 0x1f1240dc2291035) (w 0x8a43e647c58452 0xae611482b88f9b 0x2d0a71cc2291c71 0x8a474c4b438452)) (q (w 0xcae114832a9d33 0x220a1f0c22907c1 0x8a472248838452 0x46611481189c8b) (w 0x36ea715c2291c55 0x8a475e4dbb8452 0x372e1148dca9d7b 0x409a807c229201d))) (q (q (w 0x16fc32342298452 0x3fc620e8ff0a04f 0x424e08d81271411 0x18a464e81f91875) (w 0x42442665095883a 0x17bc40b889ca12f 0x78402387bca133 0x4340d680fb03be)) (q (w 0x77c02381e0a137 0x3fc114819d008f 0x1fdc44d909b0bde 0x424428984cd0fc2) (w 0x200435e86550cb2 0x17be42988a71096 0x2d0a3fbc7bb103d 0x4244192ce25064a)))) (q (q (q (w 0x11942f7489b8cb2 0x1e5c3af90950886 0x1e6c0fc8a731722 0x30ea2f7c629083a) (w 0x9044d550958216 0x1c1c389509b944e 0x103e2078902a13b 0x17be0fc841d0bde)) (q (w 0x427e17582e10e25 0x1dc850c7af0f9d 0x9243dd880aa147 0x202e39f8bf08493) (w 0x429639f874114a9 0x414853c14f1c41 0x2c00888a8a153 0x1c3a51dca3b002a))) (q (q (w 0x1332855c6dd0a96 0x13c28790ad8f7a 0x1944013847901b6 0x15f42bd859314ee) (w 0x240457f8be9114e 0x18842ae88fd11fe 0x183c2fd902a8ca3 0x11242068e9897d3)) (q (w 0xf9469950af8886 0x16fc295902a9a67 0x2ba428288f3198e 0x24ac70c83f31636) (w 0x2512858ce871286 0x117a858d0b10e7e 0x1c8c35150b3842a 0x210485ac8bb070a)))))))))) (q (q (q (q (q (q (w 0x109c8358c08a16f 0x1842835c26d0dda 0x42e63c2878b0eca 0xd2c85dc24106c9) (w 0x331a85fcb0f217b 0x13e425e488f911e 0x3e7479a802d2183 0xbc15550c38902)) (q (w 0x1cd43c150c58562 0x42c0818958a18f 0x432e10f866ca193 0x433617782ed03a1) (w 0xd841b180250491 0x3b7e1c68ede8493 0x100a867c1f1214d 0x452201c2bb058a))) (q (q (w 0x186443650d181b6 0x2c9453450d38c3e 0x435e20a838321ab 0x2f9a7afc3cb1ebd) (w 0x4bc2c750d98bba 0xb425e50db8912 0xe0a86ec4890b1e 0x165286fc34b029e)) (q (w 0x1e12870c6350292 0x127a871c6c30d92 0x224a24fc86d10b6 0x5747e1485b82ae) (w 0x43968718a5c9f87 0x439e0c780e70321 0x1134874c75314b1 0x43b61348c08a1d7)))) (q (q (q (w 0x9a464a50ef9082 0x29cc3178d34992b 0x3edc80f50f18f2a 0x1b0c160868f0d22) (w 0x7bc0b946c78d8e 0x43d623b8582a1e7 0x5c2363c6c714b1 0x1b1c52250f78fe6)) (q (w 0x291639f87a48d8f 0x1b2436290eb14b2 0xb741e2881ea1d7 0xd8434288a505f2) (w 0x20345b58a7f1176 0x29741208291101e 0x438c4e782690696 0x1ae418c8453071e))) (q (q (w 0x26d436386b50ce2 0x108416e86d485f3 0x2dac1a590ed06c2 0x1a1440688bb151e) (w 0x19c4120880f14fe 0x43ac53086b98d6a 0x90475986c7136a 0x26d436386b50632)) (q (w 0x29766828684914b 0x136c26f8b471d35 0xbe652c82f909aa 0x23bc1c387911afd) (w 0xa544068a8f1176 0x9a435a814f00e6 0x341642090868f23 0x40ca6bfcac91e05))))) (q (q (q (q (w 0x1ae41484eb38fe2 0x247a781c24104d2 0x273c1c6902b0f22 0x298417c90e9114a) (w 0xc644da86c721d6 0xd0426f84db09aa 0xbe45798a4e85f3 0x13565ea829685f3)) (q (w 0xd8226dc2210cd9 0x9041a5829717aa 0x137e3a287a4852f 0x23ba17cc2f914b1) (w 0x53c2cc46c7829e 0x22963de908a8f23 0x3cb246bc82111ad 0x1a3a48fc3850e4a))) (q (q (w 0x210a4dac691203e 0x17c69d4a4f8aca 0x56c08f818c97ab 0x422e1de837a9a77) (w 0xe601c80e908e1 0x3a63108f450b31 0x4392871c85517dd 0x3cb2872c3bd079a)) (q (w 0x181c3c54de79bce 0xb6416e8684a1d3 0x1b2421887a4a1d7 0xbe416582c70d8a) (w 0x2082165ca590e7e 0x1102218c3bf0792 0x51c73b46c9960e 0x279c18c89cf21ca)))) (q (q (q (w 0xb2c5308af705f2 0x8a480642cb94b2 0x1dd4612826f0dd6 0x30243ca8b1f06c6) (w 0x2a3c55f8b6b1532 0xd2c220884b109a 0x273e1e68757082e 0xdd41bc8129080d)) (q (w 0xb2c671894293cf 0x1ad478142cb94b2 0x296604684c29287 0x1c3a530c5dd106d) (w 0x1b0c3628b078aae 0xb1c17c82c1068e 0x428403a42c18596 0x126c0ac8d36858f))) (q (q (w 0xbe610584468597 0xdd269bc2690701 0x18c7e74e778e5e 0x212c5478ce49e07) (w 0x2ed65da90de99cb 0xb0436186c50e21 0x2ac44ab879a8583 0x18840a784171e8a)) (q (w 0x1b161e685ee8d87 0x3a4558869f17e5 0x105c36186211e8a 0x1fc455140e9829e) (w 0x3f3e2ae857a8d87 0x62a806c10b172d 0x2ac44ab50a18256 0x2fec872caaf12af)))))) (q (q (w 0xd8287cc417029e 0xd2c87690fb95fa 0x43fe1208360a1fb 0x1e4287dc24121f5) (w 0xd441c051018c42 0x232e3e288caa207 0x1a1a882c7bb1d31 0x20ba883c24308f6)) (q (w 0x1ef2884c81b04ce 0x3ed2885c145029a 0x178c655510d8416 0x114021891e9957) (w 0x1443de491f829e 0x106c208881ea21f 0x2223 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(21,8412530502476195242009),(24,887310291930628229),(28,7342691439533838475398),(35,10551960982613844508679),(36,175926222905361),(41,170982581968993),(46,572025878662660121),(50,7932847631706153353351),(65,959381083127947397),(83,544759511306622050728527675525),(89,127008492937429),(90,127008023117960),(112,1148544912331382946),(114,126033542186047456325828627),(116,38387896242242555199627289),(138,163423802254450952530827460612),(140,207993875794555023565875363844),(159,954862087519248519),(176,14362542231),(177,3449191),(182,227806659927586938473215590408),(205,15237906878391454023718),(208,9224371956933029240979),(220,38388006873149807692054560),(222,102265387180181),(236,1026940575633997924),(237,10330604557878713065492),(276,15089819494550180372486),(277,1130524467044843668),(278,120960573808661),(279,169880385372198),(292,51177306242105847302383458256748167174),(301,810742502202318980),(302,1026915284316102788),(303,1026919682631049348),(306,2150190453584585897409895756611588),(309,89464348038143194538647559),(315,16644710416),(316,126455515512999),(317,126455112851590),(318,126455515504774),(325,139103590383803),(326,959367887847751827),(331,31435797822528365793714184),(332,8265100717857529208985),(348,1806001728584532012),(352,235),(355,19948161548430509430849540),(357,108211478896886720403652615),(365,15385147558008279416877),(372,37887460549781589250162963966414004372),(380,11806353092076257017881),(385,128452426897000134244352014),(402,17614096561584327188230061121174118446),(405,32038895664264827462058000),(431,1866130252360779871084523250941964),(470,314470019275912684102266372134),(472,1148554258851471495),(475,1108009767241474203),(476,9298023808193998979227),(483,1711436584052023325),(494,117268165960611931365933084),(496,307041168527758110209454997532),(498,8633945525139679756445),(509,8633927506343123763357),(513,864795044384989340),(514,828755250907390100),(516,1135011022027219100),(519,1724914395572043808),(536,15089914069593136472110),(537,17047224511),(538,1035950524204638342),(541,38388006895679902000398401),(562,67),(566,124836643967869845626306610),(567,887298196832829572),(568,896305396087570564),(569,950348591616016516),(570,124804368744580),(574,1459212463857246212),(575,1459221259950268420),(585,1026937276964839556),(588,626472017450425397762762178722),(590,1117010919047626854),(591,262474119257666047147430658054),(599,999917328669024391),(601,1035945575865442438),(612,38387896201692564689485856),(614,15053020595190753755202),(616,923326993851793540),(618,11400556238304780255240),(619,932334193106534532),(621,1013430876397641873),(622,986377388634980484),(623,1148555359906750654),(624,119860593524899),(629,38387453520386985663381545),(674,1013431975841890449),(685,1139548158973935773),(687,7261835529744121292993717613133828),(691,11363649242107861958661),(692,14757800630218742456338),(723,122060220711062),(726,123709488226454),(727,9408839397120100843670),(732,14093884496543492988990),(733,15827729787694776238094),(734,14094249317802137567326),(736,53174799354273754854976322392851423254),(746,2398355975300804935697),(759,572010483352567861),(782,1612345298226110505),(787,14094388902452215398462),(807,4686035998006323879974),(808,63639366426696328461942222926344003650),(825,222108194734179),(827,15436906723),(837,7859209291242790887558),(848,13208364209916567396422),(855,130857387475110),(857,1031423831812808851),(860,10957937993567776972841),(865,1932092071045439508),(866,572025878662881333),(867,1860038328989302809),(868,1391648023146627120),(873,1639370194458083372),(874,108202661339683947062591529),(883,1135037413527748780),(888,1648378493358686254),(889,1648386740299874350),(899,1144045712428351662),(901,8818611126460476784800),(915,16644784337),(944,30225949706249592599789572),(949,77078282130749907755303060),(950,9076816018191502762162),(951,1144052860663316666),(968,1540282755446259737),(972,572017632325673008),(980,140203706269886),(981,963869838073323654),(982,1589840494832894014),(983,1751936540138848260),(984,170432825442329),(985,1769950938648330244),(986,19647332235236435579551764),(987,1139536614974136484),(988,15237379929192538488851),(989,1823994134176776196),(990,1842008532686258180),(991,7748447747163028619411),(992,15385147558008749203476),(993,38387453479834795660148768),(994,1751958533056086060),(995,562996686222671901),(996,3547445),(997,9076816018191838306482),(998,1769972931565568044),(1001,3252489),(1002,3350793),(1004,3318029),(1005,2988723844902211919876),(1006,38388006895683750760792096),(1007,3481873),(1008,14352044320389790793794),(1009,14499618272979467206722),(1011,1585320401457348633),(1014,3449113),(1016,3514649),(1017,3547417),(1019,262463237744553761983627837444),(1020,3416349),(1022,3514653),(1023,3547421),(1024,3383583),(1025,4683326650489069047411050351887271777408286737),(1026,3514655),(1027,3547423),(1028,3456788386828941772213592664506104151971774468),(1029,1148557009912447198),(1032,3449129),(1033,3481897),(1034,3547433),(1035,14794766178158820032578),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035018123768025208995866),(1039,1819512527466643500),(1040,1842030525603495980),(1041,125359158239381),(1044,1176501089039917271056484411686916),(1046,169878909001766),(1047,1787965337157812228),(1050,139102180974737),(1051,4612100396326712680473),(1053,3137847),(1056,3547447),(1057,1878068121400131634),(1058,208915598762076),(1060,80273342496875),(1066,3547457),(1067,626473226449374387265144651796),(1068,1396172512689463318),(1069,31435871731117794966093862),(1070,3285317),(1071,3468402264857574055956),(1073,1585320401323024416),(1074,756685010740740136),(1076,1139547607808778304),(1077,1026900988382969956),(1078,14610298737421724516418),(1079,954843394345042004),(1080,864771401797632064),(1081,1134987379439861884),(1083,1139547059999326365),(1085,76473671809121789301661864),(1086,1143994578694602878),(1088,1878051627853299732),(1089,119996218156275477900427289),(1091,227053312294950),(1093,1396185707835727910),(1095,631425893670486598187381924002),(1097,257522661221316976362240917526),(1099,963850593599782998),(1100,1035908187637710950),(1101,3925075450783760369066426662912092687609217056),(1103,684627416702812184),(1106,30830486412040401280090116),(1107,3514721),(1108,1008886589873487968),(1110,810728206269186100),(1111,657604719426961424),(1113,12987449133546267705376),(1114,1860056471401144342),(1115,3481957),(1117,3383655),(1119,1139534415078768788),(1120,1616843949111681046),(1121,38388006895683750760775712),(1125,1643872141999194156),(1129,38884340957047103400135936313234882695),(1131,33551602663459632861003820),(1132,9408979012006949699732),(1133,1860053722890649650),(1134,127008693756039),(1135,391848905266298909),(1136,126034354072493372836585513),(1137,9335065928322052685958),(1138,123709823385695),(1139,125908377272456),(1140,125909182619784),(1142,1265544484197122068),(1143,1860038328989302806),(1145,77078097852481246535712930),(1148,209465488941153),(1149,68915560935102388437680265),(1155,85771571437601),(1156,12544348973408069525524),(1157,136354073264332),(1159,16711590041),(1160,1531345382561980498),(1161,125909182128261),(1167,12618969110132251762695),(1172,123709823770784),(1177,1400689310483333182),(1178,170430141308978),(1185,4685936921012739637289),(1189,1585320401457250329),(1190,188570405322774),(1194,127008022667411),(1195,14131746243216962732054),(1205,1585320401323089945),(1207,7748752081750438496603893685411872),(1209,1585381974309847072),(1211,170428396429350),(1213,623990997887383082222459519124),(1214,1391662868097286164),(1216,77078319213415081201500332),(1218,1139548159779242141),(1220,17114456240),(1222,123709353894045),(1224,130857253478605),(1225,9408893443614701092999),(1226,123709957546129),(1228,96722773445804001281450044),(1230,1945624866401779772),(1235,38387453493361538668937248),(1242,8707894651362471149736),(1248,828761848245551251),(1255,314474552710761668426827472944),(1260,8449437547607555735699),(1267,5111642645317146362009050959610009),(1271,170434436251698),(1272,117112081784853),(1274,9335065932722111774748),(1275,140204712960188),(1276,9408979023552426016954),(1277,14942340133497879494722),(1278,990910129816969369),(1279,7859141737249454235781),(1280,125908377272518),(1281,1071986467646464175),(1282,810733703222796349),(1284,136349240836228),(1286,123709958095055),(1288,140203236155558),(1294,981901280825409620),(1302,7261894951168312449307894763348000),(1309,1008926177124515936),(1314,1148555360645005502),(1319,15385134050510213890067),(1324,114362498097297),(1326,267426484283635801780595769380),(1328,4612122914324849532953),(1332,175926223011869),(1333,12618036870511105556559),(1334,2892057),(1335,1265564827914043424),(1336,6936804533563372576901),(1337,1720444885033271358),(1338,227057674985566),(1339,1540282755446382614),(1340,114860497212369227316109380),(1341,9408893426020367302818),(1342,1720444882952806462),(1343,3416421),(1344,1265563178176659478),(1345,28412966809682178847457288),(1346,1540284404713701401),(1347,1387155418501259289),(1348,869294245831483545),(1349,1148536116574019782),(1350,3383639),(1351,3383607),(1352,2547993),(1353,2287634973514098982932),(1354,3136225744846726570006),(1355,210015244755041),(1356,3416445),(1357,14056855885013754445856),(1358,7564052382712138514580),(1359,1531332180906229780),(1360,389300641935232441916208542080816939974673),(1361,1261055726567235604),(1362,391847256468660244),(1363,140203706269907),(1364,130857387704535),(1365,1265563178176782358),(1366,1589840493758890006),(1367,1544804497485185046),(1368,1540282755446104086),(1369,138003474981012),(1370,391848905736101908),(1371,170430141284405),(1372,140204712829133),(1373,1031430430090764457),(1374,1148539965200285846),(1375,3383679),(1376,3137917),(1377,7563957791726800871560),(1378,69824827531326),(1379,117112082432133),(1380,117112082702469),(1381,138003004956805),(1382,11363464594523139842073),(1383,126456656355462),(1384,101715093749800),(1385,1067452076055625780),(1386,1067469668241670228),(1387,136905707921577),(1388,139104798736604),(1389,140204712886460),(1390,990909030104211609),(1391,1535741218305245192),(1392,3121473),(1393,15101313244),(1394,16711688361),(1395,274854729019115366590001463342),(1396,1148557007965921461),(1397,29319919527919614859411478),(1398,38388006954232195318456352),(1399,1139536614571548829),(1400,101716973527080),(1401,2040039),(1402,3449141),(1403,16711590057),(1404,9408893446911222489250),(1405,12654934865557425012774),(1406,2548021),(1407,3416405),(1408,1589821251701587988),(1409,29319919527919614859722784),(1410,107599010100150317097787460),(1411,15973843089),(1412,11400380605617169367072),(1413,15348127970173423058976),(1414,1148557008569802909),(1415,101709120864280),(1416,3449173),(1417,115465033918161135642271766),(1418,1927609368179343420),(1419,123709354033357),(1420,101715093651496),(1421,140204713017532),(1422,122060220342407),(1423,1720444884831944769),(1424,3137857),(1425,15101116552),(1426,2629943),(1427,160950945671151468505186172948),(1428,12986944727088527310875),(1429,1112492474403037332),(1430,8633945523490613698722),(1431,120960574922900),(1432,869298094323605664),(1433,4612100396326377136148),(1434,15101296800),(1435,1387155418031357977),(1436,136905774579798),(1437,6198795141428650868776),(1438,1116976830227316788),(1439,139103590645948),(1440,139104060145843),(1441,262470492037476332793191841836),(1442,9408915966558156980386),(1443,16711868600),(1444,846777897163399315),(1445,959370087072440467),(1446,869299194305118377),(1447,968383332164452484),(1448,1148557008569761967),(1449,1139548159443738805),(1450,7748722306208515335563014614532116),(1451,120960709206164),(1452,4612122914324513988628),(1453,4685896380921659506710),(1454,1139548159443640477),(1455,76473192157747075364536482),(1456,1441256888481480736),(1457,38388006895683750760939552),(1458,1139527817807241364),(1459,13758939272),(1460,1053947328648847525),(1461,3416373),(1462,139102986543292),(1463,139101979771037),(1464,1031445275242299525),(1465,2793781),(1466,1535756613347213332),(1467,25692699239112873404039188),(1468,12581165904211053658180),(1469,257522057164249056065618214932),(1470,117111746961555),(1471,1396185707835703318),(1472,3800484180132679155720),(1473,3514709),(1474,17114800312),(1475,869295894495002760),(1476,725165861937872960),(1477,101166412488840),(1478,139102985756733),(1479,8634107674520225783943),(1480,1720444883154198590),(1481,139104194699472),(1482,1139534415682732237),(1483,15384967400829514850324),(1484,1148557008301629628),(1485,1139548159779184797),(1486,1144045712428294318),(1487,130855844028613),(1488,8634089650774794084512),(1489,869294245496037512),(1490,139104798605500),(1491,139104932823228),(1492,1139547610023428253),(1493,115465033918152339079282710),(1494,869294244422164616),(1495,703187724824897537175839735820),(1496,869295894495019144),(1497,9334921797191997825177),(1498,26296534932603932594405401),(1499,227052506890262),(1500,3121461),(1501,37783433305389451108917273),(1502,1391681012522254396),(1503,14020097521897922011165),(1504,9076816019291618558130),(1505,117111746961556),(1506,1720444884832075870),(1507,720660063086346385),(1508,1144045712428376238),(1509,38388006873149807557754918),(1510,1396185707835703334),(1511,1855518784765788192),(1512,4685765761686709780512),(1513,4686035998005988163613),(1514,828754151395762311),(1515,6789122481387425824901),(1516,2629929),(1517,139104060408019),(1518,125909249728676),(1519,1445724208050700348),(1520,13758922888),(1521,14295867528),(1522,1387154318989631508),(1523,1585320401457348673),(1524,9335047910074916995096),(1525,4686022481711024578582),(1526,1441221704109391904),(1527,1441221706257014832),(1528,1148557009711120606),(1529,4686022485557972975654),(1530,8634058124478226407589),(1531,1711498158918287452),(1532,9335106447525834768546),(1533,1720444885033271361),(1534,1878069772278267964),(1535,37783433305411993916112928),(1536,169328817643556),(1537,1878069772278399036),(1538,262473514794756239832709087236),(1539,12618144956902162448454),(1540,170428463489062),(1541,9335106447525364908189),(1542,107598235332395619655786537),(1543,38387896215219308503482400),(1544,95668787273862),(1545,109413085282471),(1546,3121495),(1547,3514711),(1548,2810167),(1549,1144044063160664238),(1550,1720513054888411198),(1551,9335160511064878760114),(1552,12544222866021097578525),(1553,74356870952116172952322182),(1554,1711437685778513980),(1555,572024229193990182),(1556,572025878662758438),(1557,37782916796576829731733536),(1558,15839387824),(1559,29319919527907518889558048),(1560,235299649404950),(1561,15385147574503101579341),(1562,869299193499615293),(1563,4612235510912603635741),(1564,19647332235247982129479712),(1565,19647332235247982129446932),(1566,15973613741),(1567,1544788004811014176),(1568,1400671166997774358),(1569,9298230998519091167436),(1570,101716705206406),(1571,1148555905367113890),(1572,37783433354935644885319712),(1573,37783433354935644281241632),(1574,3468379744108309430294),(1575,8117414155484147056661),(1576,572025878662783014),(1577,97318054715526),(1578,810733700538114069),(1579,37782326446705681365180436),(1580,567044848352607465658708041748),(1581,1531291499445788692),(1582,114860497212360430753120276),(1583,1531274456545517588),(1584,9298230998519090905260),(1585,1585336894333091872),(1586,940889140318006132845229064284),(1587,10330361346455935041553),(1588,1531305793096949828),(1589,1148557009710989502),(1590,108210298332288151586324518),(1591,38388006841633956014825492),(1592,37783433354950489835978772),(1593,15200680126069894455316),(1594,2941239),(1595,8633945525140149616802),(1596,1711436584052219964),(1597,15385147558010427047996),(1598,139103590695076),(1599,2531609),(1600,122408425186410819356295234),(1601,828761849185280148),(1602,11363577184513824161817),(1603,572003885477265433),(1604,4685909890618882236441),(1605,119688342092277903713206338),(1606,572010484694687769),(1607,66497856775238581375606917),(1608,1265547233580154912),(1609,1265564827779727392),(1610,1396172513494769689),(1611,125908511531215),(1612,16711999672),(1613,257522057164172478927826354196),(1614,1720444882952634419),(1615,2287567419519688425480),(1616,2793753),(1617,2810165),(1618,257506036793998641153001570312),(1619,3210116313278843133972),(1620,106390158035979087915786269),(1621,12987070831177568067609),(1622,3210102802481169088534),(1623,129756265054383),(1624,1261061227816362004),(1625,1535745066797285396),(1626,27808430166941764950343700),(1627,8412562077158187901096),(1628,6789163015433339715732),(1629,1261030437799796743),(1630,38386973864499874327928857),(1631,170428664692761),(1632,38386973855493775927328800),(1633,27808503967428858670661652),(1634,10921215611965601529864),(1635,1148557009711120574),(1636,16020111946448387969286152),(1637,170427859386390),(1638,1261083214357930006),(1639,117112081981461),(1640,1031448573777313925),(1641,1540278906014556182),(1642,4686035995257544867872),(1643,10330415389651463372805),(1644,4611978786491584528416),(1645,1711436584052031539),(1646,15790975927630359339028),(1647,9371909852130196578344),(1648,8523538517),(1649,16711491737),(1650,176475978768422),(1651,572025878662783005),(1652,1121489226686472340),(1653,11806208974137992675345),(1654,1873545279245434902),(1655,1400667318371532822),(1656,869295895300382880),(1657,136905707921561),(1658,806214160677085222),(1659,623979815286658158755778363540),(1660,1400652473018236948),(1661,2398355979149968146454),(1662,1400637077976170516),(1663,139103322087600),(1664,9371959420870940672028),(1665,11806353092076257116189),(1666,238052790951974),(1667,118211795779732),(1668,11806479192864883712025),(1669,1720444884831887425),(1670,13134568226422339821604),(1671,136905708019865),(1672,15973589168),(1673,292754868647698440),(1674,579414276066945884368210755729),(1675,7822122132367738052740),(1676,1139511872942645421),(1677,77077654945955001257967776),(1678,12544348966810663755796),(1679,262466865186185465618499870747),(1680,1144034165945630846),(1681,9076811512392852299974),(1682,127008694296791),(1683,1108003719121903763),(1684,5172593863207279797479064707793044),(1685,139654620504151),(1686,3468402264857574031380),(1687,15975024496765919461384),(1688,123709823754400),(1689,579423947584183263095891968157),(1690,314470321470415540720478142508),(1691,1396172513494843433),(1692,15101100168),(1693,7933059319581075726472),(1694,69827377684565),(1695,139103322087584),(1696,139104999669869),(1697,3481959),(1698,123709957988512),(1699,123709488226464),(1700,1013430327111319709),(1701,828750302903738501),(1702,170428463464473),(1703,47522051017481406482645613344060481540),(1704,1855533629716447300),(1705,1144052858179518559),(1706,7933032305682778628231),(1707,6936804533563037032601),(1708,139101979811997),(1709,1724930340168572950),(1710,846777897163235461),(1711,139105000005820),(1712,1108012517093875847),(1713,76471679362599595298521236),(1714,959382182505652377),(1715,1873567272162672702),(1716,1022420481855627428),(1717,140204511650014),(1718,1022418282630906004),(1719,968391031027835033),(1720,9408965512751396298927),(1721,15973753008),(1722,1067447680156934276),(1723,127008962699430),(1724,1720506457818644542),(1725,1148548762367180966),(1726,1013430327111630998),(1727,564565040962489157164750667929),(1728,1148541614467727510),(1729,14362534021),(1730,1441205211435089980),(1731,8301827554674377588872),(1732,4686035992509906690070),(1733,139101979713693),(1734,9335106449725394895010),(1735,12544348966810663952413),(1736,1108016365720871110),(1737,959382179284066437),(1738,1720444885033402430),(1739,127008693616775),(1740,1720444885033214017),(1741,9408947485158747242658),(1742,2040023),(1743,170430141308966),(1744,9408708773486836179104),(1745,71636529450430094686429320),(1746,15827450544176243048456),(1747,7047444454062500708488),(1748,846777897163571333),(1749,5132029054578151165235470724776096),(1750,136902083395648),(1751,4624934140076169162931527503552660),(1752,262468981064678267941168398340),(1753,27808430103891370167140360),(1754,990910129817165977),(1755,8458230325794783761826883509592132),(1756,76472970796818191319736488),(1757,1787965337627713540),(1758,1130538760830238870),(1759,10330320812410021150725),(1760,1612349146651205673),(1761,1585320401255964704),(1762,7822306782151550607506),(1763,13208337187768711561257),(1764,1013406683718885509),(1765,51509735027119074808493877274062405636),(1766,1540284404713824278),(1767,170428664791065),(1768,1261054627055607827),(1769,15532302638996890222600),(1770,12987070831177568526368),(1771,4685909893919564873760),(1772,12987079838376621940768),(1773,170428463235091),(1774,170428463259667),(1775,1148557008100319422),(1776,314466089898014508338383159316),(1777,9408956492909435797708),(1778,9408979024651467980990),(1779,103374594950228149008539670),(1780,3394583749617892139028),(1781,139102986404027),(1782,210015244632161),(1783,12986944727638081798161),(1784,990909030104211613),(1785,1053948428160475298),(1786,4021840609817492029444),(1787,140202162667727),(1788,9408979024651333779644),(1789,139102516822221),(1790,990909030104211589),(1791,981897982156210240),(1792,1720545490481061935),(1793,1396143375027191815),(1794,103366442524835),(1795,7674638256169058181253),(1796,1531345375045763092),(1797,1720444884831944763),(1798,1878069770868924493),(1799,14130629332913497522198),(1800,12987070831176964505632),(1801,208924121587772),(1802,1711436584052072507),(1803,9408965508355497582782),(1804,77078356106882335416688802),(1805,1720444884831576111),(1806,1108007568822427798),(1807,1130504673687797908),(1808,28412966877236173258014740),(1809,129757741736132),(1810,32039854998555396720312336),(1811,170432825614374),(1812,127008492937426),(1813,3099395315889445421062),(1814,1139542110049312935),(1815,1121518367436087446),(1816,114859759342597481028755488),(1817,15385147564608570695757),(1818,139102919237789),(1819,10330559509787811454981),(1820,6896281739058667973788143892611076),(1821,1459212464192790532),(1822,1639378441399312433),(1823,170437120507942),(1824,140203236393136),(1825,8458220421365709078737456965787716),(1826,168797668150216573936684183442075429158916),(1827,9335043396581295685780),(1828,9335043399330074755220),(1829,210015244607582),(1830,959366236432547868),(1831,107598235323386772811522116),(1832,47525620721578902731620967879788380178),(1833,1108016365720871127),(1834,140203236540631),(1835,108864805675144),(1836,115465402853049207104331808),(1837,11806488233050628382752),(1838,990910129817165981),(1839,869298094524858513),(1840,108312969494662),(1841,37782510824074424638218265),(1842,1288081174836748302),(1843,89464347758918367367462917),(1844,1148555359436914878),(1845,70730204196258027511496836),(1846,1396172513696170031),(1847,11437206528223762104329),(1848,175926222913568),(1849,1391629878721429524),(1850,15680200863405396246536),(1851,1112492474403037348),(1852,1396172512689307655),(1853,153933775577108),(1854,1860056471602470934),(1855,170427658059801),(1856,76170591758968490734878868),(1857,1148557009711014095),(1858,140204712624301),(1859,140204712566957),(1860,118211795656837),(1861,1715907196182986784),(1862,14021056788617746849869),(1863,269902968788186869195566759980),(1864,13288669265),(1865,118211459817607),(1866,14020462341507165143132),(1867,1026937276561686660),(1868,14905446628855839596585),(1869,981902380337037398),(1870,45641635600347819841929248),(1871,1400671166997897238),(1872,13288743047),(1873,13960265861),(1874,4686036001307006148633),(1875,1026937277233332422),(1876,139102986346669),(1877,31132238211055851418157078),(1878,959382182505652371),(1879,1711471770639106140),(1880,29319919527918515347783700),(1881,1932073379146440726),(1882,1148541614467260561),(1883,15384998935374231478297),(1884,292760366608547862),(1885,139104999022653),(1886,421967749342159459622477478531062644752388),(1887,8523395679379461947524),(1888,1720444885033402462),(1889,136905708019893),(1890,1148556458747240655),(1891,1148555360443285679),(1892,579420320474669516182225436829),(1893,2089209),(1894,828755243457372169),(1895,11806208974138261053457),(1896,140202431144134),(1897,1148553160413692102),(1898,12544240884268098854917),(1899,14020088513050138124341),(1900,106389051217826614702506001),(1901,6936791021115223023769),(1902,8449626707038980866180),(1903,869294244623491205),(1904,9335178524913900683425),(1905,1139534415078654100),(1906,139105000005852),(1907,1026929028479910053),(1908,125907840303268),(1909,125908041703600),(1910,1540298698834763798),(1911,631425893670486598186979205282),(1912,1724947384947671100),(1913,38388006895683748747452445),(1914,139102986404013),(1915,7785255666367503343748),(1916,3579082729299630096406),(1917,815235655193903188),(1918,828750302635262087),(1919,309514329740872988338164072470),(1920,8449491592453157060756),(1921,1108003719927357575),(1922,125909249466541),(1923,423388948346871828),(1924,28413151353713248545513494),(1925,1585320400987488321),(1926,129757876101284),(1927,129757876101316),(1928,1108003720128938134),(1929,1148557007496118429),(1930,1148557007496159389),(1931,1139547610292125880),(1932,1148557009912316094),(1933,869299194305118383),(1934,125908847075538),(1935,1148539963522293935),(1936,15839535280),(1937,708130115659372115452030590998),(1938,1540353673946374166),(1939,4612122917624860639254),(1940,15101313184),(1941,1531276106215890964),(1942,1540278906820018201),(1943,9224480049372071608498),(1944,169328817643540),(1945,18135842874288826065534996),(1946,120960574963845),(1947,1013431976714281113),(1948,12986944727638283100185),(1949,7268863942938726662278),(1950,170430141308981),(1951,10330415389651731947542),(1952,10330613566177009647636),(1953,12544222866020157857817),(1954,12655038445049581412374),(1955,8449559153044570308740),(1956,1535760461839351828),(1957,140202632265903),(1958,3579082729299630071830),(1959,436899747228958749),(1960,120960574529669),(1961,1013431976714305681),(1962,123709958095008),(1963,1108016365720846543),(1964,140203236540623),(1965,1148548761964372158),(1966,140202833731774),(1967,11363577191111095369757),(1968,1040449725517054102),(1969,125908377288852),(1970,125908376821907),(1971,1139540462862344349),(1972,9334921797191528063129),(1973,828755250437603476),(1974,1139548159443738781),(1975,8449478080004202143892),(1976,127008694263941),(1977,9335079445721360416944),(1978,1148557008569901229),(1979,1148557008301367453),(1980,140204712624221),(1981,139102651064525),(1982,140204712960220),(1983,12617996332616565071891),(1984,16711688345),(1985,1108003719927685270),(1986,140204444229813),(1987,4685909895569302102041),(1988,9187325324955051303060),(1989,3210116313278843166745),(1990,36875853429412795251048468),(1991,123709823385745),(1992,9187347846801680384148),(1993,1139534415078768836),(1994,7859141737249454194841),(1995,238050106392629),(1996,1144037465621381325),(1997,11843246591219194896409),(1998,117112082899092),(1999,13154451537),(2000,140202632405182),(2001,2398355985747843219478),(2002,11806208975237504303121),(2003,562985691106295840),(2004,869295894964731967),(2005,1878068121400131637),(2006,4686035995257544638493),(2007,1026937276561793160),(2008,170432825565209),(2009,238052790673433),(2010,11806479192865823432736),(2011,16711688373),(2012,8302034753246813757597),(2013,1261043631469543432),(2014,1108007568553951367),(2015,1053966022494265479),(2016,1013431975707672733),(2017,968375085693083783),(2018,175928370536496),(2019,1121518367436087431),(2020,2547999),(2021,423374102456385561),(2022,761199607497760904),(2023,1531274456680013892),(2024,66498779337645340180627590),(2025,8707894651363075236021),(2026,76473782525637571384910005),(2027,139104932896949),(2028,123709823778911),(2029,1878139039900123186),(2030,38387195238940657773453353),(2031,1139527817807241369),(2032,1139528917520195737),(2033,1387177408263856148),(2034,13893140616),(2035,720660063086346375),(2036,139102986592444),(2037,3468267136524231065622),(2038,833213764114645015),(2039,140202833797280),(2040,1441221704109490201),(2041,175926223011865),(2042,125908847075476),(2043,968373436022988947),(2044,120960574455955),(2045,127008023158934),(2046,1013428127551135879),(2047,127008962543780),(2048,123709823361177),(2049,1067478470241157318),(2050,10330568541177731350553),(2051,139102516814029),(2052,130857387614374),(2053,3791296842547965798877896812522907600360095748),(2054,15384967400829514850329),(2055,421967749342159461738097653846165642330116),(2056,8449455565305607004329),(2057,626468995135876361187879043229),(2058,1076486769141743812),(2059,1121513417351659673),(2060,1148548762367180998),(2061,136348636086288),(2062,140203236311206),(2063,887308094182588581),(2064,71335072983966311997833381),(2065,8707894651363075195048),(2066,1139536614571540648),(2067,1008928926910300366),(2068,15385147560759206117436),(2069,981897982155882520),(2070,959366236768223379),(2071,1860038328989499417),(2072,76473782516625421978943650),(2073,1261037034668236822),(2074,6789194545579406041221),(2075,14020088513049064284205),(2076,1468229559052197894),(2077,115465033918153988346748950),(2078,170980367065173),(2079,423386199433396277),(2080,4612122915425703436310),(2081,37783433305411992103944221),(2082,1441187619047702557),(2083,8301827550826086908040),(2084,1261061223655587860),(2085,1116972981131706408),(2086,140203236565207),(2087,10330361346455935025169),(2088,140204712763580),(2089,950360688592978068),(2090,123314344747336099095494722),(2091,1139536614907093149),(2092,136904567333012),(2093,139102516584605),(2094,1139536614974202029),(2095,170430141186086),(2096,125908511531156),(2097,1148557009174192318),(2098,140204712976574),(2099,2150158273189152981948456065581074),(2100,136903627546777),(2101,572024229797994543),(2102,567044848352715553701045698645),(2103,1873545279245434905),(2104,2056441),(2105,170430141087763),(2106,139103590383780),(2107,14093884498193632993367),(2108,136902083264576),(2109,7932928713543084351635),(2110,215421516030267306864873218052),(2111,26296571781038489540403204),(2112,139652338819167),(2113,1116978477884252253),(2114,122060220211335),(2115,170432825843750),(2116,1540281106178916377),(2117,815249400095998013),(2118,2576128491667288936085707345477676),(2119,1261055728781828104),(2120,1585320401457225760),(2121,1116979029519540358),(2122,210469454010749894714980565017),(2123,8276094660117651752209828521984032),(2124,20605184100368234344513846969725632540),(2125,8412679160296561352741),(2126,76775497444674020832575662),(2127,130855843766437),(2128,7859141725703172726934),(2129,19948751844240868136501252),(2130,136905774579814),(2131,3468379745756368805908),(2132,3468379745756368838681),(2133,16980492493),(2134,262470492037476332790507159556),(2135,122113314174702019414401056),(2136,9408978994412616089624),(2137,7121298999746992775313),(2138,124833028351989302738337814),(2139,130881457479341632779501590),(2140,76473265962750964663812252),(2141,11363649242107862130708),(2142,1387164214124421140),(2143,93094113860532469279948820),(2144,995408230879887496),(2145,959382183109771397),(2146,828759099802173573),(2147,139104060407987),(2148,954848886466486293),(2149,1013430876397641881),(2150,8744747577974843482260),(2151,3468379745758583398420),(2152,163423802254450953630540414980),(2153,119687567288493311217205314),(2154,170978420686877),(2155,292766964483596310),(2156,12987070831177568526401),(2157,120960574496901),(2158,990909029970133125),(2159,1396163717401845785),(2160,1540300897388216345),(2161,1950128464149880880),(2162,14130777969297078075414),(2163,828750302635253896),(2164,1139540463197847709),(2165,13134550210374361653293),(2166,1396172513494868009),(2167,1950115267661439017),(2168,63473212974271282552515532387802103852),(2169,1261021641035620360),(2170,1531332181376016404),(2171,1950072384023330824),(2172,4686035996358532931609),(2173,11474329710398611537961),(2174,3800308535349970542628),(2175,11363649245956354228265),(2176,12618144956902162350105),(2177,170428463538214),(2178,2150098845719447346883892655210500),(2179,107598235323386772274356229),(2180,2150098843603384418182525842767876),(2181,15089828501747556081668),(2182,96718677692073663508422681),(2183,15089756444154457636868),(2184,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753632,get4 s2753632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc2889c55d1865 0x10a48764b71826a 0x12de25b8696a22b 0x1c5288bc0911645) (w 0x1c6c35151198ab2 0x55c5588934a237 0x17846f7511d8c46 0x447e546911c9bdf)) (q (w 0x3022890c159105d 0xb2a891c4410502 0x4bc0c642cb84de 0x12429a8b42a24b) (w 0x428610890a0a24f 0x20ba894c20d1f49 0x126c2cb512b8226 0x15ea896d10b0f7a))) (q (q (w 0x3b02727c4791c9e 0x44be31885930a32 0x17b2898c20700ed 0x1dd240bc817113a) (w 0x11e42bd51338d9e 0x41cc35e90aca26b 0x3d5289bc2691b82 0x1e5289cc2190c0e)) (q (w 0x1d8c4b4513b882e 0x44f659f8ee507fe 0x5c428b80211809 0x13b453b8f2b0b2e) (w 0x3cae2ae857d0afe 0x44fe12083cb06d1 0xae61ef82b9108d 0x18c43ab91130999)))) (q (q (q (w 0x9141b443df8c56 0x11489848478792 0x44ce1e89132a263 0x36ba8a0c5530975) (w 0x36be1c6812907e2 0x118a8a1c6d70e31 0x42c44a4514587e6 0x36ba858c92f128e)) (q (w 0x1ef482a4daf8422 0x399e00e8e66a28f 0x236e36086bf11b5 0x451218ec31d1035) (w 0x382a8a2c38d043e 0x1d742664e0b8ebe 0x14663cd87970a32 0x9041a5823b1011))) (q (q (w 0x1d7c1d487969013 0x1bd433a9018a293 0x227442e847ea297 0x21b223fc4ed0bda) (w 0xc722f6c5e50bae 0x181c4af431d8646 0x1b5c34b4323946a 0x22764fa89de90bb)) (q (w 0xc7417982c70525 0x27d6232882f1036 0x99623282650522 0x15f42bf84ed0ec1) (w 0x453e0d5843ea29b 0x1dca8a8c6f31b81 0xe341be51538e3e 0x2fc41d98b44a2ab))))) (q (q (q (q (w 0x8c4173872b1b36 0x357c36b885d0d1e 0x40025a2c2c10ec6 0x1b5c7b351578c0e) (w 0x456e0338294a2b3 0x457611d83d506d1 0xe0c134878f08d9 0x1bd426f446d870a)) (q (w 0x25843038a36a2bf 0x13bc36951618f0e 0x19d437a86aca2c7 0x9a435351658e8a) (w 0x459e31985ec8d4f 0x376a8b4c5290e1d 0x34a422e4ddb82a6 0x34a6160838d043e))) (q (q (w 0x110a8b5c6e504b5 0x29ea0d8c1b50362 0xb0416641b58582 0x234e16088d2859b) (w 0x318253dc2c11741 0xb046054ba18582 0xfee16083fa9817 0xf92630c2c118ed)) (q (w 0xb0462143e58582 0x2da61608b689887 0x2fe263bc2c11b19 0xb0468a4bf98582) (w 0x2e160800a9a2b 0x2d7a6c6c2c11b55 0xb040084b5f8582 0x5616080148023)))) (q (q (q (w 0x12624c9c2c11325 0xb0447944998582 0x36ae1608ec891e7 0x37ca764c2c11ddd) (w 0xb0468d4df38582 0x38661608e189a37 0x39aa57cc2c115f1 0xb045c74e6b8582)) (q (w 0x3bbe1609030971f 0x404a596c2c11659 0xb047df50138582 0x2fd61608bf49f7f) (w 0x34ca4c0c2c11301 0xb044474d338582 0xa1c713831c8583 0xa1e232882f058e))) (q (q (w 0x22b2163c3f108b9 0x119483e431d8016 0x389e209881e911f 0x459a1eec7c507b9) (w 0x38146c65031905e 0x459e00a8872a0fb 0x45b62a4853d1a41 0x2c00a80111131)) (q (w 0x45c63748716a2df 0x12fc5d185010dcd 0x2e8e1a085530e32 0x45ce1f882191661) (w 0x2e8e5d184950b2d 0x118423183ef0369 0x31840da845ca2eb 0x45d68ba832d066e)))))) (q (q (q (q (q (w 0x11dc8bbc0911a71 0x34e44118662a2f3 0x944780517b8aa6 0x45f636d81b49e03) (w 0xc7600a80110639 0x117423183370369 0x1b2c757837a866f 0x3abe34986970e72)) (q (w 0xfcc7028e191699 0x2c00a8864969b 0x6d459684609c33 0x45fe19b83f707ce) (w 0x1a128c0c60715b5 0xd544fc51838ce2 0x461e1bb91858e5e 0x165a8c4c3cd0ef5))) (q (q (w 0x55c6cf8ddb221e 0x18cc31684cd082a 0x2c0089166a21f 0x9241688440a2cf) (w 0xf2440f518b86c2 0xf4c4a7518d877e 0x46461098404a31f 0x464e49d810b138d)) (q (w 0x1a1a8cac47710b9 0x65441746878ce2 0x46141bc519790da 0x444497519984a2) (w 0x45d28cdcc55124e 0x125488b519d8432 0xcbc19c82cca33f 0x2e6a8d1c2ad2343)))) (q (q (q (w 0x14a43d151a58e6a 0x191a8d3c4b30a4e 0x46a66358cc70a56 0x2fe28d5c6fd0e2d) (w 0x1e1438c91ad8616 0x46be36e854b2156 0x2fe48d086fd0e29 0x1e0c3c284f907d6)) (q (w 0x5a8d8c7630dba 0x46ce00580150022 0x12fa40ec7591039 0xc645b051b58102) (w 0xf24122836096c3 0x46e62f6857aa36f 0x164a70cc0111c31 0x143c266519fa33e))) (q (q (w 0x19646ec90912216 0x11a431081690212 0x442e8d283769bb3 0x46961a090151ae5) (w 0x94455d8b2d0565 0x9c403e82a8a377 0x3e408487bca37b 0x2fe418382a8a37f)) (q (w 0x226c8758444a383 0x19c43cd86ed1a6a 0x2bfc3388e4e888b 0xffc885489b94fe) (w 0x46460949190a217 0x470e4b281051289 0x28f28e2c477097d 0x4144a451c78c46))))) (q (q (q (q (w 0x32e44a251c992d2 0x36262ae8d889973 0x472e4ae81051275 0x229c53b8dd90b25) (w 0x12f26ecc55d182e 0x2baa8e6c549090a 0xb741ee51cf83f2 0x13b62768816a3a3)) (q (w 0x157465485df1601 0xdce1b991c09603 0x1d5431a8d5b1a15 0x470612687b69ab7) (w 0x242a8e9c6f90d59 0x3f042a191d58bea 0x412a8ebc66b0cce 0xdf415791d98242))) (q (q (w 0x2e828edca7104fe 0x47528eec6fd065e 0x477e7aa8fc11d8a 0x190431d86051215) (w 0x475e8eb866d23c3 0x15fc650cca11545 0x38cc88751e38aba 0x4245478a8d205e)) (q (w 0x3fcc3da884b109a 0x7c420a814f0aba 0x2bc1818850a21f 0xc64374804904da) (w 0x1b34790870f1686 0x2be2a984150d96 0x412c03184770981 0x3cc090827d23c6)))) (q (q (q (w 0x251413f837d23b6 0x1b4417430394e2 0x376c847881b04de 0x21043f980491b3e) (w 0x8e434288b910aa 0x294433880af0606 0x25140f8841508ca 0x30f46234049a322)) (q (w 0x248402486f51ad6 0x18cc31691df042e 0x27a43b886790c2e 0x1262a98997233a) (w 0x111c8478ecd1b3d 0x225442587e91082 0x10540a78a77205e 0xaec8ee40af83e2))) (q (q (w 0x1dc433c80af0092 0x25144cb919d13d2 0xef41e183d12322 0x27a48c88945221e) (w 0x29944cb8465233a 0xcfc49040499a7a 0xc0e0ab8dcc815f 0x473a428cafb1e59)) (q (w 0x410451e4dcd8c46 0x84468d4ecd8282 0x265c76689e902c2 0x9c41584ecd8b22) (w 0x55c6e6519d865e 0x32e28e7c55d1b9b 0x2bac07981e503e6 0x3b340ab86231a5a))))))) (q (q (q (q (q (q (w 0x15740248a3d0bba 0x3472024cd3d14ca 0x32e60fe8cb39966 0x251468e81fd1941) (w 0x32864b2855d2386 0x11dc24a8e4319d9 0x2442ae91771646 0x25942f48ca102ae)) (q (w 0x19c5468ba299db 0x251468e816d10fe 0x79410f81572386 0x157467689e922ea) (w 0x29943b88679132e 0x1244b285e91a7a 0x2e8c7a78a3c9747 0x157402489650bd2))) (q (q (w 0x2e8e37f87148093 0x33b65fc8781065e 0x25948e181fd1969 0x393c28c4e43928a) (w 0x1c6c3de8aff14fe 0x33043cb810f1146 0x32a46eb86210ca2 0x177c2ae84171602)) (q (w 0x3d1453b4e4f840a 0x2d744b24ecd8c42 0xac25aec5cf0bbe 0xcbc0488d731c5a) (w 0x2992716c99717f2 0x38b456d87871ab6 0x22348bc8db69ab7 0x208c8bb4db794ee)))) (q (q (q (w 0x185c31a8a65230e 0x242c2a18ced1b6e 0x356c2e785f30c06 0x33b621c8679132e) (w 0xef41ff91c30f69 0x173c7214d5b928a 0x29943b18adb1736 0x25140f88d5b158a)) (q (w 0x10540ab855d19da 0x1bc2676ca63147a 0x37b47058301088a 0x7e420a8adb14ca) (w 0x206446a896507fe 0x24040f18f0b0a2a 0x21544038a7f1142 0x173c2ef85db0ba2))) (q (q (w 0x22544468a8d182e 0x188c0fc8a7715d6 0x15740ab841519da 0x35ca222ca6308ca) (w 0x29dc60b89011af2 0xd0453284290c6a 0x27a451e8157169a 0x2d744808c1c8de3)) (q (w 0x79453b8aeb182e 0x116c59886210816 0x15745a6834114ca 0x7cc5754b3187e6) (w 0x33b64a2855d183b 0x298c3788b3113d1 0x12422281570de3 0x327c103901a8093))))) (q (q (q (q (w 0xaac130841500ce 0x9fc1fd832f0566 0x1645044445932e 0x468409082b30556) (w 0x1114808837d14e2 0x9444cb9191128a 0x1fc460b8f2a888b 0x2cc641c883f15fe)) (q (w 0x1f41578063222d 0x46444bd812d1412 0x10e4359877104a2 0x1114650497b948e) (w 0x55c51e8a4712f6 0x25ee0ab9040888b 0x2992222c049088a 0x265c10f91751a7a))) (q (q (w 0x36de0948f6e9af3 0x17746db8f4d12c9 0x35e62ae8d79147a 0x265c13f904b2375) (w 0xfc41be812114e2 0xd5c6e24db784a2 0xdf46b483750d2a 0x31c43bb86cb077a)) (q (w 0x19c8dd46958aee 0x29948ba81e502da 0x2e0c47a86950eae 0x25948e185e91a3a) (w 0x9444cb855d22e6 0x33b234ac945148e 0x1a5451e85dd0c46 0x27a40248a471af2)))) (q (q (q (w 0xe0a222c157088a 0x2d4c4f484171662 0xd2439a8a65128a 0xdd456d80f30252) (w 0x1a5630383ff06fa 0x173c1bc87351dc9 0x15fa638ca4704a2 0x29dc4468aff232a)) (q (w 0x157463880f30c6a 0x31c65238a6304a2 0x291c1288d6d18f9 0x3cc31a8d2c9a3b) (w 0x31c65318c711a3a 0x242c30186e3218d 0xde48cc86410c76 0xdcc78f4d1d84a2))) (q (q (w 0x1b8c13889930552 0x94456d878317f2 0x129426143738ec6 0x17cc301890b0a7a) (w 0x4b4504807d06e6 0x10e46388a651a3a 0x291c3598a63132e 0x2aec596914486e7)) (q (w 0x291c4cb837313d2 0xd241ba437394c6 0x2cc420a8d5b0706 0x470c4a2896503fa) (w 0x40d418682cc98e3 0xd5c3c2813d0dca 0xdf41ba845b0e6a 0x27a41f98abb165a)))))) (q (q (q (q (q (w 0x15dc34a837318e2 0x291c128899708ca 0xffc6ab437394c6 0x25942ef8f4c8d2b) (w 0x1a56128855d0d2a 0x1b964b285df1c85 0x15747668a65161a 0x259255dca63148e)) (q (w 0x188c67685df1b6e 0x28f434a8abb13d2 0xdce5318a4706e6 0xdca34ac7b70599) (w 0x126024844502ae 0x124c29384d30c95 0x45dc88b85530cc6 0xdcc301849286e7))) (q (q (w 0x46c42494373a2ee 0x35a434a4445a2ee 0xacc1828bf92022 0x9440488695855e) (w 0xb341aa8eda8f6f 0xfec1be4abb87f6 0x177c7a74b2d8252 0x9445c5869498e3)) (q (w 0x1263a980488d2b 0xe0a676c261055d 0x44c47964d1d9072 0x1fc460b816f02e2) (w 0x43dc44a4d57829e 0x4140fe91e29af3 0x126c13788929b6f 0x393c0ac8aea9b8b)))) (q (q (q (w 0x15742ef80fd040a 0x14fc8da4ded8c42 0x1cfc56b4e2d894a 0xd5412582cc9db7) (w 0x3772785c37706fa 0x3c7e3de8d57107e 0x2bea7a6c4171589 0x3914896849b04de)) (q (w 0x42407c855d20aa 0x32d257dc5d10bb6 0x53c7664e458bba 0x404610590a69edf) (w 0x52676c23919d9 0x15ea81ac5f50c0a 0x1d4c4e84b7996f2 0x188c60e40498092))) (q (q (w 0x15fc00f8ade983b 0x46fc78f847b16f6 0x17942f684cd0fa6 0x15740a78dc50ce2) (w 0xe2c7a689e88fa7 0x30c256fc0490726 0x3e2c6ab8f1f00a2 0x133440b87d503fa)) (q (w 0x157423c847b0af2 0x3cc8534051829e 0x35ac103837b0c2e 0x28441fd8c471242) (w 0xa7c150832f0686 0x27a437a8d73187a 0x154c1c989970716 0x4243678dca853f))))) (q (q (q (q (w 0x2bfc53f857f0d06 0x3cb444a888d1082 0x15746e287d3092e 0x1f5633885d7029e) (w 0x1f5424b8579194d 0x29440f884150fa6 0x9fc65085d7053e 0x291c4a2838b13d2)) (q (w 0x15e61c98a65147a 0x2fe48d086fd1ae5 0x15e45318adb07d6 0x299451e89970b9e) (w 0x212c51645798726 0x20f4547881f1a86 0x3e40848dcb0f76 0x37a41e183d11b8a))) (q (q (w 0x294488781f1082a 0x390c5328a3d053e 0x53c1c589e90af2 0x15741c98a47128a) (w 0x1f4c7bb8a628fa7 0x27a42ae85791c86 0x28f44a2814f0716 0x119456f839314ca)) (q (w 0x15e6024827f1632 0x53c2ae85dd1839 0x9fc58c89450fa7 0x1f562bc80490726) (w 0x299240bc8f50ee5 0x298c1ff8ecd1ef2 0x27a42bc86e50faa 0x2c644a2814f0716)))) (q (q (q (w 0x1574024839304fe 0x53c2ae8579183a 0xe4c13f8b19128a 0x53c6c445798092) (w 0x371481846e5928a 0x1b94532829f14a2 0x27a4650814f0aba 0x251408480f90716)) (q (w 0xa7e1c98a3d0726 0x9fc490901b1f99 0xdec04491d88dcb 0x11dc24a83bd0982) (w 0x81c8f18ca70f6a 0x9440a7827f0dca 0x29423eac9451942 0xd243ea4a118d5e))) (q (q (w 0x2cc41c3838304c2 0x19e40a78465053e 0xe4c4a2838b13d2 0xe4c1c589e9082a) (w 0x1b9410385c0853f 0xe1c1c182610692 0x17063f9884110aa 0x9444a2814f082a)) (q (w 0xc6480d82ac8dcb 0x9fc2218441040e 0x28b6010857e8fab 0x1b9444a4adf82e2) (w 0x27a40a7829f14ee 0xa7e1c989450716 0x3192372cc9102e5 0x1f525bdc3490e3e)))))))) (q (q (q (q (q (q (q (w 0xe0c13083492116 0x1f5642a8841070e 0x23dc2bd84771d5d 0x30c612887d51112) (w 0x3cc2be85c11111 0x9440a7855d1862 0xe4c4a2838b13d2 0xe2c4f4829f082a)) (q (w 0x3cc618429f8726 0x53c2ae820b1c8a 0x3af445245c18bba 0x3cb45bd8e31123e) (w 0x1fcc54688f502e6 0x21fc5c188551082 0x30aa47ac14f1112 0x139427787392116))) (q (q (w 0x15ec23b8c050d26 0x1704206841311ea 0x3cc07c81090c3e 0x17747938e4515d6) (w 0x11942ae829f0416 0x25140a7838b13d2 0xa7e12886790726 0x17062e78aef14c5)) (q (w 0x25940fe8d5b167d 0x298c4a2814f0b82 0x415c72145c18b9e 0x25140a7855d0b82) (w 0x170620a8a3d14c6 0x1254299904b0985 0x1a4c796865b0916 0x1ce41ab88951156)))) (q (q (q (w 0x53c13f837b0faa 0x32d23eac20b04a2 0x356c7bc87d501e6 0x29941058a630aba) (w 0x25140a785c11d9a 0x27a42bc829f082a 0x12458c838b0726 0x3b2c4ea429f84fe)) (q (w 0x170610b8f528af3 0x1d2c39f8ac513a9 0x26f420a829f13a2 0xa7c02489d10732) (w 0x2fc41898eee8093 0x87c2a98a7a853f 0x11d23ead177222e 0x1a5463e808500fa))) (q (q (w 0xc2359c2510d66 0x1d145f840319b06 0x18148ea48f58e02 0x1bf41978d72958b) (w 0x1b64241869695df 0x30c6320890a96f7 0x2fe46af4c658c76 0x1c5a577c76315de)) (q (w 0x2aec39386fd065e 0x2aee74389971c6a 0x1bf4158830d0f51 0x461c1f58bf92342) (w 0x2b43de4c918722 0x145423c8e25099a 0x78c2bd86530332 0x201c57f88a103be))))) (q (q (q (q (w 0x22544468a8d082a 0x43c648861714ee 0x11942ae80f301fa 0x1d8c5ae89970872) (w 0x34b2056c2050122 0x1d8c5ae80ad0c46 0x1312056c965148e 0x29c45a487272096)) (q (w 0x39da650c27f1c6a 0x1bf45d04d5784a2 0x77a6adc3e507ea 0x180c18e4d898326) (w 0x11424f4dc58be6 0x5c453b85970c62 0x372e2ae87eb111a 0x1304262851f0965))) (q (q (w 0x3abe37486ae9c8b 0x444674821312d1 0x15244854ce981e6 0x21543e4918a9e3f) (w 0x19cc16582289e9b 0x350c60b881906c6 0x2dac1ef88432226 0x20f441f86310c56)) (q (w 0x105c1c18b5b1072 0xd2c1e6855d0eae 0x1fc45c18f2a87bf 0x18c64158833151a) (w 0x4622339c72b0d25 0x2a6481483610d02 0xd2c2ee83cd16d6 0x3de62ee8dcc9e57)))) (q (q (q (w 0x18846128c1514ed 0xd8433e8774982b 0x19f65b58a991086 0x2c025f3c62317cd) (w 0x55c7664f8b8222 0x40c65b98f5e9f9b 0x40fa820c30504f9 0x422e3119055882a)) (q (w 0x18c41c28ced166d 0xd2c0858a071662 0x17942eb8b4299db 0x232e46586d2a18f) (w 0x20e283bc6e920ed 0x15741ef83830cfa 0x105c1a58757079a 0xd2c8188d8e87bf))) (q (q (w 0x445c53d91768cfb 0x19f44b282130aa6 0x15740248a6313d2 0x298a818c945147a) (w 0x40c64f4903112f6 0x11404e85390195 0x21d442389210096 0x301410b882f0fae)) (q (w 0x165c7aa85ed0fc2 0x2ac41a786170c66 0x1f7c1b483630052 0x175c5b58b97151a) (w 0x1fa43f785cf0bca 0x7c40b78cb50fd6 0x281c2ae8cb912ca 0x52451e810b079a)))))) (q (q (q (q (q (w 0x27a48188a630092 0x1244f4903114c2 0x1f5451e404594c6 0x8447d4409d928a) (w 0x44442089650712 0x55c53b8d2d112a 0x2742ee86230696 0xd040488bb104c2)) (q (w 0x251421c827f161e 0x32e0228a630092 0x32d229cc1ef1241 0x25943eac5e903ce) (w 0x1f7e1de8a868faf 0x29dc60b89011789 0x29943ab81490c6a 0x3d543d0845e8fc3))) (q (q (w 0x1bf44cb8ac507ca 0xd04085855d0fae 0x32cc4b247d78292 0x5243eb81e50432) (w 0x35cc37487e11312 0x1f5e1a0810b0aba 0x3a423f0c54b0e31 0x5b4329849500ce)) (q (w 0x52431181f3150a 0x21fc57f8a8d1146 0x1f5c51e85dd0afa 0x42c0228a630aba) (w 0x3e5a022c0490196 0x34b465a888903a6 0x524085855d0afa 0x1f5e31d890a8197)))) (q (q (q (w 0x1194498815707bd 0x2adc31a8e9e87bf 0xf7e1ef814f0852 0x42c423c3cd1569) (w 0x1241ef894913da 0x3ca21efc04519c6 0x55c41f8c171e4a 0x5ba43ac34b126a)) (q (w 0x3b2c0224bc583e2 0x53c65a43df87be 0x20e42e78880980b 0x32ce5b58f5e9103) (w 0x5bc3f48a8f1e79 0x42c65cc14903e2 0xf7c4f589471d23 0xf7e022804919c6))) (q (q (w 0x3e5e0f884151529 0x9fc7d4cb0f0ea5 0xcde1f28336a063 0x1160228ae507bd) (w 0xf7e10883e508c5 0x43de43f8a8d0605 0x118219bc211066d 0xcde19b842f065a)) (q (w 0x437a887cce31291 0x7cc71051138852 0x44b60859117829e 0x84419b51318c42) (w 0x44b6311912c866f 0x42b624d84972159 0x28f2757c4951d5d 0x32cc41c5173a116))))) (q (q (q (q (w 0x15ec39391c49967 0x15fa8bac5cf0bf6 0x2bfc1b2914d0052 0x3a7c49a514d96d6) (w 0x461e0ab86231d3f 0x1f0a4a6c94d14ed 0x181c79b5191863e 0x435a8cac9651e6f)) (q (w 0xd2c79b89650796 0x185c4a280450092 0x180c4854f37947a 0x148c48551998be6) (w 0x34fc333866b0be6 0x45fc6954523947a 0x9fc4f48b0f043e 0x3cda695c945132e))) (q (q (w 0x11451e8d2b02ae 0x9bc24d8cac9a57 0x34ae3118d2a9e6f 0x3a7a5bfc34b16fd) (w 0x34ae69580490696 0x259274fcd3f1479 0x2744f44f699ed2 0x467a695c1571a56)) (q (w 0x15742bf887f151a 0x1b7c1665179a2f2 0x2bfc6108f68a33f 0x3da62ae8a77111a) (w 0x3c8a713c40d1c4d 0x46846574f238366 0x30b28dac3ed1816 0x1b5c8da828b2342)))) (q (q (q (w 0x34ac8458048a38b 0x18840ab8f68a3ab 0xcde4cb833714ca 0x3c1e2ef86231e0d) (w 0x2c3c19b89650222 0x251469591d513d2 0xcde022804904fe 0x13b2695c635219d)) (q (w 0xcda276c62d0c66 0x2a1a7b4c0491d22 0x102c61a51d587aa 0x3d4c29c91e2986b) (w 0x281c0d4821909da 0x13b62e78617147a 0x10945b591d5103d 0x2a543f589fb083e))) (q (q (w 0x25940f390330bce 0x281c3b880cb09da 0xae2065c14f0216 0xbec0d983a905b2) (w 0x1f241c28a87166e 0x34b44a688951082 0x53c06590a714ee 0x42c02287710696)) (q (w 0x3da44f48049066e 0x177c0ff8cb48367 0x102c057845e85f7 0x429c4a681e50412) (w 0xbec4b283f90c46 0x27a40d9834b029e 0x157419b810b1ed2 0x2532022c0450092))))))) (q (q (q (q (q (q (w 0xd2c20b80af82ae 0x124a0d9c6350092 0xa941538c7d19fe 0x154c5918ea30976) (w 0x13b63288518866f 0x1e1a29cc1491789 0x3b2c88745e79816 0x12474881b3008a)) (q (w 0x19461188c7c8367 0x22543c387c90fbd 0x157469685950b9e 0x2a5631a89fb8216) (w 0x40c45e2c74b0e52 0x1243a9827f1fda 0x437c4408eee9ea7 0x1e8c3d3840b0626))) (q (q (w 0x1d8c39f89fb0c2e 0x25d47f68f5313da 0x40c408587530732 0x1262ae827f0092) (w 0x11ec440c8bb0abd 0x1ae41b28c9b1056 0x3bbe1a582410ce2 0xa1a404c23f1011)) (q (w 0x1ae4149855f18ea 0x9a41a582411286 0x3da60ab8c4c9ea7 0x313279bc1591e6d) (w 0xc1c5af50318c6a 0x47661fc8984a3ab 0x15f28edc4291299 0x2bcc49f4b7596ea)))) (q (q (q (w 0x3da28eec7530736 0xd2c8efc2690c42 0x2ea48c951e58aba 0xd6c8cd83f923ca) (w 0xa1c5c18a2c9753 0xd9414882931066 0x203c87684211012 0xd2c232914d1072)) (q (w 0x40c2143ceef04d2 0x3cdc5d4828702a6 0x4774134855d0696 0x28b63a98b0f0736) (w 0x15741a591df1345 0x199c30b8f689753 0x2ea44ef889d1712 0x15741a5811112a6))) (q (q (w 0x268c4988dad04d2 0xa1a44ec049145a 0x3cdc3108c4d02a6 0x2e26134855d0696) (w 0x15f42bf81af08fd 0x2dac57f80e506c6 0x41cc62688390c56 0xd2c2ae800102a6)) (q (w 0x22747778b89050e 0x268c6d68f3704d2 0x1dc42ae834b145a 0x185c05740018092) (w 0x1c043d28bf10816 0x2b6c5f4873f127e 0x1d8c1ad919b07f2 0x205444040af8696))))) (q (q (q (q (w 0x90434288b91162 0x46a2072c34b0ce2 0x24ac49e8f75036a 0x17ec3b189850e7e) (w 0x2ba143c3f915b6 0x2c6c365811301ca 0xd6c8cd828707f2 0x185c81f40af8b22)) (q (w 0x2bc49642878816 0x24f41de8d5e815f 0x1d8c3e490bf06c6 0x112c160447f8696) (w 0x22242be85cf15b6 0x1cfc495855d08fe 0x1244a480af170a 0x31aa057cf810002))) (q (q (w 0x11fe3b187a50a56 0x2bc440cecb13d9 0x357c43d40018002 0xfcc7618729015f) (w 0x1247c0892f071e 0x19e4569489d8002 0x2e262e78b5e945b 0x22745d4c8691379)) (q (w 0x82463340018002 0x8543f9890d113b 0x42a453b8951112a 0x413a5f4c1e5029e) (w 0x44c40004c678412 0xd142ab91709b5b 0x1c8c44e890d0d46 0x9a44778c4d0fd2)))) (q (q (q (w 0x11e42bf4f69829e 0x20cc5b58b831b96 0x2cda6e5c241166e 0x20e45988b6b0482) (w 0x42c0a790df2063 0x42c2ae8dcaa07f 0xa0c0b84dcb829e 0x313444a8b370fe6)) (q (w 0x53c1a58a770c62 0x29da827c10b0aba 0x11b43f44d799af2 0x8ec141882102e2) (w 0x10842138385166e 0xd2c81f8b310c62 0x413c085855d029e 0x1a441fb901e88db))) (q (q (w 0x1b5c80fcd5f0d1e 0x53c4608f68a09f 0x2306310855d1396 0x2be1c783f3015d) (w 0x1243a087291182 0x23066d6874b0002 0xfcc7c880f3222d 0x18846d688c11342)) (q (w 0x1d2c39780010092 0x18d40f38e209183 0x53c54a4dad8292 0x2a563a587290002) (w 0x14f430b81e50cd5 0x371462a885f196a 0x15743c389850b9e 0x36b44a84f69829e)))))) (q (q (q (q (q (w 0x3da67b483f918aa 0x173c079863510bd 0x271c1f98b531f22 0x42fe31a91daa153) (w 0x42a43a9838f1ed1 0x1d2c000872f0e52 0x445a460ca951182 0x44b40004a958c46)) (q (w 0x27541f98f909ed3 0x368a7c8c7350ec6 0x11340da80670a66 0x7cc8d481730ca6) (w 0x1fcc450889d121a 0x16542fd8895151a 0x188c4b88c5517d2 0x15742c8838f13aa))) (q (q (w 0x173c3c2814f0c9a 0x1d340798f910f0e 0x1d3600088c11ed2 0x1d341fc83f318a9) (w 0x1d360008a950002 0x1d34486cec31341 0x27523a6c0491ed2 0x1ca439f912d015e)) (q (w 0x230400080490e9a 0xd2c8188384815f 0x3edc4ea474d829e 0x47644b481050e9a) (w 0x42945078a4104d2 0x43a587290e7e 0x2b6a5f4c0af1182 0x15742be85cf0fbe)))) (q (q (q (w 0x5bc3f58aff16d6 0x47644a7810503ce 0x24344d687630292 0x2bc5f489bb0e7e) (w 0x2be00080491182 0x2ea43a6c10b0e99 0x1d2c3a089e304d2 0x405789a313ae)) (q (w 0x53c4a040018092 0x39bc59b40499a1e 0x1fa4415883902e2 0x26cc1a588db1086) (w 0x42c35f86c10732 0x25042ae874f015f 0x12476189cd1a1e 0x1e72024c00113ca))) (q (q (w 0x23f42ca86a306fe 0x3eac31a888d117a 0x1afc35e86c10aba 0xdfc7db89cc86ff) (w 0x1cfc3a08a5f149a 0x600089e50092 0x12fa024c6f70d5d 0x20241b2437f8926)) (q (w 0x1f7e36f81b48d47 0x2bfc59b867f0afd 0x29dc44a888d0f92 0x2026085855d029e) (w 0x2306404862b1b95 0x1d343188285166d 0x24fa142c10b029e 0x3ea2318c7411f02))))) (q (q (q (q (w 0x4318890d8d6a 0x413c49e46318e96 0x1ca41c783990736 0x18c43a587530e56) (w 0x272c46089b08c63 0x42943a9838f0732 0x1d2c23287410002 0x18d440448c18c62)) (q (w 0xe3c1cc89bb1342 0x230435a87530e7e 0x2306318874b0002 0xe644e5846d1361) (w 0x1d048528753071e 0x2b4c80f446d88ca 0x1ca43b882851392 0xe641c784650e56))) (q (q (w 0x1a6c7d5906e850b 0x437c1c2878f0d3a 0x42c1a589fb1662 0xa144dd89a1029e) (w 0x1ca42ae838f0732 0x1d4c23684650e7e 0x1d2c00086311182 0x11b68118d5e850b)) (q (w 0x1ca41ce83950dae 0x24344f089310e56 0x43a9874113c6 0x26f2000c74b050a) (w 0x21a41cf4631978a 0xe4c318478f84fe 0x1cfc4f6878f1346 0xa14000814f02ce)))) (q (q (q (w 0x2ba000c7530e96 0x15741c789cd029e 0x27947c089410ea6 0x1f7c58d40018002) (w 0xa1637b8716815f 0x1d9c48587271be6 0x1c3a318c9970eca 0x1e3e48587270dee)) (q (w 0x1d8c83282871ad5 0x44c4be8566850f 0x14142df890a90d3 0x1c0c63b8b1b15b6) (w 0x6d4635906308fe 0x42fa460c9971eea 0x25f61a5890d82ae 0x2b4e0ac82671899))) (q (q (w 0x25925d4c5df12c9 0x23025e2c11122ae 0x4a46b148c18e8a 0x2e246964be98422) (w 0x358c22e80f3060e 0x25f44e883f3228a 0x29944cb863502ae 0x251451e821f1182)) (q (w 0x131c26584ec9713 0x8a60898229114a 0x132e347916b0d25 0x1bd483287df0e21) (w 0x1f7e53284ed95f2 0x4528899712fa 0x25942ae8c709a1f 0x265c1c68be918e3))))))))) (q (q (q (q (q (q (q (q (w 0x87c5c48d8c97d3 0x265c5f48a3d013a 0x28225c4c945071a 0x9643494be980fe) (w 0x2e245284d638916 0x2e260008d0f13a2 0xcb47ff891116bd 0x2fd2488c45f0542)) (q (w 0x1d946f98483185a 0xa2c39886910d1e 0x418a5afc6d71abe 0x2445c54d0f8e06) (w 0x3fc7a94b8b872e 0x9a47778f371cce 0xe344e886b90696 0x1144db89450aba))) (q (q (w 0x22844594d8d94ae 0x368e54687171167 0x55c21b8a770626 0x173c22d8a3d0c42) (w 0x36e46f981e5043e 0x25f44e88cb720fa 0x1144a2878d1b1a 0x265c5af8a4714ae)) (q (w 0x350c883855e9b1b 0x20e441e8a7f1026 0x36e61a582410ce2 0x372e1a5826920be) (w 0x26dc4a2838d13a2 0x2d7c5238a57008a 0x21ec7644e6f932e 0x29947378dcb13a2)))) (q (q (q (w 0x265c5af8a471b1a 0x21ee52b8045136e 0x1ea451e821f0a45 0x55c62686170c46) (w 0x2d7c5234523928a 0x31c26c6c9970d6a 0x251404e83411766 0x21ec6c689b7161e)) (q (w 0xd8a04ec0011712 0x444134834b045e 0x9a41a58522845f 0x25f453281b50aba) (w 0xfdc5c48045136e 0xfcc4e8899714ae 0x2c3a291c001013a 0x25941de8b89045e))) (q (q (w 0x2741f989d107f2 0x37cc5a8422f8002 0x21ee4cb86b5148e 0x45fc10f8f071479) (w 0x25f4532887b136e 0xf9c5c48523045e 0x4444cb8c77128a 0xfcc4e883f912ca)) (q (w 0x28f204ec001013a 0x2592117c219152a 0x42c11785239b5a 0xd6c13f83a4845f) (w 0x2740b38001074b 0x1174205903e90f7 0x1f7c5038a57045e 0x29444cb809d10f6))))) (q (q (q (q (w 0x1884065422f8002 0x2bfc488487b94ae 0x291c0f2888d0816 0x20248538a77129a) (w 0x15740a7834b10f6 0x295c022810b132e 0x35e40338cec9223 0x42c0a7887b1012)) (q (w 0x44888a57008a 0x188c065487b813a 0x230452388090197 0x26dc022887b14ca) (w 0x294452b809d045e 0x128c801422f8002 0x1c9c318890b0f0a 0x470c318ce351ab2))) (q (q (w 0x148a404c1670aee 0x19e440485770c62 0x2d7a291c001013a 0x128c3574631932e) (w 0x43188a469013 0x8bc4e88a510a46 0x29444cb87df0002 0x53c378422f8002)) (q (w 0x259462a8dac8a47 0x8bc318c3f307f2 0x343a378c09d0002 0x1f7e63b83f7036a) (w 0x8bc3ef86f114c9 0x8be0008a51132e 0x2744e882690e99 0x1bc60008a0714ae)))) (q (q (q (w 0x53c53b8d051129 0x470a3a6c269013a 0x18d43a6487ba272 0x230603384bc8e9b) (w 0x8e424a85410526 0xdec352892108ee 0x1c8c6a1889d0af6 0x1fa4406887f0692)) (q (w 0x29dc4778c4d1122 0x242c51e814f04d2 0x3cc8e18e351eee 0x173c6c681670aba) (w 0x217c5748b1b0a0a 0x471a2a0cae90b9e 0x21fa42fc61710f6 0x21ee2be8889216e))) (q (q (w 0xe1c41f81e70d85 0x21ec37487a90816 0x188c51e8f7712ca 0x15742a0861710be) (w 0x2ba42e78d8d02ce 0x1d345328269029e 0x150604e80010de2 0x223434d8fdb0f0d)) (q (w 0x34b453b8c4d0b9e 0x42c2ae814f0696 0x2740008a57008a 0xe2c29140458c6a) (w 0x2743b8804513a2 0x1160008541136e 0x295c065814f13f5 0x27441c58b4c8197)))))) (q (q (q (q (q (w 0x11453287630196 0x404e8541136e 0x154c8a14045845e 0x4318809c845f) (w 0x29943b180ca8a47 0xfcc4e8809d0a46 0x2732022c0450002 0x27636086bf1f56)) (q (w 0x32e38886f918ed 0x122291c28b1be5 0x19fc1b440498946 0x225444687c9172e) (w 0x11400089e88a83 0x11629f82848003 0x1df448584a30931 0x2972142c9970eca))) (q (q (w 0x1aac13083190cde 0x1bdc02484a3008a 0xa143c385fb1216 0x1e3a24ccb6f0d96) (w 0x1842318c78b0bf6 0x16fc85584991862 0x1d1437a8b1b0f0e 0x299412087631ad6)) (q (w 0x15dc6708af313a2 0x1d9c2fd87868933 0x1be437b82cd1216 0xa12337cb6f132e) (w 0x438c44442858e52 0xc141a3808d22ea 0x1c5c02484a30632 0x1e1c2fd87271216)))) (q (q (q (w 0x10e436f866f050a 0x25945b7863116de 0xa16000855d1f16 0xc6424a90030e31) (w 0xf2c2a08b270b26 0x18d40f5841d0222 0x28f42a9915712ca 0x27444a28241050a)) (q (w 0x42ae857715e6 0x3a0c8b942858932 0x1e1c2df90ab1216 0x1d8c6b587450dea) (w 0xa1457989d114ca 0x42c69542858002 0xd1e0008af313a2 0x173c0a481f11969))) (q (q (w 0x299408587630f0e 0xa141a38af313a2 0x207a142c0010aba 0xd848db82632292) (w 0x21043e489011116 0x8a46038895182e 0x90443487bb16ea 0xd2c3108ad3082e)) (q (w 0x8a676681530aba 0xa141a3caf3148d 0x20cc3f88538850b 0x4120810b06d2) (w 0x150669580008933 0x2484060808d208d 0x2c9c18c8327008a 0x100c20e811103d6))))) (q (q (q (q (w 0x28f48ab88dd12ca 0x25144e883bd0872 0x12641438a650bde 0x457989d10482) (w 0xa161428347077a 0x3d5a143c08717d1 0x36e449a43478dee 0x2954201c6b50696)) (q (w 0xa140008ecb1496 0x36e487644998af2 0x9041a58b748af3 0x119452682288b27) (w 0x39635a80e48453 0x15742c981130452 0x125429f90028453 0x257c2fd8fdd03b2))) (q (q (w 0x1b742e782291486 0x15dc3c287870d96 0x8a683880011f16 0x44408980e522c1) (w 0x1e1c36585cf0b26 0x2bf487645938f0a 0xd2c20b8f5f0c63 0x164c52183230cdf)) (q (w 0x8a43a587290f0e 0x126414280010aba 0x17ec29f831c8453 0x1ca43c287872006) (w 0x393c3a590ab12a2 0x5640a984950dd2 0x18847668fdd075a 0x1ad44df89cd0aee)))) (q (q (q (w 0x9a400084170ce2 0x61469c431d9392 0x2de429384771e52 0x1b2c80185cf1b8a) (w 0xe7c39487850f0e 0x271c3a9874b0aa6 0x272c35a8671063a 0x15dc24c82291392)) (q (w 0xa1400084390aba 0x8a635a9182830b 0x215c41886cb116e 0x1c3a18ec24106d2) (w 0x3b2c52a43238dfe 0xc844098290875b 0x3cdc1b0900f1062 0xd2c1348db90226))) (q (q (w 0x3b2c3948a5f063a 0x1194000855d0e96 0x1cfc52586b50482 0x25f41de83ad0e96) (w 0x32720c2c185050a 0x2f44221831d9642 0x40f484343ad882e 0x3b2c4ea84998c6a)) (q (w 0xa140c289cb04d2 0x291c2018a50830b 0x4142818513a2 0xa161708718830b) (w 0x1b5c394872b08d9 0x11b60fe895c8807 0x164e0c284030e95 0xa164da82850d21))))))) (q (q (q (q (q (q (w 0x1e142fd87310e4e 0x242a33fc6d70f16 0x183c2fd87270646 0x302c4da87311dca) (w 0x265c36b867f0802 0x4441e58ab48803 0x614000840112ca 0x1e220c2c59313a2)) (q (w 0x3aba200c7650bf6 0x422c000459384c2 0x3b2c4be89ba8cff 0x6160c289b71342) (w 0x90452a834b0abd 0x28f433f89d08d37 0x1b0e35a8eee8cff 0x1bc6371860f0f05))) (q (q (w 0xb2c2be9107228d 0x2bfc53f8ddb14d6 0x21345478a8d1176 0x19c42ae84411096) (w 0x1df660c85948e9b 0x456a3c7c06b02e5 0xd2c7af4857902a 0x21a681787e890bf)) (q (w 0x3e3a3ebc7d70ccd 0x7d44b289210c0e 0x21ee51e81e503d6 0x732488c23b06c1) (w 0x49c64741cd85de 0xc7618e8c3a929b 0x2afc5b58c9d06c5 0x2686220884b109a)))) (q (q (q (w 0x394a2d7c6430b5d 0x1ad460649b58e92 0x194611b86509393 0x4222235c46b1b61) (w 0x119408a49cb8ac6 0x119e2338760822b 0x22923b0c46521a1 0xe2c8dd48a588d2)) (q (w 0x223e0a4888e939b 0x1aca3dbc3910f6d 0x381478546b38722 0x29362f48c5693f7) (w 0x42b224fc469093d 0x51c7cb4a9588d2 0x2c9e1178f7295a7 0x157a5a6c09122f5))) (q (q (w 0x11a428c455f8482 0x14660f48aa088d3 0x44da235c46b2015 0xffc5a4461d8c3a) (w 0xddc39d85889543 0x2d461ff81370c1a 0x30725bac6b51b71 0x392c2344b898292)) (q (w 0x2e5e1fc8d5a88d3 0x22ec24d847b0c39 0x329c8f1889b151e 0x82c30c87eb0fd2) (w 0x1ad42ae90111e82 0x125425d461d829e 0x7f46db8ca708ee 0x1d2c3948b9b12d2))))) (q (q (q (q (w 0x187452080010aa6 0x243c4a4461d8002 0x1876525861d17d3 0x32d417d85cf2279) (w 0x46b43c242fb8416 0x8bc2a987290e1e 0x1b5c17d8a410e96 0x42ae814f133e)) (q (w 0x29544dd8be90c3a 0x6145798ecb08ca 0x187620a885a85f7 0x2fd242dc6d71fa9) (w 0x3c343b28be98906 0x1b5c42d83471e1e 0x216e33a87410ea2 0xb325fac1e511c9))) (q (q (w 0x301e38c870f0616 0x207c1a883af17e5 0x2974121823d0f76 0x1c3c18c86cb0e9a) (w 0x13ac37486ed0e2e 0x1884766815902a6 0x19c41348001082e 0x40ac29f893b0d6a)) (q (w 0x243c49f8941127a 0x2e6a1d7cd8b1c6a 0x12ea1d7c3af20e2 0x20e424a8aff153e) (w 0x154c0ab83871126 0xebc4938b011276 0x11942ae893d0d6a 0x24fc1348001082e)))) (q (q (q (w 0xbec2a08af3121e 0x417460343af830a 0x40ac275c7310a7e 0x362c71a87850516) (w 0x1b5c487892b07fe 0x6147eb83ae8e9b 0x2a7e487892c875f 0xbec0c283af0a82)) (q (w 0x474889d485f7 0x3b2c4a443af9d96 0xbec1ce83af1603 0x1d9c8cf43af8ea6) (w 0x302c603c7870f16 0x14fc37f8716981b 0x30c64be83ae983b 0x15046188ce3125d))) (q (q (w 0xbec57b82fb075e 0x22ec409855e85f7 0x150641d8ab6875f 0x27444a28e910001) (w 0x1cc43c44c3185f6 0x315e17d867e98ab 0x41541e586172329 0x27446188c57156a)) (q (w 0x2512618c00105f6 0x1fc2614c5783e2 0x323e6708a6498e3 0x46745044ced85f6) (w 0xffc5388b4913f6 0x152429e800a93f7 0x343e63a86a49a0b 0x55c3b18b5d1a59)))))) (q (q (q (q (q (w 0x2d7617d8c3119da 0x25947918289087d 0x201c5cd8d2d070e 0x225451e88551082) (w 0x15742ca8b5d10f6 0x55c00084150ec6 0x34ae17d8c3119da 0x2d1457f85cf21e9)) (q (w 0x367c52388391efa 0x35ac52882690d6a 0x1d8c0008d2b0c2e 0x3ac25a2c2fb19da) (w 0xa044fa4d2b8aba 0x376c13383510642 0x21ec6cf8935087e 0x291c23d90cf082a))) (q (q (w 0x173c56d8ee5077a 0x452b8d2d0afe 0x210442a8b450ec6 0x223457f8895102a) (w 0xbec67681570b2a 0x198a140cb5d0aba 0x367c41c8aff1c12 0x9a43118a3d0aa6)) (q (w 0xa0430b8d6b14a2 0x33b43b180010aba 0x45e451e428185f6 0x26dc8678b5d128a) (w 0x15fe17d80010502 0x2bbc0488b4d1921 0x390c0288db690f7 0x2594523887b128a)))) (q (q (q (w 0x188c51e8b9b15de 0x185c3168633082a 0x15743b881570afe 0x1d8c21c8997140e) (w 0xa044db8c3119da 0x14617d8a570002 0x45da140cbb70fd1 0xd9217dc4450062)) (q (w 0x424c0c54445847e 0x12462980448aff 0x35c296919890f7 0x23410e89951f1e) (w 0x154c18c83271242 0x2bbe46e887a93eb 0x35123ebc9290fad 0x1f5c8cc8b458c82))) (q (q (w 0xdea3ebca3d1d3e 0x297411c83750302 0x294413486710d6a 0x4614365919911ea) (w 0x1d8c7708b1b15b6 0x27a410e8921064e 0xc7422148f5843e 0x45dc0188372863b)) (q (w 0xe443db82fa8063 0x814105892685f7 0x1443d800a86e7 0x1ede83f8ecc8723) (w 0x41408484651a42 0x21ec02c84be94bb 0xe4424984a30092 0x424447487b8a7e))))) (q (q (q (q (w 0x1b2c5a0488f820a 0x124c01d8b7906f6 0x39d25a0c57708ee 0x5cc20687ef1d32) (w 0x2d0425f8067193e 0x214424a849b0f76 0x9a435a867115f6 0x26ec52f8a551496)) (q (w 0x14fc43d888f1d9a 0x362c71a8a5d0a1a 0x15742bb877107fe 0x424232835b01e6) (w 0x223e07c80010416 0x42423287b712d1 0x1bfc16647b7820a 0x1cc4387905d15f7))) (q (q (w 0x1b5c14584ea9683 0x38d44478a5d1abe 0x43db83ff1b16 0x2e0449f44eb86b6) (w 0x11ec121801d10f6 0x362c71a81152056 0x24b41ad85770352 0x131c2344115927a)) (q (w 0x22846608abf114a 0x8142ef87bd0d6a 0x249c0878ded1952 0x11942ae893d022a) (w 0x105c310892d1282 0x4766815901b6 0x133427190b8822b 0x125c3de8dd7077a)))) (q (q (q (w 0x3f740878205075a 0x1d3449f892704d2 0x56408a885b0dae 0x1884766841701b6) (w 0x13ac4a0892d1292 0x36e23280010aee 0x305c54a862b0b29 0xe1c41c883f1136)) (q (w 0x45613486b51126 0x157451a8af3146e 0x131e00084171472 0x1b5c6af828b1681) (w 0x38d451d853f098e 0x3e40a783ff1b16 0x472c4d68a410212 0x24aa06dc0db1276))) (q (q (w 0x36c4c3899f1ede 0x1c8c65640db8002 0x612263c14f10a2 0x1b9206dc05101b6) (w 0x612275c073040e 0x36e64780db121e 0x8a452846e59d96 0x8e412e8a7f0722)) (q (w 0xd24558837b111a 0x1b2c8c3862302ae 0x3a1c5b78e351636 0x26dc523805101e6) (w 0x36c0c283ff0002 0x2a5430e43918dca 0x1ad43388b7908f2 0x16fc6b58a5104d2)))))))) (q (q (q (q (q (q (w 0x1b2c28286110b62 0x15742bb8adb1636 0x43c52b80010ec6 0x25942ef805101fa) (w 0x11e428a8d1e8c3b 0x78c2bd86530642 0x2bfc450843f03be 0x22345468855100e)) (q (w 0x10540ab8ab1112a 0x2fe417891870c46 0x295c2ae861d077a 0x41028997140e) (w 0x291c1c889650bbe 0x1b944db80db030a 0xc1c2df87a88723 0x1b5c8d787110c22))) (q (q (w 0x2fe437e8b0d1dca 0x15dc308c7631abe 0x6143728391132e 0x3b2c51e439181b6) (w 0x36e06d83910c3b 0x391c3b382eb05d1 0x2e6c1ff8e350f16 0x360c12e42e98c0e)) (q (w 0x23ec1bc8c83031a 0xe461ca874f0e5e 0x1b964968105129d 0x258c4af811512c1) (w 0x42408280f9029e 0x1df484341158aba 0x9a43a6c63502ae 0x2bcc08a893f0efb)))) (q (q (q (w 0xe448e484170dca 0x3cc2ae859105d2 0x61400080db00a2 0x4547eb8184822b) (w 0x3cc17441159d96 0xba60c280db00a2 0x99c13486331149 0x2a346cf85950b2e)) (q (w 0xef421f884b151e 0x1f5c0f288f5082a 0x19342ae815713ea 0x43c52389b701b6) (w 0x614000896501fa 0x45402882e92386 0x206c1e7843e8723 0x98c44a882f10aa))) (q (q (w 0x1d341a8859504ce 0x7ac20e890d02ae 0x36c2ae89f50c6a 0x470c4db8a0714ae) (w 0xba44b280fd021e 0xe44532800100a2 0x453c0ef42e9822a 0x20fc54788051096)) (q (w 0x2c4452439183d6 0x2a3449081e30b36 0x2cd4425821d1002 0x2bbc1e79199087e) (w 0xd444178a511036 0x24d4133826904c6 0x7ac4fa8391210e 0x18d44db8a0714ae))))) (q (q (q (q (w 0x2faa058c42902ae 0x415c4e843918292 0x1444a291c30216 0x1b96174811501b6) (w 0x1bec38a83070f51 0x46645fc86410a86 0x1b5c4cb8f7d1636 0x415c05889648e9b)) (q (w 0x43c07e874d14ca 0x1442ae905712ca 0x45437282e901b6 0x212a058c001030a) (w 0x45617c80dba05e 0x2a343f6891f02e5 0x616425884f151e 0x105c37689331cd9))) (q (q (w 0x1dc0628b2885d3 0x1ebc3fa87cf033a 0x39940ef8043105e 0x2104403908f1b3e) (w 0xd4444a87e91142 0x10548c38595205e 0x466c0d4827f0aba 0x464c311800103f2)) (q (w 0x26fc0a480f90212 0x1de028810b0162 0x188c0009055125d 0x1de03b80512326) (w 0x12cc80a80050925 0x468433185271ae6 0x15dc2a983370dba 0xfb4516919b0c0e)))) (q (q (q (w 0x1ca439589850f06 0x164457987530e96 0x25c48cd86070ee2 0x1dc05880510216) (w 0x3b2c4be894880ef 0x338c03b892f018b 0x1de0588af70162 0x1a54245808108dd)) (q (w 0x19fa0cecf0113b2 0x46141bd467f80ee 0x262480182a10a4e 0x17ec43b8b1b0e4e) (w 0xffc5328adb161a 0x2bc44a291c31ede 0x9fc02880f30aee 0x28f405880010872))) (q (q (w 0x124a34ac67f00ee 0x470c1ff8ca114e2 0x1b964cb91b10aee 0x55c3728abb0159) (w 0x1a540ce8a3d0002 0x19fc03b899714ae 0x2b602880f30162 0x1b9603b8f6f1289)) (q (w 0x15ec3de847908d1 0x2bac57f8abf02b2 0x177c45188a11982 0x43c07e8ca9040a) (w 0x24420b89fb12ca 0x2b453286210dca 0x157434a819d148e 0x265c503805101e6)))))) (q (q (q (q (q (w 0x1dc51e80b10002 0x105c3cd40018cfe 0x25145e28000815b 0x274403b80510216) (w 0x460464740fd80ee 0x14457891c307fe 0x403b80b104fe 0x3cc885419d81fa)) (q (w 0x67407e800100a2 0x265c17d803088d3 0x2c42bb85910d66 0x470c0ce80fd0002) (w 0x6028807708d2 0x154c5fc86fd0e1d 0x1b5c3b186111abe 0x19d48108f0c8063))) (q (q (w 0x1b5c303901280a3 0x37ac16640778ca2 0x1bd46bd40b197f2 0x3f61198237133e) (w 0x11d20cec08f0445 0xbee00880150016 0x17ba234c7310f0d 0x107418e46118796)) (q (w 0x1a561208cc88cff 0x5ba359ce7306c9 0xdc77146e59502 0x19d42438bdd0996) (w 0x1b5c0288b3e8997 0x17dc3048e1880a3 0x48c2b78b648e9b 0x1f3e536816e8f6f)))) (q (q (q (w 0x214631181490cb2 0x163a3efc7df15b5 0x1244668885b806e 0x223e2aa892090f7) (w 0x28f42ff866d03de 0x156c493489383ca 0x23d60f689269137 0x23ee2f986031439)) (q (w 0x118a486c67517b9 0x97a497c45d23aa 0x24ce15590c505d6 0x258e2fb86091215) (w 0x242a183c3070599 0x261639987651bf6 0x2b6c3aa8d0b14c9 0x450f85ff0f0e))) (q (q (w 0x26fe1cc8c98930f 0x18342fb86092365 0x27d62e7896a93b3 0x27ee2ff860712b1) (w 0x28b61e083cf103d 0x297636e8bdb1bf5 0x2c4a540c5550989 0x164e88088ef0b26)) (q (w 0x299255dc1231411 0x2bbe86f840b20ca 0xf241b482d10891 0x2a3c5bf8aee95e3) (w 0x2afc2c94aef8fd2 0x164e310814f151a 0x32e4586caf313d1 0x18d4214902e9653))))) (q (q (q (w 0x287c449816f0fd2 0x40a7864d137e 0x2d046588a3c9683 0x2d342c987e8969b) (w 0x437a2c9cb41147a 0x7fc205816f1522 0x17fc4b18a3d08fe 0x1d1478a87df12ca)) (q (w 0x265c50f859314ca 0x40a78b29137e 0x10540f88bb48b27 0x2ca657989d0937f) (w 0x42ec52345938b26 0xd2c41c8b6b0996 0x132e4db8001143e 0x2bbc7a04b419e7a))) (q (q (w 0x53c4f48b41147a 0x2bbe2c9839f1932 0x444a5a0c3e71be5 0x17fc3ef8a650996) (w 0x132e4cb8001143e 0x10842ca85650d45 0xe1413384650c42 0x11fc4b146a38696)) (q (w 0x1a8c53287450fbe 0x2a3c54690df0816 0x53c3f587e916d6 0x450f899714ae) (w 0x26dc2658a3d2092 0x2bcc5778593029e 0x47f9652 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,8412530502476195242009),(24,9408979014205906002082),(28,7342691439533838475398),(34,15503843504),(35,10551960982613844508679),(36,15503843494),(40,9335092958719802507432),(41,170982581968993),(46,572025878662660121),(50,7932847631706153353351),(59,9335092958720137961629),(65,959381083127947397),(78,229260254863442),(83,544759511306622050728527675525),(86,1720444884026638401),(87,9408978994413287473314),(88,9335043392732535292066),(89,127008492937429),(90,127008023117960),(98,9187163143685177516056),(101,76473265994265715688210594),(109,1445707163271413785),(112,1148544912331382946),(114,3984960646211776618500),(116,38387896242242555199627289),(126,15503483006),(138,29319919505389520752607257),(140,207993875794555023565875363844),(159,954862087519248519),(176,14362542231),(177,3449191),(182,227806659927586938473215590408),(194,11843201526082977316871),(205,15237906878391454023718),(206,7084310921162649698441),(208,9224371956933029240979),(216,11806335077677747380245),(217,6235476935654773530689),(218,1148524020670759074),(220,38388006873149807692054560),(222,102265387180181),(230,71636972226331059244212378),(236,1026940575633997924),(237,10330604557878713065492),(276,13134568225872583925796),(277,1130524467044843668),(278,120960573808661),(279,139103590686896),(292,51177306242105847302383458256748167174),(301,810742502202318980),(302,1026915284316102788),(303,1026919682631049348),(306,3300654586388159879863221498903696558469988356),(309,89464348038143194538647559),(315,16644710416),(316,126455515512999),(317,126455112851590),(318,126455515504774),(320,154484739457046),(322,8707894651364350263464),(323,136349710696585),(325,139103590383803),(326,959367887847751827),(331,31435797822528365793714184),(332,8265100717857529208985),(335,631425893818114609917518667938),(348,307041168638452088749129302044),(352,77078356160925530878091426),(355,7121298997548305088669),(357,13209409045030117236743),(358,102266259734690),(365,15385147558008279416877),(372,4685936917165254262831),(380,11806353092076257017881),(381,124809201172684),(385,188022998622293),(387,860289795288826018),(398,314465182133603519358027694100),(401,129756332417199),(402,17614096561584327188230061121174118446),(405,32038895664264827462058000),(411,76472897032373089697472681),(419,135255434215631),(431,1866130252360779871084523250941964),(441,702645111263600673),(447,68916594074382001775902852),(456,4686022481711024578585),(466,1116994422614433833),(470,4685896368825353682976),(471,1052373858783932616013489971204),(472,1148554258851471495),(475,1108009767241474203),(476,9298023808193998979227),(483,1711436584052023325),(494,262462633392378466706752110620),(495,58337459990954185596313753),(496,307041168527758110209454997532),(498,869298643609600157),(509,851279847053607069),(512,1139540462795194525),(513,1139546510780170408),(514,828755250907390100),(516,1135011022027219100),(519,1724914395572043808),(536,15089914069593136472110),(537,17047224511),(538,1035950524204638342),(541,38388006895679902000398401),(546,11363433067675876753413),(562,67),(563,3689691126247949647876),(564,139103456428220),(565,462804790350093481308189430282135533568004),(566,8264843959344669401113),(567,887298196832829572),(568,896305396087570564),(569,950348591616016516),(570,124804368744580),(574,1459212463857246212),(575,76473081297118850762088468),(585,1026937276964839556),(588,69824827531302),(590,1117010919047626854),(591,32040297760945562395926534),(599,999917328669024391),(601,1035945575865442438),(603,1062975419496824969),(611,31435871731117794965897241),(612,38387896201692564689485856),(614,15053020595190753755202),(616,923326993851793540),(618,11400556238304780255240),(619,932334193106534532),(621,1013430876397641873),(622,986377388634980484),(623,1148555359906750654),(624,119860593524899),(629,19647332181198187853430801),(630,1148557008704118946),(652,47522051017484428944849675546773340177),(657,9335083931727190958242),(668,1261055728781828116),(672,210562315698229),(674,1013431975841890449),(685,1139548158973935773),(687,886454532439467931273647169540),(691,11363649242107861958661),(692,14757800630218742456338),(700,31435871794169838479777833),(703,74960189938588396257722502),(723,122060220711062),(726,123709488226454),(727,1148538315932745878),(732,14093884496543492988990),(733,15827729787694776238094),(734,14094249317802137567326),(736,1013431976714281105),(746,2398355975300804935697),(755,9335178522161833066653),(758,119688268305299409180672066),(759,572010483352567861),(776,572010483352510493),(782,17114595424),(787,14094388902452215398462),(792,1391668913867497513),(807,4686035998006323879974),(808,16980418723),(823,38387195184885366476054557),(825,135805055565988),(827,15436906723),(830,4612068869480053645341),(831,38386863053417298377572372),(835,13134550211474074664996),(837,7859209291242790887558),(842,250079908047615781915729231880),(845,7261835575385830572207797172510724),(848,13208364209916567396422),(851,13208364209916567142441),(855,130857387475110),(857,16020111946448387969302548),(860,10957937993567776972841),(865,38387195256953955630260244),(866,572025878662881333),(867,1860038328989302809),(868,1391648023146627120),(873,1639370194458083372),(874,108202661339683947062591529),(882,28412966809682178847457300),(883,1135037413527748780),(888,1139548160047816861),(889,1648386740299874350),(899,1144045712428351662),(901,8818611126460476784800),(915,16644784337),(934,9335047913926496157736),(944,15717068780757343856017412),(949,77078282130749907755303060),(950,9076816018191502762162),(951,1144052860663316666),(958,572013783364026409),(967,10330361346455935041543),(968,1540282755446259737),(972,572017632325673008),(980,140203706269886),(981,963869838073323654),(982,1589840494832894014),(983,1751936540138848260),(984,170432825442329),(985,1769950938648330244),(986,19647332235236435579551764),(987,139102516387987),(988,15237379929192538488851),(989,1823994134176776196),(990,1842008532686258180),(991,7748447747163028619411),(992,15385147558008749203476),(993,38387453479834795660148768),(994,1751958533056086060),(995,562996686222671901),(996,3547445),(997,9076816018191838306482),(998,1769972931565568044),(999,1589788262325731348),(1001,563003285574426649),(1002,37782068178760806374227988),(1003,1148557009844699232),(1004,3318029),(1005,2988723844902211919876),(1006,38388006895683750760792096),(1007,9408979015305954599074),(1008,15839371440),(1009,14499618272979467206722),(1011,1585320401457348633),(1014,3449113),(1016,3514649),(1017,3547417),(1019,262463237744553761983627837444),(1020,3416349),(1022,3514653),(1023,3547421),(1024,3383583),(1025,4683326650489069047411050351887271777408286737),(1026,3514655),(1027,3547423),(1028,130857387548838),(1029,1148557009912447198),(1032,3449129),(1033,3481897),(1034,3547433),(1035,1927609368179474524),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,126035128804232467466305562),(1039,1819512527466643500),(1040,1842030525603495980),(1041,125359158239381),(1044,1176501089039917271056484411686916),(1046,169878909001766),(1047,1787965337157812228),(1050,139102180974737),(1051,4612100396326712680473),(1053,3137847),(1056,3547447),(1057,1878068121400131634),(1058,208915598762076),(1059,562997786539630612),(1060,80273342496875),(1064,3579060207449847046164),(1066,3547457),(1067,15975497418159247663142),(1068,1396172512689463318),(1069,990909029164556421),(1070,139103590449316),(1071,1387155418836803613),(1073,1585320401323024416),(1074,756685010740740136),(1076,1265563178176593945),(1077,1026900988382969956),(1078,14610298737421724516418),(1079,954843394345042004),(1080,864771401797632064),(1081,1134987379439861884),(1082,8301755456944138100789),(1083,1139547059999326365),(1085,1031448574247477381),(1086,1143994578694602878),(1088,136902083592256),(1089,119996218156275477900427289),(1091,227053312294950),(1093,1396185707835727910),(1095,136354543050768),(1097,9335169511109052080153),(1099,963850593599782998),(1100,1035908187637710950),(1101,76473782422032234999676952),(1102,10330613552982870114321),(1103,684627416702812184),(1106,3763487110841554223108),(1107,3514721),(1108,1008886589873487968),(1110,810728206269186100),(1111,657604719426961424),(1113,15201058422391413899296),(1114,1860056471401144342),(1115,3481957),(1117,3383655),(1119,1139534415078768788),(1120,114362498449417),(1121,38388006895683750760775712),(1125,32947139744644019507281964),(1129,4422080338314117699579800034803847),(1131,33551602663459632861003820),(1132,9408979012006949699732),(1133,227056332455986),(1134,127008693756039),(1135,391848905266298909),(1136,126034354072493372836585513),(1137,9335065928322052685958),(1138,123709823385695),(1139,125908377272456),(1140,125909182619784),(1142,1265544484197122068),(1143,1860038328989302806),(1145,9408947485158948569250),(1146,702645111263338520),(1148,209465488941153),(1149,9335065932723455115348),(1155,85771571437601),(1156,12544348973408069525524),(1157,136354073264332),(1158,127008962683044),(1159,16711590041),(1160,11363464594523139973161),(1161,125909182128261),(1167,12618969110132251762695),(1172,123709823770784),(1175,76472675527315822027751584),(1177,71637267356225689452093606),(1178,170430141308978),(1185,4685936921012739637289),(1189,1585320401457250329),(1190,66497856775238581711151237),(1194,127008022667411),(1195,14131746243216962732054),(1201,1139547059999383758),(1205,1585320401323089945),(1207,7748752081750438496603893685411872),(1209,1585381974309847072),(1211,170428396429350),(1213,563003285574426689),(1214,69824827531317),(1216,9408974511706863960236),(1218,1139548711078764750),(1219,115461750942714798480744513),(1220,17114456240),(1222,123709353894045),(1224,130857253478605),(1225,1148541615004549255),(1226,123709957546129),(1228,96722773445804001281450044),(1230,1945624866401779772),(1232,314465182133603519358027825172),(1235,38387453493361538668937248),(1242,130857387729111),(1247,391848905736101913),(1248,828761848245551251),(1252,13134545706772720951337),(1253,188022595969049),(1254,8449478080004202184840),(1255,314474552710761668426827472944),(1260,1139532216055480348),(1267,5111642645317146362009050959610009),(1271,170434436251698),(1272,117112081784853),(1274,1585388571379556377),(1275,140204712960188),(1276,9408979023552426016954),(1277,1139534415614607388),(1278,990910129816969369),(1279,7859141737249454235781),(1280,125908377272518),(1281,1071986467646464175),(1282,810733703222796349),(1284,136349240836228),(1286,123709958095055),(1288,1117023562760503398),(1294,981901280825409620),(1302,14905446628856040898589),(1309,1008926177124515936),(1314,1148555360645005502),(1318,4612068857384486019092),(1319,15385134050510213890067),(1324,114362498097297),(1326,139102986608845),(1328,4612122914324849532953),(1332,175926223011869),(1333,12618036870511105556559),(1334,2892057),(1335,1265564827914043424),(1336,6936804533563372576901),(1337,1720444885033271358),(1338,227057674985566),(1339,1540282755446382614),(1340,114860497212369227316109380),(1341,1013424278723928224),(1342,1720444882952806462),(1343,3416421),(1344,123708212650120),(1345,28412966809682178847457288),(1346,1540284404713701401),(1347,1387155418501259289),(1348,869294245831483545),(1349,1148536116574019782),(1350,3383639),(1351,3383607),(1352,2547993),(1353,2287634973514098982932),(1354,262474421489161483201370275844),(1355,210015244755041),(1356,3416445),(1357,14056855885013754445856),(1358,7564052382712138514580),(1359,1121495824292184088),(1360,1139511872942481555),(1361,1261055726567235604),(1362,391847256468660244),(1363,140203706269907),(1364,130857387704535),(1365,1265563178176782358),(1366,1589840493758890006),(1367,1544804497485185046),(1368,1540282755446104086),(1369,138003474981012),(1370,391848905736101908),(1371,170430141284405),(1372,140204712829133),(1373,9150544413602230616196),(1374,1148539965200285846),(1375,3383679),(1376,3137917),(1377,7563957791726800871560),(1378,1117016417478754461),(1379,117112082432133),(1380,117112082702469),(1381,138003004956805),(1382,11363464594523139842073),(1383,126456656355462),(1384,101715093749800),(1385,46733606690841),(1386,1067469668241670228),(1387,136905707921577),(1388,139104798736604),(1389,140204712886460),(1390,990909030104211609),(1391,841883854657747412419073966085),(1392,3121473),(1393,15101313244),(1394,16711688361),(1395,274854729019115366590001463342),(1396,1148557007965921461),(1397,29319919527919614859411478),(1398,38388006954232195318456352),(1400,96725429056282854917668884),(1401,2040039),(1402,3449141),(1403,16711590057),(1404,1148544911525945506),(1405,1076474122878681250),(1406,2548021),(1407,3416405),(1408,136899399237656),(1409,29319919527919614859722784),(1410,107599010100150317097787460),(1411,15973843089),(1412,11400380605617169367072),(1413,15348127970173423058976),(1414,15503720512),(1415,101709120864280),(1416,3449173),(1417,115465033918161135642271766),(1418,1927609368179343420),(1419,123709354033357),(1420,101715093651496),(1421,140204713017532),(1422,122060220342407),(1423,1720444884831944769),(1424,3137857),(1425,15101116552),(1426,2629943),(1427,1139534415011561648),(1429,1112492474403037332),(1430,55617266207344130883035289),(1431,120960574922900),(1432,6308091860250353609142682482032660),(1433,4612100396326377136148),(1434,15101296800),(1435,1387155418031357977),(1436,136905774579798),(1437,6198795141428650868776),(1438,1116976830227316788),(1439,139103590645948),(1440,1139516821281841314),(1441,262470492037476332793191841836),(1442,140202833731744),(1443,16711868600),(1444,846777897163399315),(1445,959370087072440467),(1447,968383332164452484),(1448,1139527816062607517),(1449,1139548159443738805),(1450,7748722306208515335563014614532116),(1451,120960709206164),(1452,4612122914324513988628),(1453,4685896380921659506710),(1455,1139536612759666850),(1456,1441256895997812768),(1457,38388006895683750760939552),(1458,1139527817807241364),(1459,13758939272),(1460,105015844151461),(1461,3416373),(1462,139102986543292),(1463,139101979771037),(1464,1031445275242373253),(1465,2793781),(1466,11474338740140002156585),(1467,25692699239112873404039188),(1469,15369609380),(1470,117111746961555),(1471,1396185707835727894),(1472,3800484180132679155720),(1473,3514709),(1474,17114800312),(1475,869295894495002760),(1476,436899747228958745),(1477,106114214813849),(1478,139102985756733),(1479,1031448024155627655),(1480,1720444883154198590),(1481,139104194699472),(1482,1139534415682732237),(1483,77077433585028865186873501),(1484,1148557008301629628),(1486,1144045712428294318),(1487,130855844028613),(1488,1135037963283333292),(1489,1062963875161702575),(1490,139104798605500),(1491,139104932823228),(1492,1116978476005171285),(1493,115465033918152339079282710),(1494,869294244422164616),(1495,703187724824897537175839735820),(1496,869295894495019144),(1497,9334921797191997825177),(1498,26296534932603932594405401),(1500,3121461),(1501,37783433305389451108917273),(1502,1391681012522254396),(1503,14020097521897922011165),(1504,9076816019291618558130),(1505,117111746961556),(1507,720660063086346385),(1508,1144045712428376238),(1509,38388006873149807557754918),(1510,1396185707835703334),(1511,1855518784765788192),(1512,4685765761686709780512),(1513,4686035998005988163613),(1514,828754151395762311),(1515,6789122481387425824901),(1516,2629929),(1517,139104060408019),(1518,125909249728676),(1519,1445724208050700348),(1520,13758922888),(1521,14295867528),(1522,1387154318989631508),(1523,1585320401323089985),(1524,1031444175261311141),(1526,1441221704109391904),(1527,1441221706257014832),(1528,1148557009711120606),(1529,4686022485557972975654),(1530,123709822853153),(1531,1711498158918287452),(1532,1139514621721690274),(1533,1720444885033271361),(1534,1878069772278267964),(1535,37783433305411993916112928),(1536,169328817643556),(1537,1878069772278399036),(1538,27808503967456346931142676),(1539,1139531664621682850),(1540,170428463489062),(1541,1139514621251829917),(1542,1139531663682060445),(1543,38387896215219308503482400),(1544,95668787273862),(1545,109413085282471),(1546,314474552489432276285918773270),(1547,3514711),(1548,2810167),(1549,1144044063160664238),(1550,13892976815),(1551,9335160511064878760114),(1552,12544222866021097578525),(1553,74356870952116172952322182),(1554,1711437685778513980),(1555,572024229193990182),(1556,572025878662758438),(1557,37782916796576829731733536),(1558,15839387824),(1559,29319919527907518889558048),(1561,15385147574503101579341),(1562,869291495843684413),(1563,4612235510912603635741),(1564,19647332235247982129479712),(1565,19647332235247982129446932),(1566,15973613741),(1567,1544788004811014176),(1568,1400671166997774358),(1569,1135037963283595468),(1570,101716705206406),(1571,1148555905367113890),(1572,37783433354935644885319712),(1573,37783433354935644281241632),(1574,3468379744108309430294),(1575,8117414155484147056661),(1576,572025878662783014),(1578,1139540463332327612),(1579,136349642924065),(1580,567044848352607465658708041748),(1581,1531291499445788692),(1582,114860497212360430753120276),(1583,1531274456545517588),(1584,869298644079460514),(1585,1585336894333091872),(1586,1148554259522642124),(1587,10330613552982870097937),(1588,1531305793096949828),(1589,1148557009710989502),(1590,108210298332288151586324518),(1591,38388006841633956014825492),(1592,114362498097287),(1593,15200680126069894455316),(1594,2941239),(1595,1139516821281816738),(1596,1711436584052219964),(1597,15385147558010427047996),(1598,139103590695076),(1599,2531609),(1600,122408425186410819356295234),(1601,828761849185280148),(1602,11363577184513824161817),(1603,572003885477265433),(1604,4685909890618882236441),(1605,119688342092277903713206338),(1606,572010484694687769),(1607,139654620438613),(1609,1265564827779727392),(1610,1396172513494769689),(1611,125908511531215),(1612,16711999672),(1613,257522057164172478927826354196),(1614,1720444882952634419),(1615,2287567419519688425480),(1617,2810165),(1618,257506036793998641153001570312),(1619,3210116313278843133972),(1621,12987070831177568067609),(1622,3210102802481169088534),(1623,129756265054383),(1625,11474257655553352679453),(1626,27808430166941764950343700),(1627,8412562077158187901096),(1629,1261030437799796743),(1630,38386973864499874327928857),(1631,170428664692761),(1632,38386973855493775927328800),(1633,27808503967428858670661652),(1634,10921215611965601529864),(1635,1148557009711120574),(1637,170427859386390),(1638,1261083214357930006),(1639,117112081981461),(1641,1540278906014556182),(1642,4686035995257544867872),(1643,10330415389651463372805),(1644,4611978786491584528416),(1645,1711436584052031539),(1646,15790975927630359339028),(1647,9371909852130196578344),(1648,8523538517),(1649,16711491737),(1650,176475978768422),(1651,572025878662783005),(1652,5152348601475401448999324421103637),(1653,11806208974137992675345),(1655,1400667318371532822),(1656,869295895300382880),(1657,136905707921561),(1658,806214160677085222),(1659,623979815286658158755778363540),(1660,1400652473018236948),(1661,2398355979149968146454),(1662,1400637077976170516),(1663,139103322087600),(1664,9371959420870940672028),(1665,11806353092076257116189),(1666,123709689569413),(1667,118211795779732),(1668,11806479192864883712025),(1669,1720444884831887425),(1670,13134568226422339821604),(1671,11474343244840013709350),(1672,15973589168),(1673,292754868647698440),(1674,58337681387915715420618897),(1675,7822122132367738052740),(1676,1139511872942645421),(1677,9408708773487171616928),(1678,228702579736598),(1679,262466865186185465618499870747),(1680,1144034165945630846),(1681,9076811512392852299974),(1682,127008694296791),(1683,1108003719121903763),(1684,631417429234187251788138356884),(1685,29319919527919615060738068),(1686,3468402264857574031380),(1687,15975024496765919461384),(1688,123709823754400),(1689,68009198625294443101831325),(1690,314470321470415540720478142508),(1691,1396172513494843433),(1692,15101100168),(1693,7933059319581075726472),(1694,69827377684565),(1695,139103322087584),(1696,139104999669869),(1697,3481959),(1699,123709488226464),(1700,1013430327111319709),(1701,828750302903738501),(1702,170428463464473),(1703,47522051017481406482645613344060481540),(1704,1855533629716447300),(1705,1144052858179518559),(1706,7933032305682778628231),(1707,9113723000093628866729),(1708,139101979811997),(1710,846777897163235461),(1711,139105000005820),(1712,1108012517093875847),(1713,125909249466501),(1714,959382182505652377),(1715,1873567272162672702),(1716,1022420481855627428),(1717,140204511650014),(1718,1022418282630906004),(1719,968391031027835033),(1720,9408965512751396298927),(1721,15973753008),(1722,1067447680156934276),(1723,127008962699430),(1726,1013430327111630998),(1727,564565040962489157164750667929),(1728,1148541614467727510),(1729,14362534021),(1730,1441205211435089980),(1731,8301827554674377588872),(1732,10552235719785313468438),(1735,12544348966810663952413),(1736,1108016365720871110),(1737,959382179284066437),(1738,1720444885033402430),(1739,127008693616775),(1740,1720444885033214017),(1741,9408947485158747242658),(1742,2040023),(1743,170430141308966),(1744,9408708773486836179104),(1745,103674170474820404517765152),(1746,15827450544176243048456),(1747,7047444454062500708488),(1748,846777897163571333),(1749,64382089111547529435299997),(1751,68916889154720540321357977),(1753,27808430103891370167140360),(1754,990910129817165977),(1757,1787965337627713540),(1758,1130538760830238870),(1759,10330320812410021150725),(1760,1612349146651205673),(1761,1585320401255964704),(1763,13208337187768711561257),(1764,1013406683718885509),(1766,436899747228958785),(1767,170428664791065),(1768,1261054627055607827),(1769,15532302638996890222600),(1770,12987070831177568526368),(1771,4685909893919564873760),(1772,8701468188776658409987367395074069),(1773,170430141284371),(1774,170428463259667),(1775,1148557008100319422),(1776,314466089898014508338383159316),(1777,9408956492909435797708),(1778,9408979024651467980990),(1779,103374594950228149008539670),(1780,3394583749617892139028),(1783,12987070831176427241489),(1784,990909030104211613),(1785,106115355779234),(1786,4021840609817492029444),(1787,140202162667727),(1788,9408979024651333779644),(1790,990909030104211589),(1791,981897982156210240),(1792,1720545490481061935),(1793,1396143375027191815),(1794,103366442524835),(1795,7674638256169058181253),(1797,210015244501051),(1798,1878069770868924493),(1799,14130629332913497522198),(1800,12987070831176964505632),(1801,208924121587772),(1802,1711436584052072507),(1803,9408965508355497582782),(1804,981897982156013608),(1805,1720444884831576111),(1806,1108007568822427798),(1807,1130504673687797908),(1808,28412966877236173258014740),(1809,129757741736132),(1810,32039854998555396720312336),(1811,1819512527936544812),(1812,127008492937426),(1813,3099395315889445421062),(1814,113812608196743),(1815,1121518367436087446),(1816,114859759342597481028755488),(1817,15385147564608570695757),(1818,139102919237789),(1819,10330559509787811454981),(1820,6896281739058667973788143892611076),(1821,1459212464192790532),(1822,1639378441399312433),(1823,170437120507942),(1824,140203236393136),(1826,1035945575193837702),(1828,9335043399330074755220),(1830,959366236432547868),(1832,47525620721578902731620967879788380178),(1834,140203236540631),(1835,108864805675144),(1836,115465402853049207104331808),(1837,11806488233050628382752),(1838,990910129817165981),(1839,869298094524858513),(1840,108312969494662),(1841,37782510824074424638218265),(1842,1288081174836748302),(1843,10920940888539839766533),(1844,1148555359436914878),(1845,8043748802220791185540),(1846,1396172513696170031),(1848,175926222913568),(1849,1391629878721429524),(1851,1112492474403037348),(1852,1396172512689307655),(1853,153933775577108),(1854,1860056471602470934),(1855,170427658059801),(1856,76170591758968490734878868),(1857,1148557009711014095),(1858,140204712624301),(1860,118211795656837),(1861,1715907196182986784),(1862,14021056788617746849869),(1863,269902968788186869195566759980),(1864,391859901187923993),(1865,118211459817607),(1866,14020462341507165143132),(1867,1026937276561686660),(1868,14905446628855839596585),(1869,981902380337037398),(1870,45641635600347819841929248),(1872,13288743047),(1873,13960265861),(1874,4686036001307006148633),(1875,1026937277233332422),(1876,139102986346669),(1877,31132238211055851418157078),(1878,959382182505652371),(1881,1932073379146440726),(1882,1148541614467260561),(1883,15384998935374231478297),(1884,292760366608547862),(1885,139104999022653),(1886,421967749342159459622477478531062644752388),(1887,8523395679379461947524),(1888,1720444885033402462),(1889,136905708019893),(1890,1148556458747240655),(1891,1148555360443285679),(1892,77078356160925530475372706),(1893,2089209),(1895,11806208974138261053457),(1896,140202431144134),(1897,1148553160413692102),(1898,12544240884268098854917),(1899,14020088513050138124341),(1900,106389051217826614702506001),(1901,140204444131497),(1902,8449626707038980866180),(1903,869294244623491205),(1906,139105000005852),(1907,1026929028479910053),(1908,125907840303268),(1909,125908041703600),(1910,1540298698834763798),(1912,1724947384947671100),(1913,38388006895683748747452445),(1914,139102986404013),(1915,7785255666367503343748),(1916,3579082729299630096406),(1917,815235655193903188),(1918,828750302635262087),(1919,309514329740872988338164072470),(1921,1108003719927357575),(1922,125909249466541),(1924,28413151353713248545513494),(1926,129757876101284),(1927,129757876101316),(1928,1108003720128938134),(1929,1148557007496118429),(1930,1148557007496159389),(1931,1139547610292125880),(1932,1148557009912316094),(1933,869299194305118383),(1934,125908847075538),(1935,1117016417277452494),(1936,15839535280),(1938,1540353673946374166),(1939,4612122917624860639254),(1940,15101313184),(1941,126035128835760413234176053),(1942,1540278906820018201),(1943,9224480049372071608498),(1944,169328817643540),(1945,18135842874288826065534996),(1946,120960574963845),(1947,463918595878305799),(1948,12986944727638283100185),(1949,7268863942938726662278),(1950,170430141308981),(1951,10330415389651731947542),(1952,10330613566177009647636),(1953,12544222866020157857817),(1954,12655038445049581412374),(1955,8449559153044570308740),(1956,1535760461839351828),(1957,140202632265903),(1958,589385676195812714953657517110199597547526),(1959,436899747228958749),(1960,120960574529669),(1962,123709958095008),(1964,140203236540623),(1965,1148548761964372158),(1966,140202833731774),(1967,11363577191111095369757),(1968,1040449725517054102),(1969,125908377288852),(1970,125908376821907),(1971,1139540462862344349),(1973,828755250437603476),(1974,1139548159443738781),(1975,4685909891720541642777),(1976,127008694263941),(1980,4612122915425703575617),(1981,139102651064525),(1983,12617996332616565071891),(1984,16711688345),(1985,1108003719927685270),(1986,140204444229813),(1987,4685909895569302102041),(1988,9187325324955051303060),(1990,36875853429412795251048468),(1991,123709823385745),(1993,1139534415078768836),(1994,7859141737249454194841),(1996,1144037465621381325),(1997,11843246591219194896409),(1998,117112082899092),(1999,13154451537),(2000,140202632405182),(2001,2398355985747843219478),(2002,11806208975237504303121),(2003,562985691106295840),(2004,136893492953112),(2006,4686035995257544638493),(2007,1026937276561793160),(2008,170432825565209),(2009,238052790673433),(2010,11806479192865823432736),(2011,16711688373),(2012,8302034753246813757597),(2013,1261043631469543432),(2014,1108007568553951367),(2015,123709689569415),(2016,1013431975707672733),(2017,968375085693083783),(2018,175928370536496),(2019,1121518367436087431),(2020,2547999),(2021,423374102456385561),(2022,572010484829167681),(2023,1531274456680013892),(2024,66498779337645340180627590),(2025,8707894651363075236021),(2028,123709823778911),(2030,38387195238940657773453353),(2031,1139527817807241369),(2032,1139528917520195737),(2033,1387177408263856148),(2034,13893140616),(2035,720660063086346375),(2036,139102986592444),(2037,3468267136524231065622),(2038,833213764114645015),(2039,140202833797280),(2040,1441221704109490201),(2041,175926223011865),(2042,125908847075476),(2043,968373436022988947),(2044,120960574455955),(2045,127008023158934),(2046,1013428127551135879),(2048,123709823361177),(2049,1067478470241157318),(2050,10330568541177731350553),(2051,139102516814029),(2052,130857387614374),(2054,15384967400829514850329),(2055,421967749342159461738097653846165642330116),(2057,76473265994280557752893597),(2058,1076486769141743812),(2059,1121513417351659673),(2060,1148548762367180998),(2061,136348636086288),(2062,140203236311206),(2066,1139536614571540648),(2067,1008928926910300366),(2068,15385147560759206117436),(2069,981897982155882520),(2070,959366236768223379),(2071,1860038328989499417),(2073,1261037034668236822),(2074,1013431426018943123),(2075,14020088513049064284205),(2076,1468229559052197894),(2077,115465033918153988346748950),(2080,126455716831366),(2081,37783433305411992103944221),(2082,1441187619047702557),(2085,1116972981131706408),(2086,140203236565207),(2088,140204712763580),(2089,950360688592978068),(2090,423386199433420853),(2091,1139536614907093149),(2092,136904567333012),(2093,139102516584605),(2096,125908511531156),(2098,140204712976574),(2099,2150158273189152981948456065581074),(2100,136903627546777),(2101,572024229797994543),(2102,567044848352715553701045698645),(2105,170430141087763),(2106,139103590383780),(2107,14094388902452416749655),(2108,136902083264576),(2109,7932928713543084351635),(2112,139652338819167),(2113,1116978477884252253),(2114,122060220211335),(2115,170432825843750),(2118,2576128491667288936085707345477676),(2120,1585320401457225760),(2121,1116979029519540358),(2122,210469454010749894714980565017),(2123,8276094660117651752209828521984032),(2124,20605184100368234344513846969725632540),(2125,8412679160296561352741),(2126,76775497444674020832575662),(2127,130855843766437),(2128,7859182271293958594710),(2129,19948751844240868136501252),(2130,136905774579814),(2131,3468379745756368805908),(2135,122113314174702019414401056),(2136,7121127828872801714200),(2137,7121298999746992775313),(2138,124833028351989302738337814),(2141,11363649242107862130708),(2142,1387164214124421140),(2144,995408230879887496),(2145,959382183109771397),(2147,2535563671855448907461402672087084),(2148,954848886466486293),(2149,1013430876397641881),(2150,8744747577974843482260),(2153,119687567288493311217205314),(2154,170978420686877),(2155,292766964483596310),(2156,12987070831177568526401),(2157,120960574496901),(2158,990909029970133125),(2159,1396163717401845785),(2160,1540300897388216345),(2162,14130777969297078075414),(2163,828750302635253896),(2164,1139540463197847709),(2165,13134550210374361653293),(2166,1396172513494868009),(2167,1950115267661439017),(2168,63473212974271282552515532387802103852),(2169,1261021641035620360),(2171,187473242808405),(2172,4686035996358532931609),(2173,11474329710398611537961),(2174,3800308535349970542628),(2175,11363649245956354228265),(2176,12618144956902162350105),(2177,170428463538214),(2178,2150098845719447346883892655210500),(2179,107598235323386772274356229),(2180,2150098843603384418182525842767876),(2182,96718677692073663508422681),(2183,1144051205892194328),(2184,14905541226988472623148),(2186,1396185710385864745),(2188,1071986468787191953),(2189,13208422760010325221414),(2190,1540401503373287489),(2191,1860157076916592705),(2192,14647106643978392584196),(2193,792375319292019495444523851813),(2194,7859141721854412128389),(2195,435579043897361968613270922097335309008913),(2196,11806353092076256960529),(2197,119989023840511190087385094),(2198,436896998315434009),(2199,115465033918169381509677135),(2201,14020088513049668362285),(2202,12544240884268099321933),(2205,1720444884832075841),(2207,93091014645392451370721300),(2208,15101116612),(2213,140203236565190),(2216,906280312266797303404293373993),(2217,1711436585126035507),(2218,7121289988698641997972),(2219,139103321694361),(2220,1139536614571647133),(2222,11363433064927097757716),(2223,140204511649982),(2225,1639370194458026028),(2226,140203236565158),(2227,1135026966690889852),(2228,129756332417223),(2230,1144038015041675390),(2231,1035947774888738918),(2235,123708212846745),(2238,9408906956610593087650),(2242,9408979010356273127603),(2244,14020088505352482988085),(2245,3568538476257635046128936893837132156448686086),(2246,14905446628856040955950),(2247,6198808639032118452264),(2248,314470018906806646047871598609),(2251,2150158270771006118225883374338052),(2252,1139547060267884750),(2253,810733705034899477),(2256,102266461036706),(2257,6862949995027451101320),(2258,69521536626559029465325737),(2259,77078245480481431196590214),(2261,140201692627119),(2266,76473265886177124265771165),(2267,11363649248705133297709),(2268,8032676040055618502021884586524738),(2270,55617081744409742328144007),(2271,15089819494548301324294),(2272,1139536614974136489),(2273,1116978479696093205),(2274,9335083939422497161373),(2275,136354475008087),(2278,1013422629388877957),(2279,436899747228983361),(2280,269902967459890680502558244892),(2281,1108012517094187174),(2283,9408956494008477286557),(2288,9408956494009484419229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2512265c4e31685 0xf2c44d447f88fe 0xd1438b4593877a 0x11fe579847e8d47) (w 0x11ba2f3c60d0bcd 0x226e2708011002a 0x24ca246c491091a 0x5343c74491865e)) (q (w 0x404c13984908f1f 0x40ea03bc077181a 0xef44c34491829e 0x144523824106c2) (w 0x124451e8077136e 0x21045b58c171206 0x18345bf8839107e 0x265c50f896513d2))) (q (q (w 0x53c000834b0206 0x14623f83a313a2 0x1ca43b283471215 0x18346ac84690f0e) (w 0x40c50f896507f2 0x2744028847f0002 0x1de455865880a3 0x2eaa11dc23b051d)) (q (w 0x105c5bf8f451076 0x2bcc02843a38c42 0x110c2088e9880a3 0xd2c6e744118892) (w 0xef44258ff2930f 0x185c3c389e9205e 0x35ac3068f150816 0x29944b2876320ca)))) (q (q (q (w 0x287c23f810300a2 0x191a577caf30002 0x2362594c4cf09a6 0x25c44e1847f01e6) (w 0x2bbc02889d50002 0xef406d8442969b 0x25c43ef8787137a 0x271c31181f30ec6)) (q (w 0x2754832840b169a 0x22924dec05115de 0x2a340f18a850096 0x1594080850d100e) (w 0x254432388ab1142 0x18342fb896b1712 0x35ac20589bd0b9e 0x271c0f9862320ca))) (q (q (w 0x1a642c88149169a 0x1d8c00089c308fe 0x1460288aef13aa 0x18ac080c5630b29) (w 0x1ebc3f2811688ff 0x1444a2411788ca 0x109c1318c0880a3 0x14657980508ac7)) (q (w 0x2cd2315c1591c05 0x2a3c55b46478bfe 0x1ebe1e584431096 0x8b6470822d06d1) (w 0x43fa364c6c921fd 0x2dac85d47e58696 0x6ae7f588390356 0x31da452d0fb156d))))) (q (q (q (q (w 0x25462308463061a 0x26f64a4839b13d9 0x270e396872f1afd 0x1b5c2438e231ec5) (w 0x2d360868566938f 0x2d761b4834f1c55 0x2de62fb856d0b0d 0x157a5c4c26911dd)) (q (w 0x204c6a190bb021a 0xd2c41c883d16d6 0x5bc63f8f309737 0x2a345588362976f) (w 0x5bc3f587e916d6 0x2e260ab8b889563 0x55c86f8eb3107d 0x1e3407e84ec978b))) (q (q (w 0x55c620893497d7 0x53c44e4c318696 0x314e547911e9883 0x324615d82bf086d) (w 0xb061fb81b50581 0x3f2a057c73f015e 0x1d4206ec35301ba 0x20ac85d4ca18732)) (q (w 0x11cc09d858c9953 0x138400a800b0022 0x43b22c6c6e3091a 0x399c85d46e39736) (w 0x8a445c88150f92 0xd2c35a824101ca 0x39cc85d40e584d2 0x43fa658c10303fe)))) (q (q (q (w 0x32e61a580e51d76 0x3d02664c60d1ed9 0xd2c1e5810311da 0xe143908d0e99a3) (w 0x131e2638725195a 0x161a656c21f0c8d 0x14ac38a4ced8e66 0x31dc6f98ba29a1f)) (q (w 0x18ec6b543e787ce 0x2a3c64a8a509a8b 0x1ec05b80d29ab7 0x31dc60340b7866a) (w 0x35e60a78bb6980f 0x182451d4d7b8206 0x32bc1664a3b8bee 0x1cc43b391c12342))) (q (q (w 0x10bc7ad4caf8dae 0xfcc1c583749aff 0x198a6c5c231046a 0x5245584d8d8a9a) (w 0x6660cc91969b5b 0x355a263c14f098d 0x131a6abc3f30716 0x1c146bf44c784d2)) (q (w 0x35fe073813a8e0b 0x3f4a67cccf921bd 0x3c5c59f90250e62 0x2ac26d8c6d71dca) (w 0x2f6c7c94db78c2e 0x16362ff848d0b1a 0x445edc4e108e5 0x1edc5b887330de2)))))) (q (q (q (q (q (w 0x17fc246858d1f26 0x105443485388b1b 0x21a61a588a48de3 0x2a3c54684951bcd) (w 0x5cc13087e90d5e 0x2c2452c14f193e 0x105443440b19d52 0x18c63188cb890d3)) (q (w 0x23d632a896b11e9 0x111a6dcca2d215d 0x36e42098dc58636 0x372e36582289b73) (w 0x55c55789571755 0x22845f349578852 0x106c6e24aaf98a6 0x2eae19a82cc8837))) (q (q (w 0x12f26e2c1ff1545 0x33b43c34de7811a 0x37ae702897099db 0x90487f8b5d11c1) (w 0x36fe0388dbe96bb 0x196266bc07119ad 0x25be55f8a8d12de 0x37b61e783210891)) (q (w 0x1e6a6fdc1e508c1 0x9408b4e038856 0x38260a991209c0b 0x1ef2711c14f1e7d) (w 0x12fa721c10701ee 0x14449f4e47890e 0x92616882489c97 0xb4627d84f70d1d)))) (q (q (q (w 0x2a34477869d0b31 0x394e00584729c9f 0x2dfa52ec5ff14b9 0x16c25d4e6f829e) (w 0x18d44ab4e73898a 0x39d61e5904492af 0x206c3dd8e091cf1 0x22d273cc40d1c4e)) (q (w 0x2a743c63502ae 0x166274fc53f0a96 0x3dfa757c14d0936 0xa9426245658aca) (w 0x35866b081889d63 0x3ace16482c50161 0x30e26c5cd8b12e9 0x2092766c3cb040a))) (q (q (w 0x3bb23e2c3290f8a 0x18840a780e91e8a 0x209620b89ba81d3 0x3a7a770c95714c9) (w 0x15ac2d24ee39da2 0x364637b8d909ddb 0x76a777cac11dad 0x3a8c23741d383a6)) (q (w 0x3c065f2857c83b7 0x2ffa783c10b02dd 0x427a5ffc5e307b2 0xaec267854b0e0e) (w 0x98e13191089e17 0x21b42f685d9022d 0x26a78bc465105e 0x23a4524409b89ea))))) (q (q (q (q (w 0x1aaa791ca3f1442 0x1de2609c6ad1826 0x4442f483631772 0x3d246c74f3f87b2) (w 0xb240d14d8f8222 0xd2c6598b7e9e8b 0x3d262f98ae29967 0x3bd27a2c0131e89)) (q (w 0x149c86e4ef587ee 0x3d5e25085a49ea7 0x1c527adc63d1419 0x18f47ab4f698a52) (w 0x3db603990f29eaf 0x2c2378e6b2281 0x28727b9c011002a 0x16927bace9b0002))) (q (q (w 0x1d1c5f84f778e6e 0x151631e854497e3 0x3d227bec54d2195 0x13847b94f7f8c72) (w 0x3dfc69f8d471ee7 0x1d0c6114f8b843e 0x39ac7c584d71216 0x42142614c239efe)) (q (w 0x3e467df80110c7a 0x308e7bf8e6b1846 0x3c270815f0b59 0x308c7c884729f2f) (w 0x3dfc7c58f971cd6 0x12a402b8b669847 0x36f63948dbc9f23 0x12a47c886dd0f06)))) (q (q (q (w 0xb6428c4f918c06 0x2dac4028c85150e 0xd2c7d88839107e 0x51c2148e49115a) (w 0x21bc45780170462 0x134444f884910fa 0x86430b813d1f22 0x34fc2a486630442)) (q (w 0x308c27186031ef6 0x2c00bcf8b08ca 0x140af413d802a 0x16ac2e3864885b3) (w 0x842c145c78b4e 0x22ac3f9810902ea 0x1a5a424c8a315fe 0x12b480c48af890e))) (q (q (w 0x740b74c238e02 0x3f246cf4c8582e6 0x10e01f80431cca 0x32140b990d90232) (w 0x1bc43f488a101ba 0x39260a7862318a6 0x38c47c8ce151035 0x155c19e80d89f2f)) (q (w 0x5d40208e389f57 0x4592020ced502de 0x24427e4d14b00c6 0xc7c712491187ae) (w 0x1cbc39d85a4863f 0x11c423985a49f97 0x133c27b909c9fa7 0x33e61a58cf89fab))))))) (q (q (q (q (q (q (w 0x1ac2661c5e91985 0x1d242538233046e 0x3c0c0ed46b19306 0x129c3a489550976) (w 0x3c0e0f28f2883b7 0x8c411a82bd13cd 0x105c87e42bd8592 0xefc6a186d48593)) (q (w 0x250c164883d0642 0xe74432824121da 0x3c00480130ea6 0x477d42c9882e) (w 0x8d41ca8379057a 0x36744c18231001e 0x21c4164899e857b 0x2400782bd115a))) (q (q (w 0x265a164cecb0026 0x265c164898f15e6 0x43b4137918a8593 0x21043e4888b1bb6) (w 0xd2c3ba88f710aa 0x1cfc4cf84170eae 0xf3457988990e96 0x1a4436586d71336)) (q (w 0x8dc11882c91316 0x36744c1887112f2 0x3c4cb82bd115a 0xaf649580130012) (w 0x15f2164c0ff2255 0x8c45ee48ad8ac2 0x2ee45df4237846e 0x262e5c5896c92f3)))) (q (q (q (w 0x37aa4c7c5fd1a61 0x28224f3c97107e6 0x4c0048d318ea6 0xe6c5044deb801e) (w 0x37ae49582bd1bd6 0x3bee004800f0026 0x39364b88e4d06f5 0x25c64b8838d13cd)) (q (w 0x2dac53f8d0d0acd 0xebc41849e7848e 0x3cb21d7c34b1056 0x18042c74ca39946) (w 0x3f5e0f28e709a1b 0xef41e683d31c99 0x3936118800f046a 0x3f6e31c85f10ccd))) (q (q (w 0x8c411a838d1f29 0x3e563008e5c846b 0x3fce1a583cd1f45 0x3ffe07c81090f75) (w 0x2da622e8b6908c5 0x161a783c1f31e0d 0x18f47de500b8c02 0x404e31c8fbca023)) (q (w 0x101a2cbc71d0b2d 0x40661d982bb085e 0x227226dc55909b5 0x4bc2c5501f828e) (w 0x408e0988376a043 0x17d45118b451439 0x2a1a5a2c6050c02 0x310a651c55d1946))))) (q (q (q (q (w 0x1cb41cf868b1ec6 0x10e44cf874b0ea6 0x2a643bd50258ee2 0x14a48125031909a) (w 0x17f48b68d21094a 0x336c87f50258be2 0x33aa66dcb6b1532 0xf646c74ceb841a)) (q (w 0x42ee8a669b1f 0x40f648789d4a077 0x40fe5328af713a9 0x4116532836d0ea5) (w 0x321408c87bb1b71 0x212c3f480dd1976 0x297c311902f0de2 0x36426dcc147141e))) (q (q (w 0x41840155047895a 0x288c20a8db91466 0xdc44dd903d1292 0x36e64ea838f13da) (w 0x306a824c0670985 0xb8615d82e105d6 0x2992827cb2b0ea1 0x299481f8db90ea6)) (q (w 0xe3c09b904e9b73 0x82c0ff89ed12d2 0x40f482289491b72 0x36e65118a6513aa) (w 0x292c5c0916d2091 0x299c23b85f1204a 0x22fc2c585891ec6 0x1d2c4dd872d214a)))) (q (q (q (w 0x27b43a9823906e2 0x40fc6dc8a411f6e 0x288c53289d5207a 0x36e659c874a9703) (w 0xd2c1348385029e 0x40964dd8af314aa 0x41c34d90591495 0x204c6a1836501e6)) (q (w 0x20e441e834b16d6 0x26ec11c8af3204a 0x9a4665469b9292 0x40965798a549997) (w 0x216a34dc69b14c9 0x121c7a3485b8076 0x36429280cea07b 0x300463f8172819f))) (q (q (w 0x40f47b14525829e 0x96c57982e098ff 0xf3461c503d86b6 0x40fe74f84c49873) (w 0x212c3068e7512d1 0x24d461c8a8f14ce 0x15ac51981f9082a 0x4bc01d885b0b16)) (q (w 0x27b411c834b207a 0x216c81e50459f02 0x40f68228a410bfe 0x105454790ed2049) (w 0x299c1e68c011056 0x1a6c7c089ed207a 0x1a6e53282391376 0x409620a834b1871)))))) (q (q (q (q (q (w 0x40f634d8ce314c9 0x2a3447b85970ee5 0x1aca2cbc82b0f92 0xd2c6ce8a33029e) (w 0x2e9a359c9490472 0x28cc20a8bb5077a 0x18344a481f11b3a 0x33243948ca0974f)) (q (w 0x1a6c5328ba713da 0x7c48124ba7a07a 0x2e9c5338ae513da 0x252434d8a650472) (w 0x40c359469ba07a 0x1a6c4b4894903ce 0x288c5328b81207a 0x182c2fc800a8d37))) (q (q (w 0x1d242568d228d67 0x2e9e3388c9a9703 0x328608183d906d1 0x69e0e885c5034d) (w 0x98a691c56f1d59 0x145c24f4ead878a 0x7241dc81d0893f 0xee665b8df28393)) (q (w 0x112228bc71f17bd 0x2e9a5efc3d30402 0x18e470e4ba78482 0x40962539140996f) (w 0x1622810c4892041 0x3f7c533503d8bf2 0x41161e683cb12d2 0x121c7b187370d25)))) (q (q (q (w 0x34360958d0ca093 0x413e2b781250b11 0x11c2233c4f108cd 0x30ea075c03701d6) (w 0x41661a581fd0206 0x3c5c5fd851b0f29 0x9407d804d157e 0x30ec7d185eb1096)) (q (w 0x2f4466a84431872 0x105c82c87570696 0x7d47d2505d87a6 0x1b8637087e09f4b) (w 0x184a82fc15b0b55 0x230a831c4cf09b2 0x128400548c38c42 0x20ec8434e6b9cd6))) (q (q (w 0x181405350659b32 0x49c0c440a789a6 0x41c618a80c0a0df 0x41f66a3817b0b59) (w 0x3e3a83fc5e91f59 0x1cb43a55089843a 0x423e2ff8ae2a117 0x25aa84ecaad0cad)) (q (w 0x25ca4b5d02f1142 0x255c4e24973955a 0x271676589d51b3a 0x31b24eac0050275) (w 0x397a636c84102c6 0xccc3834e5f842a 0x188469650a98e1e 0x34ae2ee8d2aa157))))) (q (q (q (q (w 0x98a856c3e508bd 0x36841ef50af86a2 0x27144e843df8422 0x108421383dc93a3) (w 0x3686854871887bb 0x1e544818c6d11fd 0x31b68728a7291ff 0x1dba854c621029e)) (q (w 0xede1db873d0b96 0x148a2e5c54b1dd5 0x3c2291c33318ee 0x3bc39e476f86b2) (w 0x411e3a4904681df 0x196a85bc6d91e1d 0x14bc83847cf8f9e 0x41c63a48eec8a5f))) (q (q (w 0x2a2a5b1c62916c5 0x105c1ee4a8b954e 0x42e63a18eec87bb 0x30ca535ca6b1685) (w 0x44ec1c18d350e4a 0x2b285fc757082e 0x18a44a540ad8c52 0x431673585a69297)) (q (w 0x3bda865ce610981 0x133c7cc4ef7810e 0x42ce1a290b29f33 0x2fc637d864517e1) (w 0x37e2db80df20cd 0x3d822dbc74711e5 0x129472344b18962 0xd1488c4e478102)))) (q (q (q (w 0x4be0978d929ec3 0x11c2502ca0519a9 0x42e47e38e2f01ce 0x1f9e31487e69b27) (w 0x27527e3c2fd103d 0xe42e649d5801a 0x18fc57140398b0e 0x1d8c14f87a6a0cf)) (q (w 0x3cd46c98b56853f 0x105c89450cf8ad6 0x2ffe3ab8bfea1a3 0x1f240888be51841) (w 0x2f964518aff1156 0x34c06b820f0151 0x1c09380a69843 0xe744a340a78426))) (q (q (w 0x129c86550d99372 0x18844b750cb92aa 0xecc171830692df 0xc1e2b9815e85c7) (w 0xece49c810312b5 0x11f2821c2052085 0x18047c7447d8042 0x1a2c7b14f8f842e)) (q (w 0x1d2c500872d094a 0x21cc0c9902c8d17 0x58405580b903ba 0x125404190b90a62) (w 0x20146e086a50dd2 0x51c41e883f1a86 0x8844f58415197e 0x459c330865d03ca)))))))) (q (q (q (q (q (q (q (w 0x9a433885fd0be2 0x2bcc52989b90d6a 0x20e57b890f128e 0x27aa055c4390445) (w 0x243c04180ab1f6e 0xd2c73f40838c02 0x26e44a382691736 0x2ae4f58ae5043e)) (q (w 0x40c03984d5227d 0x28c205cc3270482 0x251c3a9907d11be 0x294c35a83270172) (w 0x105c67c40b995e6 0x43645338a310206 0xf2c3a98ecb1b3a 0x8c278819883bb))) (q (q (w 0x9ac4e481bb036e 0x20cc40988b70ffa 0x251c081913f1062 0x90405c8923043a) (w 0x2ac1e581dd0d6a 0x2bcc0418a5313a6 0x173c0f28a0b14b6 0x459c286860112ce)) (q (w 0x2f02011c5fd0be2 0x15d43b640838aea 0x2e62b88c1e8157 0x66612b83fd06f5) (w 0x77649b80011271 0xff64d480011355 0x13563e381111499 0x363a278c48d0d1d)))) (q (q (q (w 0x451745318aba 0x17e44ea4575943e 0x19862b6858b0b0e 0x1db62f885fd1c31) (w 0x13023e3c32717bd 0x2d0a491c47108de 0x110c3bd82f509d2 0x259e7188e150892)) (q (w 0x288a5e0c3a923a1 0x8842a24bdf92ae 0x36fc3c7882e8a8b 0x110416b8774983f) (w 0xbfc7604dbf87a2 0x17f44854ec194e6 0x2b84612502d8be2 0x110620b83d30882))) (q (q (w 0x15740a78cef070d 0x309e1a58c2695c3 0x28ea47dc5ff11f5 0xb7c04d4a3b8bfe) (w 0xb7e1c78b468137 0x3aa677c63b1e91 0x83c4a640eb8462 0x36362fe8d8c929b)) (q (w 0x417a809c5712025 0x19448e2505f8ae6 0x32be3288caea173 0x2a2a4a8c23312a1) (w 0xf6426a4a8b8c8a 0x2f0635d8bc089ab 0x157a46bc6bd11ad 0x14047ea455f8696))))) (q (q (q (q (w 0x76e11981da9fab 0x13aa119c6b5174d 0x7cc42844eb864e 0x23d631188f490a3) (w 0xc7a273c4e72131 0x188c4b542b7856e 0x25ae0828cc2863f 0xc925aecb6b16b9)) (q (w 0x21147cb42b7856e 0x259e4228966864b 0x36406883090181 0xc262a98e4081a3) (w 0x2e9e4a3810b13a5 0x330e1a58b310709 0x42da7cbc21f1e51 0xc1460950998906))) (q (q (w 0x3512609c7130d5a 0x16fc59a4d458ed2 0x46e285bc21f1f2e 0x2302871c477105e) (w 0x2e7c62148c188ee 0x439657c8e40973f 0x1cc462383050d59 0x338453346ad8e8a)) (q (w 0x34942418f72988f 0x2b5a7b9d025208e 0x16cc3bb50f38e86 0x450b50f58eb2) (w 0x2c847f850fb944e 0xf645664b219b32 0x43f62458692959b 0xea61d583a90705)))) (q (q (q (w 0x326a1d5c12d22a9 0xa4c1d78021003a 0xd2c13486b91802 0x44ea00ec2410ce2) (w 0x43fe0fe8417081e 0x304a7fcc1231ff1 0x1d243558251096a 0x12d67878f0d0cea)) (q (w 0x17942eb8269093d 0x18ac1c28f2d0b2a 0x2bfc5478a8d0afa 0x53c2ae87eb0fd2) (w 0x1652315c10b0696 0x53c796849f893e 0xb1e1c782c69827 0x305c44189cb10d9))) (q (q (w 0x20e441f8e330fe2 0x1b9c15d87069c67 0xa9c6218f210a56 0x154c5798b231402) (w 0x3cb63a5872d162e 0x23a438e8627173d 0x10d402d859b1a72 0x1e342a98f2d092a)) (q (w 0x240c41f8c170c2e 0x1d4c57985911082 0x53c53b8a21082e 0x166e41f8c170c2e) (w 0x298c2cd839f0ea5 0x251c4e98fb10872 0x189e2b58b168b37 0x30ea6d2cda51065)))))) (q (q (q (q (q (w 0xa945ee51098696 0x2b8c0118a491e46 0x1cac533859b1e52 0xe74510874b1d96) (w 0x28c41c9839913d6 0x26e432687531b3a 0xe4c4f589d315a6 0x26e43a990d90732)) (q (w 0x55c2148b5a8047 0x3b2c5338a311aa6 0x3c8c0c18f628b37 0x399a5adca211492) (w 0x2d6c85d855f0d6a 0x294c134874b0e5a 0x204c6a1859b15e6 0x2adc41c883d16d6))) (q (q (w 0x10a4011864d1462 0x274c1a58ecb14ce 0x166e6ce8753072a 0x310a5adc08720dd) (w 0x354e33c8dc10dd2 0x1a2c78e85f122cd 0x20f46a18d531492 0x105c1348b17070e)) (q (w 0x154c5338a530e5a 0x53c7658af30e96 0x1d4c1cf89471336 0x8c13f859b0872) (w 0x1a2c6ce8a308d17 0x12ec27f8ea68d17 0x1cc1038ca49aa7 0x185c7818172994b)))) (q (q (q (w 0x305c2618a7700ce 0x2b8441f84950fe2 0x105c134814f070e 0x154c5338a531462) (w 0x8c7658af31b3a 0x1a2c510859b128e 0x42ec083855e8d17 0x350c409883916d6)) (q (w 0x3b0c4e24e67907a 0x3b0e7338384938b 0x28c40118269210d 0x1d2c39f8a671b3a) (w 0x2e9c7b18a209e07 0xb476e4ba781e6 0x28847918f63090e 0x29245d38b311492))) (q (q (w 0xe3c4e9834b1cce 0x1cac3968f030ea6 0x296c6ce8a310e96 0x8c13f864d1416) (w 0x1a2c4f5859b128e 0x8e2cd8947028e 0x8e0118af314a5 0x3d422cdca7b1a71)) (q (w 0x3f04735468b8c02 0x15b42f88f1c93a7 0x210442a91229417 0x1fcc455896e9493) (w 0x2847d5496f8fd2 0x3c0e0118a62974f 0x298a791c95714cd 0x9a46614fab9d96))))) (q (q (q (q (w 0xc540694cc3829e 0x311e7d58c46862b 0x1f240b88283166d 0x29dc62688950fe6) (w 0xd2c2ae814f0216 0x3eae23d83ae8507 0x1d2a73cce6d1cf1 0x3e044f54fc18ce6)) (q (w 0x42c853506f928e 0x442e4878a62a1b3 0x2b7252cc4a714b1 0x2cba889c56d0be2) (w 0x28fa88bc5fd0262 0x3a7c25e4f039e06 0x44661938cfa9d3f 0x4c4097802f20a5))) (q (q (w 0x34de3928d36825f 0x692386c70d1551 0x346a88fc5a90b92 0x15cc6c05121871a) (w 0xd2c1194d8182b6 0x3a6420c82f8a247 0x40c422442f9903e 0x106619083d10d9e)) (q (w 0x1b9a818c12b0321 0x3b02284c2ef0a12 0x82c7084ec18c42 0x44c631090f8a257) (w 0x44de1e183511f45 0xe0a0c2c14f0309 0x334e5478a8d19a6 0x2eaa89cc2a71e41)))) (q (q (q (w 0x14a46214bab867a 0x141489c8d38a27b 0x17a4220513989fe 0x45067ff881e8883) (w 0x13128a1c5e919a9 0x2afc85f51458112 0x7e43148c0ea17f 0x45263ab9147883a)) (q (w 0x374a8a5c8831035 0xbc5ee4dd380ce 0x44ca8a6c7371e8e 0x3a2e1e883211d16) (w 0x2ff27e7c5dd1f9d 0x2f9c58188a30e3a 0x105c6814b038c46 0x453e2ee9146a267))) (q (q (w 0x453a8adc5e31c91 0x178c79c514f8eae 0x3c2c8bb825a9e73 0x45865bd84831226) (w 0x16648b3cc851529 0x5242b29166a2d7 0x459e31181f3150a 0x39aa6bac2ef1ae9)) (q (w 0x13f4054516d89c2 0xaec1988da701ae 0xfcc29183b881af 0xf9c3c243318682) (w 0xf9e0888f308773 0x150c3d482e30e29 0x180c74d86410df6 0x3b9436b8d5f0be6))))))) (q (q (q (q (q (q (w 0x2742171c7631306 0x4447f144fda242 0x318663089d09fc7 0x4692872c55321c9) (w 0x2c241b151218aa6 0x444584c34b0796 0x17cc3018e9aa2e3 0x45d61f989d0a2e7)) (q (w 0x404680990110021 0x45a782c6751e09 0x3e8c012815102aa 0x10541a58c391876) (w 0x1f245248c00822f 0x378e3228de29493 0x2742809c15d0961 0xd4c857476b8ed6))) (q (q (w 0x28c46238a20a15f 0xfcc1988462a2ef 0x1a7e34f910087e7 0x8ca7dbcfb713a1) (w 0x8ce1a590bb1f56 0x15f27d5c0730655 0x4d456351798bba 0x2d660858b58826b)) (q (w 0x53c86f81d30b29 0x22243f988410aba 0x42c484887f151a 0x117c8be871883a7) (w 0x29128bdc3450aae 0x1b6c39881b50e16 0x36cc23b86970d26 0x45ec48b820900e6)))) (q (q (q (w 0x82657289ab1306 0x2bfc63991630b05 0x233c1c28839151e 0x41ac40d88211b76) (w 0x316433a8a2904d2 0x8fc1048a330eae 0xef41e282392136 0x3cc459b90bb1222)) (q (w 0x26ac51585dd0216 0x3a52104c34b15ca 0x245c38e83450aae 0x2e0c47b8c670afa) (w 0x82441987c90fe2 0x2b942ee81d31356 0x2c6a104c10b08ca 0x2bc1608cc70e16))) (q (q (w 0x260c5198b39015f 0x20ac5478fb08e17 0x2d7c84d8b37148b 0x256a59bc0011306) (w 0x1c2c59b83f91912 0x2b9410491770002 0x1c2e1348ec28413 0x2ba639c9571425)) (q (w 0x2a4462040af8e7e 0xd141348915070a 0x53c579845f1432 0x71c05089149913) (w 0x25640c9889d01e6 0x2f147f587f102de 0x437c41f81f30c46 0x25fc644840b036a))))) (q (q (q (q (w 0x53c1a58ae51352 0xf942ab91aa978b 0x2b3444e8959122a 0x20e441f8b6b0fe2) (w 0x2bcc50c8269070a 0x2bc8bb8bc508a6 0xd2c0a78c731446 0x8244bf8a131352)) (q (w 0x292a057c75315ca 0x9a45ee83851cce 0x26ec34d834b029e 0x8262bb8a3314aa) (w 0x246c1a285570b79 0xb426043e58c42 0x16f62438f631dba 0x155c5299077173d))) (q (q (w 0x24744b08b650b16 0x42ec6588e6701e6 0x125438e85bd07ca 0x240c44e91010b2a) (w 0x21045b587f1182e 0x2bcc1ad8839107e 0x18843a5872d0e56 0x3b721f2c14f0696)) (q (w 0x121c7b18bdd006e 0xd2c1f288588b7b 0x16f45798a430292 0xd6c3a5872b0e5a) (w 0x3b2c4ab820887cb 0x2bc3a5872b15e6 0x7242ccfb715ca 0x399c6048319186a)))) (q (q (q (w 0xd2c13489430d6a 0x216451389ab1452 0x1cac39682090b7a 0x2bc579874b1d96) (w 0x2be7db8ae506b6 0xb5c2b189771f55 0x399c00e82930d76 0x1ad407289430d72)) (q (w 0x2166134834b0482 0x1c4438c83131791 0x42c1194313889a 0x43b248dca231496) (w 0x2ba48ec34b1cce 0x36ec64540af9b3a 0x290e52290ba92ef 0x2bcc3a587431451))) (q (q (w 0x2f266ce89aa978b 0xc641de831308bd 0x3944a1801d0d96 0x3b2c49f89bd0d6a) (w 0x2b94496843915e6 0x2ee481b43138ea6 0x8fc5bb4bb99222 0x640898edd08ee)) (q (w 0x10845dc881b1c12 0x17745f9906b189a 0x9a43ab86210aba 0x24fc4de893922ee) (w 0x3b2c39587430806 0x10e43a9874b15e6 0x24b44a0846506b6 0x3edc49e85770696)))))) (q (q (q (q (q (w 0x8fe7c080af15ca 0x1d2c395872d0b79 0xd6c49e823f126e 0x3e040578ae51f6e) (w 0x3edc7c080af0626 0x3e3433d8296815f 0x1c641ec8f3f0632 0x141403389272336)) (q (w 0x29ec8158d390c0a 0xd6c33c8d530a4e 0xd2c2a9866d0b7e 0xd74147423f926e) (w 0x2a6440985810ef2 0x11dc41c883d15fe 0x12ec843831900ce 0x14ac2938d730986))) (q (q (w 0xa1436586d92056 0x1d2c49f872b04d2 0x1d5c11f893d15e6 0x24dc0ee855d0046) (w 0x16fc2e7892d06b6 0x24e479485530cda 0x1cb42de893c847f 0xd6c3a583130e56)) (q (w 0x40ac2828da0850b 0x1e3411f8d4715e6 0x3ca42a9866d0b7e 0x24ec5808ae5050a) (w 0x10d402d8d38847f 0x330a142c55314f6 0x26ec52f82978216 0x3b2c8528b391446)))) (q (q (q (w 0xc4e23286790e96 0x288c4dd82831465 0xa0e79486171d96 0x18fc4dd891b14a9) (w 0xc4c6a98283094e 0xa0e2a98f290cda 0xa0c189cecb1481 0x822141c23f15ca)) (q (w 0x1d2c7658d9d0e56 0x8fc1418ae515e6 0xa0e7c08fb7015e 0x38640ec885922dd) (w 0x12ec5008b9f0a56 0x16fc57985ff050a 0x76679485530cda 0xeea33dc10b1a59))) (q (q (w 0x1cbc40281ef1b12 0x1d2c41f89150e52 0x11341a284531be6 0x14ac38b84291f62) (w 0x1d4c33d897f143a 0x19b42df85cf0c2e 0x7640a78f290aa6 0x2b32226cae50872)) (q (w 0x256408181fb1b4a 0x19c1a2867b122a 0x14140118d390e32 0x34fc2fe860509fe) (w 0x185c1a5814f089a 0x154c33685cf1e52 0x14145798da0889b 0x114e2a9866d099e))))) (q (q (q (q (w 0x1fc40f7c1ef02d5 0xd14033883f122e 0x130c08581471f62 0x14ac2938a130e2e) (w 0x11342298e9b03b2 0x16fc572878d0872 0x367479485530cda 0x16f414b8a1483b3)) (q (w 0x28d43a5872b0e5a 0xd6c13483851cce 0x53c4d68a390696 0xa5c5798a36852f) (w 0xa5e2328d9d144a 0x2bc11f8ae503b2 0x2be1418f811f6e 0x3ec20ecc6291bc1))) (q (q (w 0x1c9465a405380a6 0x115459b8a32847f 0x8cc5148c9909da 0x41fe8983144e) (w 0xa0e6ce85770216 0x2bbc0a7870b1431 0x26a45098a170696 0x53c658444d86b6)) (q (w 0xa5c0728a2912c2 0x289a14bcd9d0696 0x82414b8a3507ca 0x367457986771d96) (w 0xa5e3a587291992 0x337c4a78a6f1c45 0x17fc14b89ad1792 0x1e1c66486cb0b9e)))) (q (q (q (w 0x3b2c22a87290f0a 0xa0c22687530e96 0x1d3a141cd9d03ca 0x19442018b5f08aa) (w 0x26a2141c35b0506 0x74e4d689ab03a6 0x177414bc55d1809 0x3cfa1f2c1e50216)) (q (w 0x864790895b0d96 0x1d5c1348c51144a 0x284c59c8a290696 0x18aa226c7410e86) (w 0x15740b787eb013a 0x5241ad81e50216 0x114e2148cf8813b 0x8644ac810307b2))) (q (q (w 0x27604e8a151446 0x113404e83e517bd 0x321c4dd409d8e7e 0x16f48bb809d1352) (w 0x1cac39687430e7e 0xd6c0f284590e96 0x3e0405782830ea6 0xf965798a28813b)) (q (w 0x289c509810b0466 0x401446d862a889b 0x2862276c34b0aba 0x13b43f4462b95e6) (w 0x310448a44eda00a 0x256410c8215142a 0xd2c3f4882b159a 0xe14134862a8cf7))))))))) (q (q (q (q (q (q (q (q (w 0x53c276867b151e 0x45dc22681e50696 0x2bc04e8f810506 0x8644a7444d9b3a) (w 0x26ac2ae81d31b1e 0x26e46ce834b1352 0x3e040578283089a 0xa0e69a88d683a7)) (q (w 0x26ac51388591789 0x3b2c104843912ae 0x74c6ce8af30cee 0x1884695409d813a) (w 0x2ce40008a2283a7 0x272104c74f170a 0x13c3fb409d95ca 0x303c1eb83c505fe))) (q (q (w 0x2bb457580ff0226 0x74c66087571186 0x74e2ee855d0c42 0x3167c0809d0189) (w 0xf14178908d184d 0x1b3c366801d1836 0x24f407286b50d96 0x1cac39682690b7a)) (q (w 0x24dc579874b127e 0x11941ad8757018a 0x2c043c6892d1282 0x274572875308b2) (w 0x392062cf81015e 0x1d2c49e87291a82 0x3144a38e4b16be 0x1154496892b06b6)))) (q (q (q (w 0x2740578ae50ea6 0x367449c40af9f02 0x2767c0809d015e 0x1884575871d181d) (w 0x27604e8fb6815f 0x1c2a062c9791941 0x6845a742ff8696 0x37d20d0c7690c86)) (q (w 0x190c70e444d89de 0x17f459744598e8e 0x13be25284ba89db 0x341a2dec8630081) (w 0x56c7b5467b9e76 0xd3c527470b823a 0x1d0628286e6869f 0x1b8242cc4a71d45))) (q (q (w 0x16fc33646e18676 0xaec37348638cd6 0xfd40d381c69237 0x251a052c2bf014a) (w 0x9541d541a7a216 0x17742f18958838f 0xeae01684d684ab 0xfd620d918d0821)) (q (w 0x2a055c0ab0029 0x8c51f4411891e 0x24ae0008a24891f 0x288a4a3c3cd1641) (w 0x25e649b8a131642 0x19b22cccc3f0b31 0xf44410454f8a9e 0x268620e89a0937b))))) (q (q (q (q (w 0x28764ac800112b5 0x8b61208b6b0459 0x8b611685cf19b5 0x29dc38e90430231) (w 0x1fcc5758c8502de 0x228454685651156 0x2742527c20b0caa 0x80c5ff402b8056)) (q (w 0x22365fe888c94df 0x1ed22cdc5530b35 0x1b2c4cc4a7b83e2 0x23dc6128ed70b9e) (w 0x154c5b587c9109a 0x19fa4ccc3cd0eae 0x36740ee467f83e2 0x246e48d871295d7))) (q (q (w 0x2bb637b84ad0d5d 0x3d4439b83470d65 0x40ec8e74135826a 0x304c48f8170965f) (w 0x175c5478a8d0fe2 0x20dc41588330bca 0x15740a7810b150e 0x247e0008c47079a)) (q (w 0x24260008909188d 0x1b9a56bcad713a1 0x4941bd42ed85da 0x90464d4b3786ae) (w 0x18640804bb98696 0x2f161e68f308203 0x45a5fec40d226d 0x1eea08bc3cd03f2)))) (q (q (q (w 0x46dc7138159004a 0xe14839836106c6 0x119442087c91812 0x10547d143618696) (w 0x3612609c15717ff 0x24ac50a4c1b90aa 0xe0c85783869257 0x1b243694c2788ca)) (q (w 0x2b9c46682b50636 0x16cc279851b1032 0x384c3ba8bfb0f2a 0x292447b8903184a) (w 0xf341a584650eae 0x13ce33d89d0856b 0x146e23283d71d59 0x18a421481ed181d))) (q (q (w 0x3fc089851a8b67 0x19ee2b6903c8a37 0x274215ac4170569 0x4ac4a746c99f12) (w 0xad63b882b48da7 0x451a3bac60d12b5 0x341475148cd8eaa 0x14f47df8e5295cf)) (q (w 0x2c5ed45498a92 0x303e20b80ae97b7 0x414a61ad18f1371 0x216e6fe813910b6) (w 0x256a61fcc351345 0x303a628c9dd07a6 0x153a607c14f0416 0x51c7dd454f842e)))))) (q (q (q (q (q (w 0x32ec71b87f698e7 0x1fcc72d841b1bba 0x105c23288551082 0x322618c8cfa990f) (w 0x30da5edc01117b5 0x284a64cc4170eae 0x10546f44c9ba262 0x1eb63d686549963)) (q (w 0x16f60ff85df0b79 0x4162660c09d13b9 0x51c6684cc78796 0x10a4556894a99b7) (w 0x240a4a5c1470c52 0xd640554d059f66 0x1b0435f8f8c8157 0xd2c085891f0aba))) (q (q (w 0x20cc3f88e7a86b3 0x10547f946bf959a 0x34ae0f38bb6923f 0x6ca6a0ca911f61) (w 0x236c1ac83850d3a 0x2a1c651882b151e 0x311c0a7834b079a 0x27420d9c55d0002)) (q (w 0x33a44a443598726 0x1a761a58a8706c6 0x1a7446dcafd130d 0x674591469d9d96) (w 0x2cd40e089d5086a 0x6762ff85890f0e 0x3b9469c86dd0925 0x197400280810f06)))) (q (q (q (w 0xcdc29382850966 0x1ca4395872d033a 0x338c5798d9d0e96 0x276a0cecaf70ea6) (w 0x1d5c62541c192f2 0x24c465189dc9897 0x1a7634e89489947 0xef40e08ca31896)) (q (w 0x468c15683bb0632 0x8c67186cb0d1a 0x367457b89d1033a 0x3c3a5872f0e52) (w 0x2c8c03184951a72 0x27476584330102 0x1c6415086908383 0x124c00885c90382))) (q (q (w 0x1d2c39585530ea6 0x7060408d39000a 0x2e7c38c830b1739 0x2c8c0e084830a02) (w 0x154c57980811a72 0x706765809d033a 0x27441e68ce30d39 0x2740ce802315ee)) (q (w 0x3bbc3c944339d96 0xf344bc84330eae 0x2bdc4e88ce30c2e 0x3b2c04e819d0046) (w 0x429c4ed44339b3a 0x3cc219893113ba 0x542e4816101e2 0x1b2c28082c308de))))) (q (q (q (q (w 0x35cc79086e90e0e 0x2c8c25d8ea3054e 0x3b2c57981c1086a 0x154c04e8ce30c2e) (w 0x1cbc3968d9d0ea6 0xa9c6b940f18e96 0x586293852b1646 0x12ec75191391135)) (q (w 0x794142866d10c6 0x154c5798d9d01e2 0x3c82078c75302c2 0x58618582bb0dce) (w 0x154c7538c43173a 0x2e7c1538d388383 0x1c1a142c5530e2e 0x204474828502c2))) (q (q (w 0x1cb421a8527162e 0x3c43a58d9d1e5a 0x3b2c5798753033a 0x338c57540f1813a) (w 0x676671893082c3 0x58401183cd0371 0x8c82e892682c3 0x173c0b085ff0c02)) (q (w 0x79433189d1082e 0x2504794855315ee 0x2b94078819d19c6 0x7020b0cecb221e) (w 0x27420cecae32272 0x28cc0d981b995ee 0x5845118d9d0367 0xa167658ae513da)))) (q (q (q (w 0x17c42ff913d1a41 0x121c2a98b2315c6 0x3c469c82850902 0x2a446e742859d96) (w 0x504085834b02d6 0x43cc2b985a913a2 0x19c07881b30e86 0x81c044808110fa)) (q (w 0x584142808f124a 0x6ce7658ae513da 0xa9e1c981251381 0x28ca161c6011ff1) (w 0xe4e0a0814f1c5e 0x40c1c988ed02d5 0xd2c16189690796 0x288c34d82a713a2))) (q (q (w 0x249443e82070366 0x19c044808f0102 0x27b40b080f1050a 0x1d4a0d9cecb15ca) (w 0x3fc20cecaf3033a 0x8e462c428590aa 0x198c1b4872b0b9e 0x154c4cc819d0e96)) (q (w 0x3b2c0118757079a 0x58408581b301e2 0x1c5c18c8b08833b 0x3dd4303852912b6) (w 0x2e5419b81e50cc6 0x3d243a98f290aa6 0x105c3a587430e56 0x6cc078819d0002))))))) (q (q (q (q (q (q (w 0x27720cec1610216 0x198c6ce85cf052e 0x674794855303ca 0x58457280f10216) (w 0x105c7f9419d8372 0x27ec1e58bb4852f 0x105c0a78297091e 0x3ca42a981e50cc6)) (q (w 0x276c3268af713a2 0x3674509433795ca 0x584078819d066e 0x105c61d419d8366) (w 0x79450243378696 0x1b2c8b48b228727 0x23dc0b5877900ce 0x2b3441987c90fe2))) (q (q (w 0x37fc1a583d90206 0xe4c4ee89531fda 0x173c30085f113a2 0x2b8c57b8d8d03ca) (w 0x1d5c79487530aa6 0x6cc0b08ae504fe 0x586078819d1b3a 0x6740b0908f091d)) (q (w 0x2dea078c0f10c9a 0x5862a584831d62 0x31fa0cececb1375 0x3bdc6798e45000a) (w 0x121c579858b0e5a 0x211c59d41b39eca 0x26a44b681b301e6 0x18142a741b38b22)))) (q (q (q (w 0x10ce2448e448727 0x2742293c60d1ea1 0xe3c4e843f187e2 0x1e00382d8871f) (w 0x3d5a16cd1a721b9 0x30222a7c7430ad6 0x243c4e8468d9082 0x211e0958bc28d3b)) (q (w 0x450244dcda913a1 0x26da476c26d04de 0x2d0422e490f813a 0x12846aa445d88c2) (w 0x259e87a896688c3 0x3e748618d2710c9 0x15c86049798ad6 0x3c4424089790b0e))) (q (q (w 0x15ac6fb87471c32 0x30fc8a149799da2 0x27063b889a3129e 0x26b24fdc1eb20b9) (w 0xf3436283631332 0x3cc4db809d1346 0x51c53d4a058696 0x253c0f589c094f7)) (q (w 0x2a3c85f4a919346 0xf443f587e90bae 0x29ec89b816f1bd2 0x30fc3da4a7b83e2) (w 0x51c14b89d1026e 0x10e421480f30ee2 0x2cec1e6833695cb 0x26a40798ae5125a))))) (q (q (q (q (w 0x7ac369892c95cb 0x1b4e4d48ae503e2 0x268a572cf9513a1 0x1b4e3698aeb921e) (w 0x26c40a3842914f5 0x3cc4d289b715e6 0x29ee48789a30da6 0x24b40948a0513a1)) (q (w 0x1b4c4878a9114f6 0x26ec58c8b848da7 0x26ec76589b6921f 0x2742369c6d3140b) (w 0x3e0c70c4137826e 0x3e741c1814108b2 0x24d44d5856b0e8e 0x26aa53dc4150da6))) (q (q (w 0x1ddc2e78db5223a 0x2a345478a7b0e3e 0x274455f8a971376 0x177462e4a7b925a) (w 0x2a6457f8a7b1352 0x26da53dcb6b1e62 0x27443a38a9199e6 0x110c4268b6b1e62)) (q (w 0x173c10988e495ef 0x26ec66a89c114e6 0x212c55f843915ee 0x1cfc67948e58886) (w 0x26ac74389b71376 0x3cc44e8884b11ca 0x1054221884d16d6 0x2b743968a9091cb)))) (q (q (q (w 0x24d438f87770b9e 0x213454c884b151e 0x26ea49ac4150886 0x173c3b68cd51bee) (w 0x24d44d5856b1b6a 0x3cc44e888e51352 0x1054221884d16d6 0x212c4268a7b135a)) (q (w 0x1db620a892d0886 0x1e92472c54d1729 0x268a49ac6fd1406 0x3b2c4dd809d0d8a) (w 0x433a501c9b91383 0x375461f89a90c16 0x240442a88a71fe2 0x10743148a731206))) (q (q (w 0x133c326896d0c92 0x82c76589bb09a6 0x280c4e89069125a 0x280e04e89a31372) (w 0x268c10589a51c91 0x29ee4d58cab013a 0x1fcc546856522d5 0x26cc53d88ab1142)) (q (w 0x26c4271814f1e4e 0x2744d1820b15e6 0x26ac4dc86231356 0x29ee4e88a9f1406) (w 0x514869801b105d 0x5d46558baf029a 0x1fac45187fd02de 0x178c08187c119ba)))))) (q (q (q (q (q (w 0xd3417a8a6a828b 0x174c88684490e4a 0x2a34429836315e2 0x1fa43f88b6b0f82) (w 0x53610583cd0fd6 0x253c5e180f31546 0x26cc4d2820b028a 0xf342718af31362)) (q (w 0x1db20a2c09d1346 0x51404e89a3079a 0x268c1e68b02828b 0x18648214449813a) (w 0x4342248a950eb2 0x26c44d985e301f6 0x112604e89a315e6 0x3cc2248bc3129d))) (q (q (w 0x7e44d5814509c6 0x2744d189b914f6 0x37344d141459406 0x11262ee855d013a) (w 0x26ac0a289a91372 0x4a44e841459406 0x174e1e68b328253 0x1f023b6c6d31371)) (q (w 0x5363f5814d0bc2 0x177404e91491345 0x280e0ce89b91352 0x1da422c80ef10c9) (w 0x25e433b8e190952 0x15ac8308df70912 0x341c3a1814515e6 0x26e2077c76d1406)))) (q (q (q (w 0x173c04e89a32292 0x26ec3b68a0316ae 0xd5c4e840ef81de 0x6cc4e18750828b) (w 0x274404e89a31632 0x293a0d9c4491352 0x188c0fc85990936 0x6cc496814f22b6)) (q (w 0x7e457989b1134a 0x26ac4e0809d1346 0x30aa077c9b901de 0x30ea0d9c6cd0a6e) (w 0xf2c61b82050e3e 0xe361c689d086af 0x3172224c15d1ff5 0x6ea3b6c88911ee))) (q (q (w 0x1db62f4876d0ffe 0x2742125c24b13a1 0xdd44e84395872a 0xde61bc89d086eb) (w 0x27421bbc37713a1 0xfbc4e843e387c6 0x4c609889d087df 0x27421bdc37b13a1)) (q (w 0x29c44e8437d86fa 0x4ee1ad813a8fff 0x2742099c13313a1 0x4744e841218242) (w 0x49609289d0823b 0x2742096c12d13a1 0x4e44e8436f86de 0xdc61b889d08273))))) (q (q (q (q (w 0x27421c5c38b13a1 0xdac4e8424f849e 0xd561aa89d086d7 0x27421f4c3e913a1) (w 0x9444e843eb87d6 0x95e12b89d084a3 0x274212cc25913a1 0xd6c1cf48659596)) (q (w 0xe861ad83a0873f 0x97a12dc35b04b5 0xdb44e8425f86b6 0xffe1ff89d086db) (w 0x2742444cadd13a1 0xfec4e84979975a 0x270667889d087f7 0x27424e1cd5d13a1))) (q (q (w 0x35bc4e84a039aca 0x29ae68c89d0949f 0x2742538cc8313a1 0x2fe44e84a7b99ee) (w 0x2a7e68a89d09523 0x2742551cd6913a1 0xd6c2044acb9ada 0x1eae3d589d08813)) (q (w 0x2742146c28d13a1 0x2ba44e84ac99592 0x2ba66d589d095bb 0x274257bcec913a1) (w 0x39744e84b039a36 0x2cce79d89d09613 0x274259dcb5313a1 0x41a44e84b419fee)))) (q (q (q (w 0x27fe4ff89d096a7 0x3d1a3dfc7bf13a1 0x3a244e84b9d86b6 0x2ebe6da89d0975b) (w 0x27425fccea913a1 0x415c4e84c4b9fa2 0x317671a89d098b3 0x2742641d01713a1)) (q (w 0x41ec4e842998532 0x32ae82d89d09947 0x4fa674cf8513a1 0x3b7c4e8413f86b6) (w 0x33ce73b89d099e3 0x274267bcd2913a1 0x46144e84d159b5e 0x2a2654489d09a33))) (q (q (w 0x27424e6c9cd13a1 0x2cb44e84b2b9656 0x2d265a489d0965b 0x274268dcedb13a1) (w 0x2a844e84b5196a2 0x100e1ad84029543 0x2742690cd6313a1 0xd6c5774d279aae)) (q (w 0xc601889d095df 0x1632499c35b1265 0x362c4e8458d86b6 0x355675989d09a53) (w 0x3b72058c0b113a1 0x8d44e84d5786b6 0x1461ad8050846b 0x27426aec35b1afd)))))))) (q (q (q (q (q (q (q (w 0x408c4e84d63a2aa 0x35a682789d09acb 0x27420e4c35b0391 0x348c4e842df85be) (w 0x2d2e5a589d09a47 0x19820ccc19913a1 0xd6c4ea466186b6 0x35b688989d093ab)) (q (w 0x4582163c2c713a1 0x12d44e84d6f86b6 0x35fe88589d0896b 0x45326c2ce1f13a1) (w 0x4bc4e84d8986b6 0x69e0d389d0825f 0x27421f9c3f313a1 0x71c4e84b37966e))) (q (q (w 0xcc619889d0838f 0x27421adc35b18fd 0x445c4e8470b8e16 0x362e78289d098ff) (w 0x274242dc85b13a1 0xa9c4e84d8d9be2 0x18ae3158a1e854f 0x28ba48fc157123d)) (q (w 0x19d487e49d1991e 0x111608384449b1f 0x28a25ddc7571775 0xdea6d0c62b0002) (w 0x36a63bc8239077a 0x36ae1aa83e906f5 0x6926d7c21912c9 0xf645524db58b8a)))) (q (q (q (w 0x3c7c3364aa58222 0x37366a38ac51a92 0xc5a6e7cacb0d25 0xb14203901908ae) (w 0xc5e1e189bc858b 0x2eea203c7270975 0x2a6c5df49bd8696 0x3d4455d4a9b8bc6)) (q (w 0x2eee10f8cf09577 0x331a6f8c56b1bed 0x12248a24cc7882a 0xd2c5228acc9beb) (w 0x4c01c8014948b 0x357409d85ad0b4e 0x189c2b587291e6a 0x32dc8b685aa8073))) (q (q (w 0x2b367ab901102be 0x3d1427086390b99 0x1ca40af846f0b5a 0x35f40084cb7959a) (w 0x2b8a6bec4a90b5a 0x32dc2d1cd7d0b46 0x15ac5668f350b0e 0xe470e4cb78c4e)) (q (w 0x39c2d680150c72 0x32dc313800d1ad2 0x11bc0ae8d7c8073 0x436c08f8efb0b0e) (w 0x32de313856b02ce 0x1d0c50486270b45 0x32dc01c81231ea2 0x32dc01c8123159a))))) (q (q (q (q (w 0x15ac2c486270ad6 0x29945228a628073 0x347a2d1c94512ca 0x3fac0f1879d0602) (w 0x1d5c36786cd01be 0x36a434440df8852 0x210a180ca9914fe 0x43c206fc75701be)) (q (w 0x37c1a886278eae 0x2104402890319fa 0x5042868591107e 0x79c3388a570b5a) (w 0x37e36686cf0852 0x347c5a1862f1039 0x1ec4392835104da 0x1b3c36680df0706))) (q (q (w 0x143423285770602 0x162c23b85a31f96 0x39ac31e856b0282 0x56c4a28a570b9e) (w 0x291c338860112ca 0x298c3ab80e720c2 0x29942d684290bfe 0x17c400a854f1be2)) (q (w 0x37e00980390bfa 0x37c3f58ccd1645 0x25940f381411cd6 0x16b40ad89450c02) (w 0x17f42f880150a9e 0x3c8206fc0130072 0x37c52843018682 0x17c400a8b810a9e)))) (q (q (q (w 0x37e2b580390bfa 0x161425e90850755 0x57c02b84c28757 0x12842d6855301be) (w 0xeac56384d682bf 0x12bc77d84a10ad6 0xe431e815f02ce 0x3674816855301be)) (q (w 0x180c73540398072 0x2e6c44540df8be6 0x455c76589591446 0xe6c4ed89a904d2) (w 0x57e50f8ce30ea6 0x285a1d5c4030e95 0x287c67183ab02be 0x371a0afca1f0d3a))) (q (q (w 0x153e45d83810e46 0x13f22d1c4a91d2d 0x190c3d1462f8436 0x2d7a40ec7470ed2) (w 0x12dc2d24a17a2ea 0x1cec0a28acc896f 0x3b454e4a458e5e 0x2a760008c4681db)) (q (w 0x318a563cd1512c9 0x2bfc7804acd83da 0x7546044b8196d6 0x99c0aa8384988f) (w 0xd2c623838484cf 0x136430a8928988f 0x46643364c63899e 0x1b643474cb79a8e)))))) (q (q (q (q (q (w 0x5740c44ccd8906 0xea41f04cfd80fe 0x2154420844316fe 0xf2c7d143a9882e) (w 0x39f43f44b7f8696 0x28ca68ac0f31e82 0x96a68fcecb0bde 0x1a3c2c5803705d6)) (q (w 0x19ce395872d0ce6 0xf341e587751461 0x19ce339874a8eeb 0x4429f84a51401) (w 0x96434788970a0a 0x41242c787370ada 0x284c2438d231ec6 0x1d4c1b88fc09403))) (q (q (w 0x280650984871402 0x28ca327c2690c9d 0x43a45184d7d9d96 0xef41e583cd12b6) (w 0xd2c4168f5e9b53 0xa4c01089c8905b 0xebc40988b70043 0x1b2c6d487e51062)) (q (w 0x426c35a826901ca 0x289c5798a291356 0x28bc34e8a2f19c6 0x28ba418ca2f1982) (w 0x350c88d4da9813a 0x33966728a689bfb 0x2f445f985cf17e9 0x35f420b87571796)))) (q (q (q (w 0xd2c1d58a31079a 0x28a41348753072a 0x37fe4ee89ab15e6 0x23fe134841711fd) (w 0x28bc4188da91bfd 0x284a418ca2f19c6 0x23e46124dffa29e 0x384e6718a2e91f3)) (q (w 0x28ba70fcfd50925 0x157a711ca331d96 0xd2c85d89c9004e 0x157c1d58a268abf) (w 0x2dac53f88131a86 0x388c4458839107a 0x28bc5798a2904d2 0x1b521d5ce131356))) (q (q (w 0x2a3c45d8c09081a 0x3943f286cf1056 0x1b146dc4c0984d2 0x20c451283ab1462) (w 0xeae517869d145e 0xeac709cda913b9 0x2da61aa8b688757 0x20f2711cef1152d)) (q (w 0x5141bb4dfd9bfa 0x38d609481909c5f 0x277271bc12b1ec5 0x3bdc4734e498eea) (w 0x184a473cf65046e 0x178c3e04e4b89f2 0x147c5ed47c187b2 0x121c34784c109f6))))) (q (q (q (q (w 0x8dc77b856d0e6e 0x2c2a27dc8e71eca 0x298c3e081ed0c46 0x11c2473ca3d12ca) (w 0x394e26284bb00fe 0x11d426080911aad 0x280c7b2823708e2 0x396e27d9021090e)) (q (w 0x13ec5018ce30ce5 0x3cc4734e5d890e 0x17dc2548e5d0756 0x396c03f80110982) (w 0x173c7b18e371406 0x154c78e84f90a66 0x13ec8108e530a7e 0x13ee11b84871eca))) (q (q (w 0x184c17d86d709e1 0x7fc1ec852485f7 0x28f44b28a2f09e3 0xa943a9894514c6) (w 0x19c27d8bdd0472 0x188453745258aa6 0x299453189651242 0x155c38487a30e96)) (q (w 0x298c278896491cf 0x8e41528751128a 0x19c27d88e7115e 0x22be3a58a2e89e3) (w 0x7ec4ef8cd51481 0x24ec04e8ecb07b2 0x28f451f895d1232 0x154c27d88af09e2)))) (q (q (q (w 0x169c292872b0aae 0x3d8c01680931aba 0x15b42df85f70b86 0x154c2ab853f05f6) (w 0x121c26084bb09f2 0xbea0fdc5cf09f6 0x325c2438f7b16f2 0xdc1a0825a89e3)) (q (w 0x14965bd85cb0dc2 0x8847b1802d0125 0x10d4890866b1b12 0x23a42a984fb090e) (w 0x19ac066871691cf 0xb46c48f62819b 0x96a51fc4870112 0x18a454d4a6f8546))) (q (q (w 0x28f44b28a6503fe 0x367440e894514c6 0x131434b85330e12 0x121c0168037207e) (w 0x2a6e01c906109f6 0x28f44b289bd14c9 0x364c55e894514c6 0x13ec11b8a9b1aba)) (q (w 0x26f62b5803920c2 0x3165bd82390189 0xd5c0eac1d502d5 0x1fec4f487f1036e) (w 0x328457a85251066 0x7fc062869b1d96 0x418407985cf0aee 0x19c3098b7b0472))))))) (q (q (q (q (q (w 0x13c42df8e4b098a 0x3161ec84870072 0x1d44785816104b5 0x28f20b0cb7b1d96) (w 0x25145318965018a 0x2dec262802f02c2 0x16fc2cf86131c96 0xe425384f1137a)) (q (w 0x3160fd84fb090e 0x58626790990965 0x1c4c47b86cb2311 0x96c65082a30f92) (w 0x14a4473909f13d2 0x12cc25c8a3f20c6 0x7ec2e784871c8a 0x259427d8945018a))) (q (q (w 0x3cba151ca630472 0x230c075869b0e8a 0x15b42e181ff1ec6 0x128c81682fb147a) (w 0x15dc53183d90546 0x25140fd81610b9e 0x314517896509f6 0x427c537871281d7)) (q (w 0x1c9c01b85291c8a 0x271c36b896315de 0x7ec24380eb16f2 0x31451784fb128a) (w 0x239c66389e881d7 0x243442e84b320c6 0x121c4a2896501d6 0x3ae06281fb09f6)))) (q (q (q (w 0x58624380f10ce5 0x14a40b08b9320c5 0x2bcc72284b30972 0x121c0fd80c501d6) (w 0x33344748612818b 0x271c1ad87370102 0x144ea86611ec6 0x31627d8487018a)) (q (w 0x1cdc2b7887b0275 0x121c06285870b1e 0x3f9400840c589f6 0x2e742398ccd0102) (w 0x2dc47fc87370ada 0x31424382370b0e 0x11cc29f8e4681d7 0x8dc2b78bdb173a))) (q (q (w 0x14fc2774161890e 0xa9469841fb8022 0x12ec5ee85570126 0x48c23884750982) (w 0x13ec11b81611ec6 0x3ac30585f903f6 0x40fa091c487018a 0x3ac2fc8123147e)) (q (w 0x135a062c487018a 0x1cdc5ed81fb1a42 0x4dc5e18f630cf6 0x121c0628d23046e) (w 0x161c2a982fa81d7 0x134426b84730976 0x314691823708e2 0x39ca091c0eb090e))))) (q (q (q (q (w 0x2b220b0c1fb0a96 0x48a0fdcd210e6e 0x3140fd848702c2 0xa8e45d86a88247) (w 0x7fc32d8a6d1b89 0x22bc4b28945147a 0x3cc50580eb09f6 0x39cc29985cf1ec6)) (q (w 0x7ec26e872b1f7a 0x161c2df8d23046e 0x48c2b68487018a 0x319a152c72b0e96) (w 0x26dc0ff89451926 0x25944a28a3d1242 0x2f7412883710ea6 0x39cc2998557054a))) (q (q (w 0x3d8c2c380f30b9e 0x48c505856d09ba 0x31469180eb03f6 0x31627d8487046e) (w 0x3ae2b7856d17b5 0x34a091c623145d 0x459452841fb9aea 0x2842152c26104d2)) (q (w 0x2a4217dc26104d2 0xf646bd43238646 0x272c8b3435b83fe 0x2a343108b12890f) (w 0x3bc4db44b3957e 0x1b4c27644b9935a 0x207a277c63b1c32 0x382a278c7bb1c16)))) (q (q (q (w 0x36744db45258c52 0x170e20a87ae8b3f 0x6746cc841d081d 0x26e44a78c3f03d6) (w 0x268c57185ff0c02 0x167c4d589b7013a 0xa7c37d874c881f 0x3bc4b6873f1016)) (q (w 0x19864db840f135a 0x26ac57980e91361 0x26dc04e89a30b3e 0x43412284f08ce7) (w 0x212c19b8ecd157e 0x340c0a9815905d2 0xf2c5bf834b135e 0x20943a5869d0806))) (q (q (w 0x26ec66f8673125a 0x26944d982050cc2 0x167c4d5809d1346 0x26b40778af31362) (w 0xe7a201c9b7081e 0x1d2c3a9872d1fbe 0x100c4a784f19956 0x27420789ad01de)) (w 0x403936e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1805979735667294212),(3,10201784453),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,76776124611458376238514308),(14,38387232159458098866987049),(16,59156649663194098976360092661241380869),(17,138555177050236),(21,8412152194057900466201),(24,9408979014205905846324),(28,15101255893),(32,56497869158021764166160151371535556628),(33,3468379734760782635015),(34,15503843504),(35,10551960982613844508679),(36,15503843494),(40,1139537709519003701),(41,572025878662783001),(46,572025878662660121),(50,7932847631706153353351),(59,1945608371646890016),(65,9076816019291618295955),(77,1207024624592855044),(78,2040001),(82,58337054090517623159799941),(83,1013422626637553797),(85,9076816011044274528403),(86,1720444884026662977),(87,38386973855493774584840214),(88,1139531663682060340),(89,127008492937429),(90,127008023117960),(91,936844939492425863),(92,9335160511064878801074),(98,1876181),(101,76473265994265715688210594),(102,8781663611061655445641),(103,7637744768020833730696),(104,62871743399174749788635270),(107,3914977999496187675971710406951044),(109,1445707163271413785),(110,423374100778622995),(111,9335065932723656384674),(112,1148544912331382946),(114,486445391383273513),(116,4685936918815998222361),(117,117112150016204),(118,61964717119177838510112915),(119,1135044006570106920),(120,16711950505),(126,15503483006),(128,1540284404982276118),(138,29319919505389520752607257),(139,37782510909645567746605080),(140,207993875794555023565875363844),(142,84122639949876),(144,86321663205428),(145,136353803935839),(146,117107988783156),(148,86321931657268),(150,84122639835188),(151,7859141721853539688500),(152,117108257234996),(153,86321663090740),(154,1108012516221624453),(155,117108525670452),(156,117107988668468),(157,5756068780064155664437),(158,628950012817080541043446350017),(159,954848892909838389),(162,12013690932),(166,3133424859191373293143475735843297000618663956),(175,9335065927771692523604),(176,14631338119),(177,3449191),(182,227806659927586938473215590408),(194,1445703311289425927),(204,9335083923479846879284),(205,15237906878391454023718),(206,136900472979496),(208,631415919036265032420110344324),(211,138546787024920),(213,423328047859794258857536158411816438046742),(216,11806335077677747380245),(217,309515538777373061912037949457),(218,1148524020670759074),(220,16711491636),(222,102265387180181),(224,76776087740495375929868492),(227,7121289984299857125428),(228,5111711971772292256281481385705525),(230,71636972226331059244212378),(233,2576175536713696768907899732140064),(234,84627131806907362793652232),(236,38386973855492675073212436),(237,8523364151436378431641),(238,1139528367697231896),(247,10330289283364003389448),(253,586846449257846766231025156228),(260,1139547609150980222),(276,13134568225872583925796),(277,1130524467044843668),(278,1032506372676056076587421311017),(279,139103590686896),(281,3800484189479333339156),(282,959372834441994292),(283,15369674915),(285,89462466222551896017911816),(287,27808430027330176501858324),(292,419244492735331101101125312557280397508614),(293,95119098552372),(295,92919806599220),(296,125905424130100),(298,954848891298914397),(299,125905692565556),(300,125905155432500),(301,774711505958502453),(302,1026915284316102788),(303,1026915284114505781),(305,262463237744544753136515039236),(306,3300654586388159879863221498903696558469988356),(307,170427658084359),(309,89464348038143194538647559),(315,16644710416),(316,126455515512999),(317,126455112851590),(318,126455515504774),(320,154484739457046),(321,2576140869556192473976843096408108),(322,1950128462002356249),(323,136349710696585),(325,139103590383803),(326,959367886975164468),(331,4686035980413332357142),(332,8265100717856723771444),(335,9408979023552426246306),(337,15237506057474526461990),(338,1148554259789586471),(339,9187437908347726225460),(346,4686036000755102949417),(347,2150158271677774314969489882955825),(348,307041168638452088749129302044),(350,12886237208),(352,9408979023550479835298),(353,123709353599123),(354,42374254122180900571708623038769758350),(355,9187347847899782553652),(356,14647097636781151133702),(357,13209409045030117236743),(358,102266259734690),(360,125909249695949),(364,42374213577181127046981053151580307589),(365,15385147558008279416877),(367,136903627644980),(368,139653413183653),(369,9408979014206778687574),(372,4685936917165254262831),(374,1135037413527748797),(380,8194885793540530675554462311194649),(381,1117023562759479335),(383,3800484171886341857302),(384,129757473153193),(385,188022998622293),(387,968389928563171462),(388,140203236532400),(393,136904231075936),(394,72240992360238507778736264),(395,15089999660526313381934),(398,314465182133603519358027694100),(399,436899747228794905),(401,76473265890690620839968820),(402,980563370873363775201135149088),(405,32038895664264827462058000),(408,9334921797192064974900),(411,4685765761686911057940),(419,135255434215631),(423,15385134050510213914643),(426,12550823988),(427,37782510824075525559132180),(428,136901614182452),(429,4612122915423555657753),(431,1866130252360779871084523250941964),(432,1072088114281993257530836820006),(437,103915862663220),(438,103916265316404),(439,103916265185332),(440,101715899752500),(441,702645111263600673),(442,846777896962129972),(443,846777896961998900),(444,828760198978109492),(445,846774597487591476),(446,846777896022474804),(447,68916594074382001775902852),(453,106115288604724),(454,106115288473652),(455,136902151184436),(456,4686022481711024578585),(457,123708816728209),(458,136901614051380),(463,864792844556238901),(464,1116998273120665653),(465,4685909891719199367190),(466,1116994422614433833),(468,71947041444919404058340413643203772438),(469,14362550358),(470,4685896368825353682976),(471,11400551763843016368132),(472,1148554258851471495),(473,7895909108658213396501),(475,76776087812551869449257115),(476,76473782525626025237815458),(483,1711436584052023325),(494,38387305766268417840873500),(495,77076142272404161106780313),(496,307041168527758110209454997532),(497,106115557187636),(498,136903559790678),(499,1387155418501259293),(500,103916399468596),(501,139100906020916),(503,106115557072948),(504,106115556941876),(505,9334921797191058325556),(506,1000352270494106844472881258528),(509,851275997957562420),(510,1139528367697362984),(511,139100905775156),(512,1139540462795194525),(513,122060086247464),(514,828755250907390100),(515,136354073198788),(516,1135011021691519029),(520,1031444175261311109),(524,37782658519626953905217568),(525,11806488200064071442464),(536,15089914069593136472110),(537,8486466161333767291013),(538,1035950524204638342),(541,38388006895679902000398401),(544,4686035991409254072349),(546,11363433067675876794373),(548,1040449725718012039),(550,490947339595644932),(553,4685864840878713151508),(556,140202431144086),(558,9334921800491069620384),(560,968387732492722311),(562,67),(563,3689659573012676001796),(564,139103456428220),(565,462804790350093481308189430282135533568004),(566,8264843959344669401113),(567,887298196832829572),(568,896305396087570564),(569,950348591616016516),(570,124804368744580),(574,1459212463857246217),(575,1540300897656692758),(579,846835615589746799793427546137),(582,1031444175731146949),(583,138555176222816),(584,115465033918153988346748953),(585,1026937276964839556),(588,69824827531302),(590,1117010919047626854),(591,56826647007790112698964401252586405894),(599,999917328669024391),(600,1040449725516660871),(601,15237582622516415488022),(602,8781713155606768705588),(603,609137834401373061459521863817),(604,138553498861608),(611,3837386685926659661849),(612,38387896201692564689485856),(613,507587455961990950708201242668),(614,15053020595190753755202),(616,923326993851793540),(618,68725181423645),(619,932334193106534532),(621,123709823656081),(622,986377388634980484),(623,1148555359906750654),(624,119860593524899),(627,2515281262251981731508037960089628),(629,2398355975300804952081),(630,123709353992340),(631,631417430341104499945693487144),(632,9335174014715123007645),(633,64987621964039613358063668),(637,15369674905),(638,9408708761391134351412),(644,138554371768461),(651,1445724206037172275),(652,47522051017484428944849675546773340177),(653,309517049491786097645614063637),(657,1139536612759576738),(658,210015244525627),(659,139102516387973),(663,16040190086),(664,4612077878327770497053),(668,1261055728781828116),(672,210562315698229),(674,1013428127551463569),(676,8302016733900568805522),(679,1022632168038130917407990292518),(685,1139548158973935773),(687,886472673890805450350734516265),(689,1396185707030372393),(690,1540282755445891091),(691,11363649242107861958661),(692,14757800630218742456338),(698,139104865665236),(700,31435871794169838479777833),(703,74960189938588396257722502),(710,626466879183592091619087810613),(713,626473225601125891704227274776),(715,93394131737687874263891990),(716,29319919527919614054105110),(717,123708414099592),(719,14429782056),(721,8412683688088800649348),(723,122060220711062),(726,123709488226454),(727,1148538315932745878),(729,572024229395660829),(731,9408839394919600980130),(732,14093884496543492988990),(733,15827729787694776238094),(734,58492928527080002236423593118786592788),(736,1013431976714281105),(737,391848905266167837),(739,76775866352537745550262422),(741,15369609392),(745,4612100396326712680468),(746,2398355975300804935697),(755,9335178518313542369437),(758,119688268305299409180672066),(759,572010483352567861),(776,572010483352510493),(782,17114595424),(787,7748194943147648823083879971110956),(789,14227914836),(791,9408708761390664523828),(792,76473781926588441193521193),(803,139103322153120),(807,38388006922706995980443689),(808,16980418723),(823,38387195184885366476054557),(827,15436906723),(829,120410818715796),(830,4612068869480053645341),(831,38386863053417298377515028),(835,13134550211474074664996),(837,123709353599109),(838,238048428597286),(842,250079908047615781915729231880),(846,16711360564),(847,846789374361613980964590247961),(848,13208364209916567396422),(849,130855843930257),(851,13208364209916567142441),(854,77078282337941328869294242),(855,130857387475110),(856,15503482966),(857,995412629462950021),(860,10957937993567776972841),(863,37780887443026550422970388),(865,38387195256953955630260244),(866,572025878662881333),(867,1860038328989302809),(868,9187325323304106098740),(874,108202661339683947062591529),(880,13758898349),(881,3800484176834949619741),(882,28412966809682178847457300),(883,1135037413527748780),(888,423386198090915860),(889,1648386740299874350),(898,1148541613930717359),(899,1144045712428351662),(901,7932928706945544773684),(902,1040455773166641329),(915,16644784337),(928,1135037413527888044),(934,9335047913926496157736),(944,15717068780757343856017412),(949,77078282130749906077515828),(950,37782068079683264107937804),(951,7748474768760792842387),(954,66801047699485813583093813),(958,572013783364026409),(967,10330568516987066195975),(968,1540282755446259737),(972,572017632325673008),(980,140203706269886),(981,963868736682508340),(982,38387453493361539474243616),(984,170432825442329),(985,1769950938648330244),(986,19647332235236435579551764),(987,139102516387987),(988,15237379929192538488851),(989,1823994134176776196),(990,1842008532686258180),(991,7748326147773932134452),(992,15385147560757058314260),(993,38387453479834795660148768),(994,32038674262801896899411984),(995,11806479192864413949969),(996,3547445),(997,9076816018191838306482),(998,1769972931565568044),(999,29319845686869884097708052),(1001,563003285574426649),(1002,37782068178760806374227988),(1003,1148557009844699232),(1004,3318029),(1005,2988723844902211919876),(1006,38388006895683750760792096),(1007,9408979015305954599074),(1008,15839371440),(1009,14499618272979467206722),(1010,1387164214594281513),(1011,1585336894333091865),(1014,3449113),(1016,3514649),(1017,3547417),(1019,262463237744553761983627837444),(1020,3416349),(1022,3514653),(1023,6936804526965497307188),(1024,3383583),(1025,4683326650489069047411050351887271777408286737),(1026,3514655),(1027,3547423),(1028,130857387548838),(1032,3449129),(1033,3481897),(1034,3547433),(1035,1927609368179474524),(1036,14942340130748496445506),(1037,1783483730447679532),(1038,140203706245335),(1039,1819512527466643500),(1040,1842030525603495980),(1041,125359158239381),(1042,1144006668691431464),(1044,1176501089039917271056484411686916),(1046,382841706011475997),(1047,1787965337157812228),(1048,123709420675158),(1050,139102180974737),(1051,4612100396326712680473),(1053,3137847),(1056,3547447),(1057,1878068121400131634),(1058,208915598762076),(1059,117111746961561),(1060,13023815693936053395461),(1064,436896997979660308),(1066,3547457),(1067,15975497418159247663142),(1068,127008023117957),(1069,990909028358987828),(1070,139103590449316),(1071,1387155418836803613),(1073,123709756670112),(1074,138003004563508),(1076,3726634151795065528361),(1077,1026900988382969956),(1078,14610298737421724516418),(1079,954843394345042004),(1080,864771401797632064),(1081,1134987379439861884),(1082,8301755456944138100789),(1083,1139547059999326365),(1086,1143994578694602878),(1088,136902083592256),(1089,119996218156275477900427289),(1091,227053312294950),(1092,990909030103982132),(1093,1396185707835727910),(1094,1544803399852851260),(1095,136354543050768),(1097,9335169511109052080153),(1099,963850593599782998),(1100,1035908187637710950),(1101,846777896961876020),(1102,10330613552982870114321),(1103,684627416702812184),(1106,71939609054679744297246728),(1107,3514721),(1108,1008886589873487968),(1110,1531274456545263635),(1113,15201058422391413899296),(1114,1860056471401144342),(1115,3481957),(1117,3383655),(1119,1139534415078768788),(1120,114362497409033),(1125,32947139744644019507281964),(1126,1130473331968671809),(1129,4422080338314117699579800034803847),(1131,4095636594410358423596),(1132,9408979012006949699732),(1133,169878909001753),(1134,127008693756039),(1135,391848905266298909),(1136,126034354072493372836585513),(1137,9335065928322052685958),(1138,139103322226893),(1142,2150190459327278751536607739977749),(1143,1860038328989302806),(1145,9408947485158948569250),(1146,12987210473002788159575),(1148,572025878663102524),(1149,1139534415615606868),(1151,38387896273771601955659817),(1155,85771571437601),(1156,1531277205459083284),(1157,136354073264332),(1159,9187235237565850615848),(1160,11363757328498919055401),(1161,125909182128261),(1165,76171108312835801694470319),(1166,3800484176834949619737),(1167,562997786539630624),(1169,729663413110751364),(1172,123709823770784),(1173,1139533865390080096),(1175,76472675527315822027751584),(1177,71637267356223489959051317),(1178,9408965512754483560623),(1185,4685936921012739637289),(1187,4686035992508765741081),(1189,69825498578969),(1190,8117414155484079988869),(1192,9334921797191997907104),(1194,127008022667411),(1195,1040471),(1201,1139547059999383758),(1203,517282369375194297971451155817807286337568),(1205,37782141979249549630447638),(1207,10367642179909597126688),(1208,1139516819536814132),(1209,63171059984759941666963478),(1211,2576128492272046993798199070875652),(1212,869281050014056500),(1213,563003285574426689),(1214,69824827531317),(1216,9408974511706863960236),(1218,1139548711078764750),(1219,170428664815641),(1220,17114456240),(1221,106113812078632),(1222,123709353894045),(1223,123709353992352),(1224,130857253478605),(1225,1148541615004549255),(1226,123709957546129),(1228,11401101217296038764597),(1230,1945624866401779772),(1232,38386863053417298377703444),(1235,38387453493361538668937248),(1242,130857387729111),(1247,391848905736101913),(1248,869295894763405364),(1249,846777894210412596),(1250,136905708019764),(1252,13134545706772720951337),(1253,188022595969049),(1254,8449478073406662443060),(1255,314474552710761668426827472944),(1256,139654621478997),(1257,557140121105158535093331165341),(1258,702645114753835061),(1260,1139532216055480348),(1267,126034501659974902866935813),(1271,170434436251698),(1272,117112081784853),(1274,1585388571379556377),(1275,140204712960188),(1276,9408979023552426016954),(1277,4686036002954126204957),(1278,990910129816969369),(1279,7859141735599582519348),(1280,9187509990675540770868),(1281,959382182505422900),(1282,11275321384),(1284,136349240836228),(1285,125909182669013),(1286,123709958095055),(1291,1139536612759453748),(1294,1139528367697264668),(1302,14905446628856040898589),(1309,1139532216055480416),(1313,38387121253785636419346452),(1314,8302003219251382648884),(1316,15975173135897138208809),(1318,4612068857384486019092),(1319,968391031027605556),(1324,1040449725382467729),(1326,139103322153165),(1328,4612122914324849532953),(1332,175926223011869),(1333,1139511872674177076),(1336,828760199582089268),(1337,1720444885033271358),(1338,227057674985566),(1339,1540282755446382614),(1340,114860497212369227316109380),(1341,623979815286658157105034461236),(1342,1720444882952806462),(1343,3416421),(1344,123708212650120),(1345,28412966809682178847457288),(1346,1540284404713701401),(1347,1387155418501259289),(1348,869292595154722868),(1349,1148548761293283526),(1350,3383639),(1351,3383607),(1352,1139514621251829812),(1353,2287634973514098982932),(1354,262474421489161483201370275844),(1355,210015244755041),(1356,3416445),(1358,8322211925),(1359,58337681387905269925814324),(1360,1139511871331786804),(1361,1022420481855488052),(1362,4612077878328374501405),(1363,140203706269907),(1364,130857387704535),(1365,1265563178176782358),(1366,1589840493758890006),(1367,53332488675393),(1368,232759023736076107084845989908),(1369,138003474981012),(1370,391848905736101908),(1371,170430141284405),(1372,140204712829133),(1373,9150575969586484781190),(1375,3383679),(1376,3137917),(1377,7563957791726800871560),(1378,1117016417478754461),(1379,614087176374703329742453899292),(1380,117112082309172),(1381,1022418281489924148),(1382,1585336894333091869),(1383,126456656355462),(1384,101715093749800),(1385,46733606690841),(1386,1067469668241670228),(1387,136905707823156),(1388,139104798736604),(1389,140204712886460),(1390,1148557007965921332),(1391,841883854657747412419073966085),(1392,3210116313280856506393),(1393,15101313244),(1394,1013428127953821748),(1395,123709689479301),(1396,64382089098034530724585524),(1397,11274813480),(1398,127008023109798),(1399,9335092916379678318617),(1400,96725429056282854917668884),(1401,2040039),(1403,77078356160925530475216948),(1404,1148544911525945506),(1405,1076474122878681250),(1406,2548021),(1407,3416405),(1408,136899399237656),(1409,9408708773485896532020),(1410,107599010100150317097787460),(1411,15973843089),(1412,990910129816969268),(1413,15348127970173423058976),(1414,15503720512),(1415,101709120864280),(1416,3449173),(1418,1927609368179343420),(1419,123709354033357),(1420,101715093651496),(1421,140204713017532),(1422,122060220342407),(1423,1720444884831944769),(1424,4686035992508765798425),(1425,15101116552),(1426,2629943),(1427,1139534415011561648),(1428,123160269340877),(1429,1112492474402766900),(1430,55617007907890002828402740),(1431,9371513496329654018113),(1432,6308091860250353609142682482032660),(1433,7268863942936511954996),(1434,15101296800),(1435,959370085729984564),(1436,136905774579798),(1437,1139548159443738676),(1438,1116976830227316788),(1439,139103590645948),(1440,968358592548855860),(1441,262470492037476332793191841836),(1442,8302030216658414452820),(1443,16711868600),(1444,846777895552704564),(1445,959370087072161844),(1446,11363649242107862032389),(1447,968383332164452484),(1448,1139527816062410804),(1449,136903627317300),(1450,7748722306208515335563014614532116),(1451,120960709206164),(1452,4612122914324513988633),(1453,720662262310944901),(1454,8458022326779394266463513256206342),(1455,1139536612759666850),(1456,1441256895997812768),(1457,4686035998008136040480),(1458,1139527817807241364),(1459,13758939272),(1460,58337607600938321272111156),(1461,3416373),(1462,139102986543292),(1463,139101979771037),(1465,2793781),(1466,11474338740140002156585),(1467,25692699239112873404039188),(1469,15369609380),(1470,117111746961555),(1471,2398355981898344538134),(1472,15384998935372755279892),(1473,3514709),(1474,17114800312),(1475,869295894495002760),(1476,1860043277261791273),(1477,106114214813849),(1478,139102985756733),(1479,1031448024155627655),(1480,1720444883154198590),(1481,139104194699472),(1482,1139534415682732237),(1483,77077433585028865186873501),(1484,1148557008301629628),(1485,11474338740137854574621),(1487,1135037963283595461),(1488,1135037963283333292),(1489,1062963875161702575),(1490,139104798605500),(1491,779210707002597512),(1492,1116978476005171285),(1493,102266460979345),(1494,118211795263540),(1495,990910129816936500),(1496,869295894495019144),(1497,9334921797191997825177),(1498,26296534932603932594405401),(1499,2213847997219260776468),(1500,31435797993673398306545684),(1501,1013416029299187764),(1502,1391681012522254396),(1503,14020097521897922011165),(1504,32945590051500394952376348),(1505,117111746961556),(1506,1387177409069359124),(1507,720660063086346385),(1508,136900472651816),(1509,38388006873149807557754918),(1510,1396185707835703334),(1511,1855518784765788192),(1512,4685765761686709780512),(1513,4686035998005988163613),(1514,828754151395762311),(1515,6789122481387425824901),(1516,2629929),(1519,139652204519508),(1520,13758922888),(1521,14295867528),(1522,13023838211936069525533),(1523,1585320401323089985),(1524,1031444175261311141),(1525,140204712976577),(1526,1441221704109391904),(1527,1441221706257014832),(1528,140204712845519),(1529,4686022485557972975654),(1530,123709822853153),(1531,1711498158918287452),(1532,139102986281012),(1533,1720444885033271361),(1534,562985691508899862),(1535,292766964483620886),(1536,169328817643556),(1537,1878069772278399036),(1538,27808503967456346931142676),(1539,1139531664957227170),(1540,37782732347135646396489769),(1541,1139514621251829917),(1542,1139531663682060445),(1543,4685909894469454929945),(1544,95668787273862),(1545,391848905736077344),(1546,314474552489432276285918773270),(1547,3514711),(1548,2810167),(1549,1950111969327956028),(1550,13892976815),(1551,8052809885368284702762095335383058),(1552,4219246330294658315468693994274948),(1553,1148544913740849359),(1554,1711437685778513980),(1555,93695662009124756369096708),(1556,572025878662758438),(1557,37782916796576829731733536),(1558,15839387824),(1559,29319919527907518889558048),(1560,423386198426787893),(1561,15385147574503101579341),(1562,9297915703653281800232),(1563,4612235510912603635741),(1564,37781330218939061262123040),(1565,19647332235247982129446932),(1566,15973613741),(1568,10330613578272711319569),(1569,1135037963283595468),(1570,101716705206406),(1571,170427859386395),(1572,37783433354935644885319712),(1573,66498779337645338905329716),(1574,3468379744108309430294),(1575,8117414155484147056661),(1576,7896071240446439505981),(1577,227055661408321),(1578,1139540463332327612),(1579,136349642924065),(1580,1139536614906896436),(1581,1531291499445788692),(1582,139102919041076),(1583,1531274456545517588),(1584,869298643609600052),(1585,9298172439627897766044),(1586,1148554259522642124),(1588,1531305793096949828),(1589,1148557009710989502),(1590,4686035996358532907030),(1591,38388006841633956014825492),(1592,114362498097287),(1593,153935990169608),(1594,2941239),(1595,1139516821281816738),(1596,1711436584052219964),(1597,15385147558010427047996),(1598,139103590695076),(1599,1013427027905290292),(1600,122408425186410819356295234),(1601,1121513416210718772),(1602,1261025489527685125),(1603,71947041447395284874866505534908137497),(1604,6530440170156371214358),(1605,119688342092277903713206338),(1606,572010484694687769),(1607,139654620438613),(1608,17047216301),(1610,1396172513494769689),(1612,572025878662881309),(1613,529902414568618331010683641881),(1614,1720444882952634419),(1615,2287567419519688425480),(1616,11363757328497979400217),(1617,7932928701997742448692),(1618,257511174986999934456344789009),(1619,3210116313278843133972),(1620,15200572009439448866836),(1621,139102516387892),(1622,1139534415078629529),(1623,1139548709803647145),(1624,3394583751267159580692),(1625,4685855836428237512726),(1626,27808430166941764950343700),(1627,9335169517714109235360),(1628,93096623288784281955377193),(1629,1261030437799796743),(1630,38386973864499874327928857),(1631,170428664692761),(1632,136903559659584),(1633,17614360279953616567925542525811761172),(1634,10921215611965601529864),(1636,1139548158973976733),(1637,1396172512890789910),(1638,15369781453),(1639,117112081981461),(1640,3578961113414436593686),(1641,1860034479557951510),(1642,4686035995257544867872),(1643,10330415394599735599109),(1644,4611978786491584528416),(1645,436884901539848217),(1646,15790975927630359339028),(1648,8523538517),(1649,16711491737),(1650,292766964684996637),(1651,572025878662783005),(1652,140204444229684),(1653,11806353092076122742801),(1654,1139531666299584700),(1655,140204712927451),(1656,869282699281473588),(1657,1112492474402897972),(1658,806214160677085222),(1659,631417429234187241342173872180),(1660,3210012724991264759828),(1661,2398355979149968146454),(1662,968361891083747463),(1663,139103322087600),(1664,9371959420870940672028),(1665,11806353092076257116189),(1666,210564999979033),(1667,118211795779732),(1668,11806479192864883712025),(1669,1720444884831887425),(1670,1013427027301343385),(1671,1062972121566273712),(1672,15973589168),(1673,292754868647698440),(1674,5497701744448798662678),(1675,7822122132367738052740),(1676,9408979010356273111092),(1677,140204444033076),(1678,228702579736598),(1679,75263527914370661031051317),(1680,125909249073204),(1682,127008694296791),(1683,9335165016312028405812),(1684,1139503625396551732),(1685,2213847995569993334804),(1686,3468402264857574031380),(1687,15975024496765919461384),(1689,68009198625294443101831325),(1690,314470321470415540720478142508),(1691,1396172514904227881),(1692,15101100168),(1693,7933059319581075726472),(1694,69827377684565),(1695,139103322087584),(1696,154489906962457),(1697,3481959),(1698,140203236532443),(1699,123709488226464),(1700,1013430327111319709),(1701,828750302903738501),(1702,170428463464473),(1703,47522051017481406482645613344060481540),(1704,1855533629716447300),(1705,1026942225304125638),(1706,139102986395700),(1707,8449626707038175264821),(1708,139101979811997),(1709,15238127624039675797529),(1711,139105000005820),(1712,609136323133138821465012076679),(1713,7121289979352054923316),(1714,7859159753297231028276),(1715,1873567272162672702),(1716,120960574447668),(1717,140204511650014),(1718,1013430326977044532),(1719,76775276079250882472124469),(1720,9408965512751396298927),(1721,15973753008),(1722,130302598029444),(1723,127008962699430),(1724,3210003713942310035476),(1726,136903559987286),(1727,138548733771828),(1728,1148541614467260563),(1729,14362534021),(1730,1130504672546816052),(1731,8301827554674377588872),(1733,127008962355252),(1734,990909030104014900),(1735,127008962281605),(1736,1108012517295775942),(1738,1720444885033402430),(1739,127008693616775),(1740,1720444885033214017),(1741,9408947485158747242658),(1742,2040023),(1743,170430141308966),(1744,1139537163924963430),(1745,103674170474820404517765152),(1746,11400231966485950660616),(1747,7047444454062500708488),(1748,14362878038),(1749,842263300809064500),(1750,28412966764657727915630612),(1751,1117016415599337500),(1752,1139547610292125864),(1753,27808430103891370167140360),(1754,121508518396059),(1755,552147553871704218008820039700),(1756,16711139414),(1757,1787965337627713540),(1758,138003139313814),(1759,114859759342613973703311405),(1760,1612349146651205673),(1761,1585320401255964704),(1762,10330613578271906013204),(1763,13208337187768711561257),(1764,1013406683718885509),(1765,13135149190224514719780),(1766,1117016417075724445),(1767,8449491592452016078900),(1768,1261054627055607827),(1769,15532775520806256164884),(1770,12987070831177568526368),(1771,4685909893919564873760),(1772,8701468188776658409987367395074069),(1773,170430141284371),(1774,170428463259667),(1775,1148557008100319422),(1776,314466089898014508338383159316),(1777,1148554259388358860),(1778,9408979024651467980990),(1779,936857587298803857),(1780,3394583749617892139028),(1781,734167012603887640),(1782,11806208965891655467037),(1783,12987070831176427241489),(1784,140202162692303),(1785,106115355779234),(1786,117111948386437),(1787,140202162667727),(1788,9408979024651333779644),(1789,869299194036617249),(1790,11474428817081627369510),(1791,64685353340895792359718977),(1792,1720545490481061935),(1793,1720444884026638383),(1794,25388807397082652290990086),(1795,7674638256169058181253),(1796,1787976885251268612),(1797,210015244501051),(1798,1878069770868924493),(1799,14130629332913497522198),(1800,12987070831176964505632),(1801,14362001472),(1802,1711436584052072507),(1803,9408965508355497582782),(1804,981897982156013608),(1805,1720444884831576111),(1806,1108007568822427798),(1807,628943061604271189872566714500),(1808,28412966877236173258014740),(1809,4686036011752367030332),(1810,32039854998555396720312336),(1811,1819512527936544812),(1812,127008492937426),(1813,3099395315889445421062),(1814,113812608196743),(1815,846777894948724788),(1816,114859759342597481028755488),(1817,3467936037169352932579636176921313463501062169),(1818,6789122481387425824820),(1820,6896281739058667973788143892611076),(1821,1459212464192790532),(1822,1639378441399312433),(1823,170437120507942),(1824,140203236393136),(1825,15089733919008555704326),(1828,66801047699544089108652085),(1830,959356339216719933),(1831,15237483539476121313302),(1832,47525620721578902731620967879788380178),(1834,140203236540631),(1835,108864805675144),(1836,115465402853049207104331808),(1839,869298094524833937),(1840,108312969494662),(1841,37782510824074424638218265),(1842,1288081174836748302),(1844,1148555359436914878),(1845,981902929958592674),(1846,1396172513696170031),(1847,11437553330685716373529),(1848,175926222913568),(1849,13960249479),(1850,1441187619047645213),(1852,421967749342211455522532582618571519180804),(1855,170427658059801),(1856,76170591758968490734878868),(1857,1148557009711014095),(1858,140204712624301),(1861,37783433323410446352719904),(1862,14021056788617746849869),(1863,269902968788186869195566759980),(1864,391859901187923993),(1865,118211459817607),(1867,1026937276561686660),(1868,14905446628855839596585),(1869,981902380337037398),(1870,45641635600347819841929248),(1871,981893583572369541),(1872,13288743047),(1873,13960265861),(1874,4686036001307006148633),(1875,1026937277233332422),(1877,31132238211055851418157078),(1879,12618036868861837647879),(1882,1148541614467260561),(1883,15384998935374231478297),(1884,292760366608547862),(1885,139104999022653),(1886,421967749342159459622477478531062644752388),(1887,8523395679379461947524),(1888,14093884498192760496175),(1890,1148556458747240655),(1891,1148555360443285679),(1893,2089209),(1894,29318849481636657039179805),(1895,11806208974138261053457),(1896,140202431144134),(1897,1148553160413692102),(1898,12544240884268098854917),(1900,106389051217826614702506001),(1904,17047683159),(1905,1148536116506837125),(1906,139105000005852),(1907,1026929028479910053),(1908,125907840303268),(1909,125908041703600),(1910,1108007568553976006),(1913,38388006895683748747452445),(1914,139102986444973),(1916,3579082729299630096406),(1917,1335320),(1918,828750302635262087),(1919,309514329740872988338164072470),(1921,16912449632),(1923,10330613577174004998166),(1924,28413151353713248545513494),(1926,129757876101284),(1927,129757876101316),(1928,1108003720128938134),(1929,1148557007496118429),(1930,1148557007496159389),(1931,20771337599837721755763337266649415684),(1932,1148557009912316094),(1933,869299194305118383),(1934,125908847075538),(1936,15839535280),(1937,139654889177175),(1938,1540353673946374166),(1939,4612122917624860639254),(1940,15101313184),(1941,126035128835760413234176053),(1944,169328817643540),(1945,18135842874288826065534996),(1946,120960574963845),(1947,463918595878305799),(1948,12987070831176628543513),(1950,170430141308981),(1951,37783433354946639397535773),(1952,10330613566177009647636),(1953,12544222866020157857817),(1956,139103322226907),(1957,140202632265903),(1958,589385676195812714953657517110199597547526),(1959,436899747228958749),(1960,120960574529669),(1961,8228238765904430227589),(1962,123709958095008),(1963,1108009217821393103),(1964,140203236540623),(1965,123709823836367),(1966,140202833731774),(1968,1071986468787331217),(1971,1139540462862344349),(1972,1062963875161890992),(1974,1261030437330010129),(1975,4685909891720541642777),(1976,127008694263941),(1977,127008962781399),(1978,9335034403677772824780),(1979,1108010317802823878),(1980,4612122915425703575617),(1982,1013430876196315289),(1983,139103322202327),(1984,16711688345),(1985,1108003719927685270),(1987,4685909895569302102041),(1989,1139534415212847257),(1991,123709353599121),(1992,980563363679048018061489979436),(1993,1139534415078768836),(1995,123709957873817),(1996,139653010940109),(1997,11843246591219194896409),(1998,117112082899092),(1999,13154451537),(2000,140202632405182),(2001,2398355985747843219478),(2002,1441187619047546897),(2003,562985691106295840),(2004,136893492953112),(2006,4686035995257544638493),(2007,1026937276561793160),(2008,170432825565209),(2010,11806479192865823432736),(2012,8302034753246813757597),(2017,968375085693083783),(2018,175928370536496),(2019,14905469169393964777511),(2020,140203236565127),(2021,122060220711091),(2022,572010484829167681),(2023,12544348973408069525572),(2025,74357129229031411410845828),(2027,175932665503792),(2028,123709823778911),(2029,1013430327111753888),(2030,38387195238940657773453353),(2031,1139527817807241369),(2032,1139528917520195737),(2033,1387177410411536413),(2035,720660063086346375),(2036,139102986592444),(2037,3468267136524231065622),(2038,833213764114645015),(2039,140202833797280),(2040,1441221704109490201),(2041,4611978786491584479254),(2042,125908847075476),(2044,120960574529683),(2045,127008023158934),(2046,1013428127551135879),(2047,14942245541958624911366),(2048,123709823361177),(2049,1067478470241157318),(2051,139102516814029),(2052,130857387614374),(2053,1013427028241186973),(2054,15384967400829514850329),(2055,421967749342159461738097653846165642330116),(2057,1040449725516685447),(2058,1076486769141743812),(2061,136348636086288),(2062,140203236311206),(2063,1261061224729354257),(2064,117112082473093),(2066,127008694264004),(2067,1008928926910300366),(2068,15385147560759206117436),(2070,1117016417478811854),(2071,1860038328989499417),(2072,7859141725703172726920),(2073,1261037034668236822),(2074,1013431426018943123),(2076,1468229559052197894),(2079,119859921879173),(2080,126455716831366),(2082,628937923005189289626902700085),(2083,127008962699471),(2085,1116972981131706408),(2086,140203236565207),(2088,140204712763580),(2090,423386199433420853),(2094,38388006936200201871032349),(2095,1108003719121936531),(2097,1135030266232430748),(2098,572025877991792678),(2099,140202833838295),(2101,572024229797994543),(2102,567044848352715553701045698645),(2103,1135044003617046552),(2104,1040453574143418566),(2105,170430141087763),(2106,139103590383780),(2108,136902083264576),(2110,1013428127551398041),(2111,4686035991409253941277),(2112,139652338819167),(2113,1116978477884252253),(2114,122060220211335),(2116,123709823328401),(2117,2040019),(2119,139103322226901),(2120,1585320401457225760),(2121,1116979029519540358),(2122,210469454010749894714980565017),(2123,8276094660117651752209828521984032),(2124,15504023757),(2126,314466089898014505589604089878),(2128,7859182271293958594710),(2129,19948751844240868136501252),(2130,136905774579814),(2132,4686035998007800348697),(2133,38386973855493776128262164),(2134,58337681351883070110957725),(2136,7121127828872801714200),(2137,869299194304897169),(2138,124833028351989302738337814),(2139,123709756547225),(2140,1139536613699035293),(2141,11363649242107862130708),(2142,1387164214124421140),(2146,8191336271656999207062),(2147,2535563671855448907461402672087084),(2148,954848886466486293),(2149,8523364126693675565190),(2150,8744747577974843482260),(2152,11806488217657465446417),(2153,119687567288493311217205314),(2154,170978420686877),(2155,292766964483596310),(2156,3468379745757778149401),(2157,120960574496901),(2159,1396163717401845785),(2160,1540300897388216345),(2161,462816753787436183301046310123763551748100),(2162,1148544913673560226),(2163,828750302635253896),(2165,13134550210374361653293),(2166,1396172513494868009),(2167,1950115267661439017),(2171,187473242808405),(2172,4686035996358532931609),(2173,1139536064413335652),(2175,38387896273750158592942105),(2177,170428463538214),(2178,2150098845719447346883892655210500),(2179,107598235323386772274356229),(2180,2398355985748044546068),(2184,14905541226988472623148),(2186,1396185710385864745),(2188,19647332149671341664157713),(2191,74356870952109576151064726),(2193,3800484180133484503060),(2194,7859141721854412128389),(2195,435579043897361968613270922097335309008913),(2196,11806353092076256960529),(2197,106390084249001693230407705),(2198,436896998315434009),(2199,115465033918169381509677135),(2200,4686035998007800373273),(2201,11806488217657465602077),(2202,12544240884268099321933),(2205,1720444884832075841),(2206,9298185948227756982471),(2207,93091014645392451370721300),(2209,38388006841624610166013981),(2212,572025878663102529),(2213,46525129998359798723265975957856714777),(2216,906280312266797303404293373993),(2217,1711436585126035507),(2220,1139536614571647133),(2222,11363433064927097757716),(2223,140204511649982),(2226,140203236565158),(2231,1035947774888738918),(2232,25692072022792769380810781),(2233,9335065932723589333078),(2234,139101174472756),(2235,138552828133500),(2236,12544348973407935283220),(2244,14020088505352482988085),(2246,14905446628856040955950),(2248,314470018906806646047871598609),(2252,1139547060267884750),(2256,102266461036706),(2266,76473265886177124265771165),(2267,11363649248705133297709),(2270,55617081744409742328144007),(2271,15089819494548301324294),(2273,1116978479696093205),(2275,136354475008087),(2278,1013422629388877957),(2279,436899747228983361),(2281,1108012517094187174),(2283,9408956494008477286557),(2288,9408956494009484419229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bcc4d880e90339 0x26ac4db809d1346 0xdbc45f440f8b3e 0xe7c394872d0f0e) (w 0x1d4c2ff874b0cc3 0x26dc04e840f135a 0x14ac387440f925a 0x1b5c6d8874d0a42)) (q (w 0x206a339c9b70806 0x91455f8e091c16 0x2dfc61d884b004a 0xf2c1028d031d9a) (w 0x60445f469b8696 0xba434d89ad0c8e 0x103c4a7869d0696 0x1cb44dd882509e2))) (q (q (w 0x26bc3a58ecb0ea6 0x268c4d289b30ce6 0x26c42cf89ab013a 0x100c30b89b715e6) (w 0x20942a08a72881f 0x185c2cf89ab1376 0x26dc04e89a30806 0x1a74765840f1372)) (q (w 0x43e44dd44f1936e 0x100c30b809d1346 0x24b42cf89ab136e 0x13c620789b909e2) (w 0x100c278864109dd 0x103c07789ad1372 0x376c7a64403936e 0x2fcc481826f1082)))) (q (q (q (w 0x20941e6834b17f6 0x36743a989ab072a 0x26946d889b90eae 0x24b44db878d0cf2) (w 0x367487c89aa881f 0x103c4db8db11372 0x26da207ca0515d6 0x103e20789b115e6)) (q (w 0x185c3148ae31359 0xcda207ca05081e 0x3e6c89944ef8796 0x100c6ce83fc89e3) (w 0x259a077c9b701de 0xdea339c511079a 0x9bc7a6469b98d2 0x3cc45e588f701fe))) (q (q (w 0xf341a58999184a 0x2c641c8892c8d53 0x1d5c3a988250d52 0x26c44d18ecb033a) (w 0x15744db8af3013a 0x100c4d489a5153a 0x26b420785cf0cf2 0x167c4d540ef81de)) (q (w 0x24d460540ef81de 0x6762a586dd16de 0xe4673586fb1515 0x702207c3ff0f15) (w 0x152e70c8af31d8a 0x17d40e0863b0cc5 0x152a269c55309a6 0x192a2a5c0ef0806))))) (q (q (q (q (w 0x133c30286631d96 0x3bc2a984d30a96 0x100c4db8af307fa 0x167c1fe84b90b3e) (w 0x7f460240ef8806 0x2a742f4855d020a 0x1354637890e87fb 0x44db8c350aba)) (q (w 0x253c20189a9153a 0x26a41fe892d01de 0x12e6077894f0806 0x24b425c81110d39) (w 0x100c4d489b707fa 0x2f2457580ef129e 0x180c5b640ef936e 0x12e66ce8a648807))) (q (q (w 0x1384008800b1fa5 0x18fc5f88b95002a 0x3dfc2a984b90e8e 0x134e04e8a648973) (w 0x1cb42b782d908e5 0x401c2768b1713aa 0x31dc67787051216 0x2e6478a8add0fbe)) (q (w 0x1d8c2ba89970bfe 0x12e42698167013a 0x12e6765894485b3 0x87c3eb839b1709) (w 0x288a1cdc64d0972 0x87c51980010c8e 0xb641cd89491f16 0xe6e000883085b3)))) (q (q (q (w 0xe6c656815f0c55 0xe6c04e89448737 0x58e0b186a08737 0x1ca4399865d0b49) (w 0x2512270c7850f16 0xe6c7c5854b9b3a 0x4f67bf813c8737 0x4f429e84a12005)) (q (w 0x35040b5459f8072 0x349c86484c300ce 0x1a8404984c28d43 0x167c00685731eae) (w 0x79410c8007002e 0x16b46a385450282 0x1b7409e84a10a7a 0xe6c0b382d90f1a))) (q (q (w 0x2bf46a645458072 0xd2c50f8a870852 0x1dfc00983b88b3f 0x3d6c00384e1002e) (w 0x128429e85ad1a8e 0xe6c0b382d90f1a 0x1d3c2cf40078a8a 0x2b641de917508aa)) (q (w 0x4f43018d3f0f16 0x1e3401c8545000e 0x15d2003c39b05b2 0x34ba00bc007013a) (w 0x1e5c490890300e6 0x24a431a84290442 0x28bc4858893029e 0x1c1cd82d90c9a)))))) (q (q (q (q (q (w 0x33b424087650eaa 0x3cc39489c522ea 0x17fc59d87330b12 0x4209ec0ef002e) (w 0x11bc5718d730a56 0x120409e8d290682 0x2cec676876510ca 0x17fc21c91751ad2)) (q (w 0xd046b9413d802e 0x17fc506852b09c3 0x282c2c6453d802e 0x31dc18789328a8b) (w 0x4ec3c3801308aa 0x3ac6fa87650b12 0xc041a084e10c96 0x154c4c68b3514ba))) (q (q (w 0x1e3429e854515c6 0x1c1cd816705b2 0xb6609e80170bfe 0x291c180c2ff14a1) (w 0x2746d4814715de 0x4f4003839b02ce 0x4ea003c2d901de 0x15245068cc91ea6)) (q (w 0x3fd42a287330ade 0x1c11b8f1d1416 0x59c00b85ff027a 0x3b8451740078736) (w 0x4f61cb80ee802f 0x8de4858af322dd 0x26fa16cc6391215 0x2b4c509439b877a)))) (q (q (q (w 0x13860f585c288ab 0x2a4a29ec41f156d 0x15160f981470852 0xfd666b87bb07e9) (w 0x1dda2a4c5211a1d 0xe5c5c3458d999e 0x288c0008a32872f 0x80e1018c2a8b3f)) (q (w 0x170e57f8a9914f1 0x104600584111dd1 0x1ad45178af31b41 0x3adc42646a1a1f6) (w 0x2f442218a1d0e4a 0x105c10583bd07fe 0x357c2e788cc8d53 0x1d4a369c27f1b62))) (q (q (w 0x1c1613f8439073e 0x36c48b985430645 0x1d364c186d720ea 0x260c3c0832322e5) (w 0x142498e728eff 0x198c36e9003086a 0x1ca42a98af30f06 0x215c26247af8e96)) (q (w 0x1c5c41188c50632 0x1254294837b0d4a 0x1ebc8b98d530efe 0x19c42a9874b0e5e) (w 0x1c143a690fb0d42 0x9fc1d58af31452 0x20d47738d388a53 0x19c48b822f0aa6))))) (q (q (q (q (w 0xa441498319064e 0x2032148c23904fe 0x1ebc1488d530336 0x9a400389dd0a52) (w 0x28a451386b50ce2 0x1e1a0cdc55315e6 0x66c45f85ff06de 0x1d4c3a587290e5a)) (q (w 0x2bcc5148a27123a 0x2bea0cdc3ab1272 0xc8c1708b930516 0x45cc38285290a86) (w 0x66c36b8db10bfe 0xeac4c1878d082e 0x9a413f800713ba 0x66a148caf31452))) (q (q (w 0xa4451982e3082a 0x3ba0cdc00713ba 0x66e0cd829181e2 0x1fcc40a826b07e9) (w 0xeac382426b90aa 0x28cc35486d285c7 0x260c0628a010062 0x24e40158db10b9e)) (q (w 0x9fc0cd8a250756 0x2bcc51482e304d2 0xb8c0dc80ee85c7 0xdc01d822a8373) (w 0x1e1c56d82e104be 0x2bcc1de8e49167e 0x2892115c1b90872 0x6e4115819b1a3e)))) (q (q (q (w 0x1dd41d98c3a8373 0x28cc1ac84170696 0x28941058ecb0ea6 0x18341d589390336) (w 0x225a115c2e301de 0x46844ff82ab04e2 0xa9c6aa80b10e5e 0xa9e4c1835915ae)) (q (w 0x1ca43c383bd1a3d 0x8ac153819b144a 0x1d2c17180ef0372 0x3a6c60e82cc8373) (w 0x1d9c36e86df2342 0x260c3c3878b0eca 0x1152115c2e301de 0xa9e1d589390372))) (q (q (w 0x322c45b84790d11 0x189471c8dbb110a 0x22dc34442e18296 0xece76a847b110a) (w 0x1b2c1d982e11a29 0x105c6f087850472 0x8243948cf301e6 0xa9c1ac8ad71656)) (q (w 0x82c4f98a2b0ce2 0x2bcc51482e301de 0xeac49c81b91426 0x8ac2e7819b144a) (w 0x333474d4209877a 0x357c3988765195e 0x3bc1de8209144e 0x2fa4347420985c6))))))) (q (q (q (q (q (q (w 0x1cc43b28caf18fa 0xa843a742a78dae 0x21743478eeb0e56 0xa8636b84ff09f2) (w 0x6ec7a1801b08cd 0x50c3fe8b8302ea 0x334441987eb0296 0x82c56b8a871702)) (q (w 0x11dc27842e1820a 0xb843958b390d1e 0x284c1d58939144a 0x17ec74d42e18cf2) (w 0xa84170895b2172 0x1b5c1538ee50b9e 0x6e417180ef0336 0xd2c84a42a18412))) (q (q (w 0x1ca45198ad7082e 0x260c8da87851636 0x28941d589390416 0x284c17180ef0336) (w 0x102153c2090372 0x2e0441987eb1706 0x225a020c10b150e 0x1ffc55088231c5a)) (q (w 0x1041ac8ad71656 0x3a6c28682a70f02 0x82c515860f0bf6 0x6e450982e301de) (w 0x66c51283ab1272 0x173c1508a270412 0x11e423d89768083 0x105c2788de10f6a)))) (q (q (q (w 0x10fa153c1050416 0x428c06380971c4e 0x5d40dd8ed50f76 0x52c0a187fd1706) (w 0x3344419884d0fd6 0x28cc68d8a871702 0x1044ad8105054e 0x82c4f98a2b0b9e)) (q (w 0xeac49c82e301de 0x289c104819b144a 0x1060dc8a130542 0xa9c5198ad31a35) (w 0x3bc4f98a2b0bbe 0x24e40dc8a1305c6 0x8240cd8a250756 0xffa0a5c2a1144e))) (q (q (w 0x8ac0a5895b15a6 0x24e40dc8a130082 0x3cca020ccc10756 0x201c481414b8216) (w 0x6e670787968337 0x2d02104c041145d 0x11bc1f883e31b6a 0x293c5d782351666)) (q (w 0x184a115c131071a 0x3c442df8b2b22ea 0x428410f805b210a 0xe340ae8efd031a) (w 0x2ebc52784ff0262 0xa9e5a98a3c8543 0xb862d086431d3d 0xeaa159c2b301dd))))) (q (q (q (q (w 0xece5dd82e3854e 0x87c1facca31411 0xdda22ac38d05be 0x11541534467a2ea) (w 0x130a153c3ab0766 0x1fc0ae85a70a42 0x115639c83768767 0x3ba1a0c34101dd)) (q (w 0xccc231425184a2 0xe3410f8fc289e3 0xa9e1d582a705c6 0x358a171c73b06ed) (w 0xde2294c12907e2 0x71a2dfc11d028a 0x1ac449141c787de 0x4c415084f28c1f))) (q (q (w 0xe341f94613871a 0x2d3c74b468992e2 0x2e2c1cb89cd049e 0xeac1c6870b0122) (w 0x177c2d942998532 0xa9c3268298872f 0x1a8663a8dc68533 0x1d541cbc39712c9)) (q (w 0xe341988d5f1766 0x291c53282a7132e 0xcc61d58613143e 0x8442948b691511) (w 0x184c50f8397071a 0x3f0c1fa43978eae 0x14a608e8e2e87eb 0xeac19883971afd)))) (q (q (q (w 0x8aa198ca65054e 0x178c47c422b8542 0x45d46bf83f112ca 0x16ca150ca65077a) (w 0xa8419843978bc6 0x178c71142a1854e 0x1d5c1de83f112ca 0x10a41ed85188663)) (q (w 0x195c49087770a6e 0x5044038a99114e 0x24040f2821b12ca 0x25e40c6890311fa) (w 0x17743148a9719e2 0xcc430989c3143e 0xeac1c684650eae 0xcc60968a57054e))) (q (q (w 0x42721c4cc750711 0x25940a085df1f3e 0x1a244bc818d03ca 0x18a48ba8613143e) (w 0x2ccc4e1838d0852 0x4b41988d7f22ea 0xa9c1d5838d000a 0x265c5a785aa8663)) (q (w 0xdd21edca0902ba 0xdf408e83db0e76 0xf6e1d5838d19e6 0x171c032874904f1) (w 0x5745a783b3017e 0xa9c326811d1412 0x97415d83ab132e 0xa8433c8a650662)))))) (q (q (q (q (q (w 0x57450440bf8532 0x2fc0c643b382b6 0xf6c1d583b3071a 0x2b1a05fca650662) (w 0x447a2d9c5cf0bbe 0x2d040de838d1656 0x1fc1088a090ae6 0x97415f80bf07ea)) (q (w 0xcc41d9838d07b6 0xa8433c83ab14ca 0x23e46bf40bf8532 0x16cc05f83bd22ea) (w 0x2994198822b143e 0xa6415086790756 0x86c1fa40bf854e 0xe345328331017e))) (q (q (w 0x2fe1d58b530756 0x2d4c4cb83ef0b6d 0x1e945a78dbc837b 0x31843a383b30dfa) (w 0x2d4c4cb83ef036a 0xf8c1f881a51682 0x632115c1bd0c86 0x13f214cc12d010e)) (q (w 0x361476342a182f2 0x1cf43cf82c4854f 0x9641b5827b0cee 0x86c05e82a7049e) (w 0xa642ce82a10322 0x19141158005025a 0x31843a3838d037a 0xfbc0da83f122ea)))) (q (q (q (w 0x101a05ecb53132e 0xe3426f8d850076 0x2f438183ef036a 0x2d4c321899718c2) (w 0x137a0dec5a1025a 0x6f40c6802f1b0a 0xfbc0da838d025a 0x265c63080bd0e06)) (q (w 0x1ccc26f41bd96a6 0x6f41d984d10962 0x190c6f181a51682 0xfbc0da83e307e2) (w 0x265c63080bd0e06 0x265c1f785b716a6 0x2f61d580bf16a6 0x2d4c504838d0a51))) (q (q (w 0x16dc170818c837b 0x6f40e389c30076 0x2d4c4cb838d1ac6 0x4b408e8a08837b) (w 0x130a0decb53037a 0x344cb8b4f0e4e 0x5fc0ae8459000a 0x265c27e80bd037a)) (q (w 0x5fe1d580bf16a6 0x63402d82e30b55 0x2f40de815d02fe 0xe341d580bf0e8e) (w 0x2f67e78a9c80b7 0x3e8c426871f1805 0xcb48de40bf8886 0x6f639a837682ff))))) (q (q (q (q (w 0x6d41668d7108b5 0x43c4038d4e838f 0x55c1818d2d112a 0x71c22d82cf0816) (w 0x43e3118a571be6 0x2ca42e4852b1215 0x10b41dd8d9b0f4a 0x24844b2810f057e)) (q (w 0x177427e862f0422 0x35946bf8a3d143e 0x164423284670d92 0xe340de8b2b00b6) (w 0x8ae6b1823119ee 0x294413483891b81 0x222213dc6e90dea 0x1e8c38a8521204e))) (q (q (w 0x3bc0878a1f04f6 0x92c20585e3148e 0x116c4b2825705d6 0x35fc1088921038e) (w 0x13f43178df302ae 0x16442328a3d15ee 0xe340de8b2b00b6 0xd246b1823119ee)) (q (w 0x27411583550e76 0x6f63118a14821f 0x31b20e3c9d1143d 0x255c02d422b82ae) (w 0x1d5c1cb89648463 0x16c4ab8a4084af 0x3e041188a6484f7 0x318c325410f821e)))) (q (q (q (w 0x594009828d09fa 0x45d402d8591071a 0x42dc7cb821f07e2 0x9a47878a5082cb) (w 0x5940c5428d851e 0x87c2028efd021e 0xe345c24165871a 0x185c6d18302851f)) (q (w 0x13f437e8f4b03ca 0x95463081b51be6 0xfc402d8a3d132e 0x45d46bf83e307de) (w 0x594087828f0aee 0xa3e0628a1e84ab 0xfbc63086fd1742 0x33a412a810f22ea))) (q (q (w 0xf8c0b38efb1be6 0x8d44bf4255821e 0x25740f48918846b 0x8ac5324299920e) (w 0x9ec20590810d3a 0x16441c68235153e 0x43c8ba8d7f00b6 0x8ae10d825502ca)) (q (w 0x29044b485dd1e9d 0x35fc1f88d3d0aba 0x9540b2810f22ea 0x3bfa115c05b0456) (w 0x8c44b485e302ae 0xef402d85912102 0x9ec8ba8d7f07e2 0x594115829904aa)))))))) (q (q (q (q (q (q (q (w 0x291a087c10f07e2 0x13f42694165818a 0x8c410f81671df6 0x28f487b89088457) (w 0x8ac7c0810f01e6 0x43c7c08b3d00b6 0x1f603e80ee80b7 0x3df2087cce301dd)) (q (w 0x1634798422b8c0a 0x1dea118cb6b1532 0x58211ac3d90bc6 0x58660385f71046) (w 0x16c15d825f02fd 0xabc077416182c2 0x13ec0b0818c82ff 0x9565d880ee82c3))) (q (q (w 0x10a4779816114c5 0x25940c7821f147a 0x169c30b805b2142 0x2d3c788874714ca) (w 0x3e040ae800f1a76 0x58437180ee82c3 0x29445238a650852 0x2d3c788874712ca)) (q (w 0x57480990a109f6 0x34ec7c0805b001e 0x16444aa860e82c3 0x308c3988d6a84f7) (w 0x55c47742998c8a 0x39542538f768543 0x2d8468842a78e8a 0x16ec41f42af8f4a)))) (q (q (q (w 0xb163118ab702ae 0x424a170c1b508bd 0xb8e7c082111f86 0xcb64b189850f0d) (w 0xcc60fc81f11275 0xd261b9846d1275 0xdae482820b1231 0xe26103820d1275)) (q (w 0xe364b281fd1289 0x379a1cbc5531725 0x367450443bb8aae 0x1c5c18c8fd687b7) (w 0x1e5430b86e91e52 0x2104425890317f6 0x1d5c20b8387151e 0x25d41348ecb10fa))) (q (q (w 0x265c579809d1132 0x3bc44b814f0aa6 0x36744cb43e388de 0x2822203c46f080b) (w 0x3934590442d813a 0x25d415e8407112e 0x2822233c46f085a 0x3c4330446d9d96)) (q (w 0x17fc4cb874b0ea6 0x11b443e84671336 0x11bc21682bd02ce 0x2a7407883e288cf) (w 0x119c43789971df6 0x3c62378407112e 0xf8e2378405112d 0x267a202cdeb08dd))))) (q (q (q (q (w 0x101e23789971d96 0x22a404e80e912e9 0x226420283e301e2 0x101c237899715e6) (w 0xf8e1ed889681e3 0x3e4c2e78c0f1151 0x3b2c396887d0b0e 0x3c444b89970e96)) (q (w 0x10161ed82bd12ea 0x10144378a9d07c5 0x2744cb440590e6 0x2744854405880a) (w 0x101426884dd09ae 0x2e6c445887c880f 0x21ac39f89d904d2 0x3bc6ab874b0b0e))) (q (q (w 0x11d4485823719c6 0x137426b847301e2 0x21c4439840509a2 0x11cc0788a03080e) (w 0x1cfc43e4467880a 0x28ec607846d8e96 0x11cc07885870b9e 0x119c44f840710e2)) (q (w 0x137426888731216 0xf8e1f1840509ae 0x13741f183db1ee9 0x21cc20284d709a2) (w 0x119e569886e87c7 0x42c2202c0130809 0xe241b5446f80b6 0xe2621d8a9c86d7)))) (q (q (q (w 0xb1a21dc65116bd 0x10bc78d42c78432 0xc60628030885f 0x40fa239c7d31539) (w 0x1aec46544b18916 0x135e0f88e7089a3 0x3a3a26ec039164d 0xc4406b44df8d76)) (q (w 0x13f65528a9c81af 0x2a722c6c6211bb1 0x1ad400e459d92d6 0x74e0e98a9c803b) (w 0xc8a066c5590199 0xe7407743238f02 0xce619c80ee873b 0x3ba125c24b01dd))) (q (q (w 0xe64077433f867e 0xe2e1c580ee8733 0x3ba1a1c34301dd 0x22c077432f865e) (w 0x23e04780ee8117 0x3ba048c09101dd 0x1e40774085810a 0x20604080ee80f3)) (q (w 0x3ba127c24f01dd 0x9cc077427184e2 0x9d613a80ee84e7 0x3ba126c24d01dd) (w 0x224077425384a6 0xa6e14d80ee8113 0x3ba14ec29d01dd 0xaac077435986b2)))))) (q (q (q (q (q (w 0xaa615480ee8557 0x3ba158c2b101dd 0x9fc13c40ef855a 0xab613f8c1084f3) (w 0x96a12ec27f04b9 0x9fc1d3425b84fe 0x24e13f8092874f 0xe821cfc27f073d)) (q (w 0x4142de427f84fe 0x5361e6814c820b 0x1a3c34982eb04b5 0x168609e83de8743) (w 0xe763a1839d0ea1 0x395a260c0910981 0x13ec4ed45b3811e 0x1d1476945bb93c2))) (q (q (w 0xf642f182028b7b 0x59c4c582bc8407 0xaf423884c0857b 0xc3415642bd81e2) (w 0xf34604886a861b 0x3c41f183950742 0x21c4579889908ea 0x1d4c15e8a091f02)) (q (w 0x11c435542bd9412 0x21f423a86f501fa 0xe861e68cd481fb 0x4ec504908b0b15) (w 0x402a09dc2bd01e2 0x2824078813b2116 0x10b621688708277 0x227c236d13108d9)))) (q (q (q (w 0x4ec454842d057a 0x4ee1ed889707c6 0x282207ec74501f9 0xaf444f84670276) (w 0x33209dc09d10e2 0x4ec50440cd886a 0x12ec06680928277 0x154c1ac84c5202a)) (q (w 0x4ec15e80f10ea6 0x11b4438409395e6 0xaf444f83e3013a 0x33404988a8819b) (w 0x225a049ca090b22 0x24e50480931b3a 0x21f2066ce1b0f89 0x85c6c340f181fa))) (q (q (w 0xaca04fc09f0686 0x7c1b240fd8682 0x2d200fc10702e2 0x22b43dd41718aa6) (w 0x27483c42bd9ffe 0x29446e583b887b7 0x291c4cb8ffb1b7a 0x15c20343b9818a)) (q (w 0x341c25e80e7005a 0x298c1dc89c908ee 0x2dcc76a402d8482 0x116a073c34b169a) (w 0x18a47c343b98716 0x24fc7c089e287c7 0xce4159440795e6 0xce419782cc885b))))) (q (q (q (q (w 0x133c4cb90c4886b 0x17748c4446789b2 0x10ce002843288db 0xb62238c0910985) (w 0x15406a42d98c7a 0x1f40b0405581b2 0x58608f809281b3 0x68223ac6b31ea1)) (q (w 0x37c423a8ed10bf2 0x67e0cf876e8343 0xa5223ac4152211 0x204049429580d6) (w 0x2d9c2b984bd8112 0x38fc70b44d98b56 0x1a9c6e386e90e46 0x162e1348a8f1176))) (q (q (w 0x12ae25582750d5d 0x6340c5808b044d 0x184e04291248c1f 0x3622b0c5611d79) (w 0x366002856b027a 0xdf2317c48317c1 0x5fa328c12d049e 0x3c5a330c2b32082)) (q (w 0x3cdc619811301fe 0xf345e28c25225e 0x285454e855d0eae 0x240c2af8a3509f6) (w 0x2a644098d43182e 0x20fc4208b6b14fe 0x28e45e68839107a 0xd2c7c089df02ce)))) (q (q (q (w 0x43c3a98269072a 0xc4e1898af3146e 0xc8474c8e272205 0xc4e1898a3c89f7) (w 0x157e36782450d09 0x1de2344c6211d5d 0x29fc54c868506ba 0x3da21aec7210e3a)) (q (w 0x4f45d9451f8a3e 0x1d1c160413d8682 0x2a4427c89348d0b 0x1d8c36e90510f06) (w 0x190c2fd829e89f3 0x3c202468f8e8e 0x14d432944058012 0x15c36d837e8d27))) (q (q (w 0x4432185af0b6e 0x1c240068005169e 0x12ae37a84aa80af 0x164166824b0565) (w 0x188c150405984e2 0x1a9620590b28b5f 0x116a204c409085d 0x10ea1fbc3f71922)) (q (w 0x4022065c6d70196 0x32a353c6f904e6 0x9cc8e940cb8a46 0x4400a80928d53) (w 0x180c2f986ab8016 0x1c3c19787068be7 0x1c4ed46038fc2 0x94419190748d5f))))))) (q (q (q (q (q (q (w 0x1c62202c771080a 0x24a19cc6db0672 0x1982358c913171e 0x121430a8e1d02f6) (w 0x12a45a78d391cc2 0x1d1c31f84710122 0x5ee1098d810aa6 0x1f2447089f106d1)) (q (w 0x185612088c5117a 0x1bd47208c3d0d59 0x54008813a8d5b 0x3d743d387690016) (w 0x42b2005c7470c7e 0x16415540118432 0x17c431d8668802b 0x1ace2a186aa80b3))) (q (q (w 0x35141a08e411a22 0x3c09d46bb8dea 0x1aaa364c0130012 0x1b4e6a38fdb131e) (w 0x351c6a4822b0d55 0x1904355422b843e 0x263c2a980590cd6 0x19b428286aa80b3)) (q (w 0xaaa282cd4710c6 0x15c005827d089e 0x18fc2db86e105d6 0x262479086c921ca) (w 0x154c1a087170dfa 0x1cb439987a48017 0x1ea431d86ab162e 0x14ac32540579eba)))) (q (q (q (w 0x263c33588631886 0x1f4042813a8c77 0xb9417582b28277 0x192e1898a2485cb) (w 0x24a364c4f90d55 0xcbc00a82b3010a 0x16fc0948b2d1b56 0x1aaa36fc2511632)) (q (w 0x3c04946e391ca 0x2f5a004c0130012 0x674355400f8422 0x1d1c3b18bf10d1e) (w 0x11c406f817a8027 0x18fc2a98ae30cd6 0x676125842c82f7 0x85c26185f513a5))) (q (q (w 0x242aa808f0b82 0x11dc39c869a885b 0x1aaa2aac6970d22 0x2430285f50722) (w 0x38d21c8c63f15c6 0x31e48bc45c18426 0x17d62ee8aff1532 0x17060488b190b81)) (q (w 0x19ae0bf80630cc1 0xaca348c6430d55 0xaca19fc33f011e 0x16dc12686db096e) (w 0x172c35586430ae2 0x9363a383411312 0xacc155808104f9 0x1a5e0a38f06896f))))) (q (q (q (q (w 0x2c8a005c00b1fdd 0x1a6e048821f0b36 0x1c5c6b985570449 0x16c5818c610dfa) (w 0x192c49d470387e2 0x1304245827a8c97 0x35dc13a84a70122 0x76c771827a8e0b)) (q (w 0x1bd480484ab0122 0x1c1e72a8737094e 0x308c385c54d0d55 0x18fc6b587310d5a) (w 0xa64355470f9a8a 0x1aaa14cc6f5103a 0x1c8e5f884f9103a 0x3c21bac35506e9))) (q (q (w 0xac239ac0810112 0x3c2139c32f04e6 0x1aa47ac82cd0156 0x362c12890991b1e) (w 0x12ac3a2878d0cea 0x1bd468882988157 0x3a0c36440f18682 0x2ae00480aa8d93)) (q (w 0x169c39984950b15 0x162e0a087470b52 0x309c20f84251035 0x1d0e1aa87ca8e7b) (w 0x11b616d844d08d9 0x377c5f884f90d21 0x9c22646918e8e 0x2a642fa90290ef6)))) (q (q (q (w 0x1fcc44140278bba 0x1d3e07981c88e9b 0xc368b28fc90619 0x1b8a3b3c34b1221) (w 0x18fc3a38e831e92 0x1dbe6c086b08dc7 0x27dc39186fd1521 0x50c7a047758e8e)) (q (w 0x1de623287bb1ffe 0x1aac3b486431cd1 0x411c18684b50db2 0x155c52c430d8dea) (w 0x1dfe36d8f208ef7 0x1aaa3c2c3cd1491 0x1e5637a8d451322 0x3ba3cbc5f70d55))) (q (q (w 0x94c159479f84a2 0x2438740898112 0x15ac0988f9c84a7 0x1e960488be28e1f) (w 0x1af636086bd2275 0x2d0a360cc5518f9 0x1f123d7cd351c06 0x269c17487c30a6a)) (q (w 0x1a323e2c4170c4a 0x1e6c3e1890305e6 0xbce20b86250dde 0x39b41368dfd20d5) (w 0x20ba346c34b1a6a 0x34d43e246ef82a2 0x129c3a485c68f87 0x1f142998e9c8f8b)))))) (q (q (q (q (q (w 0x14343e18a51016a 0x19348c68b431902 0x1e341a58a0714ae 0x1f161e48091082e) (w 0x15c40e785c90b49 0x3a5c7d78727006a 0x129c38280b50982 0x294201ac0910e92)) (q (w 0xefc01a87c50d1a 0x7e42f783bd0792 0x281c2bb8c8d128a 0x173c2e885db1b3a) (w 0x185c60d8076806b 0x27e429981f9082a 0xef460583ed126a 0x1a3c48586dd16de))) (q (q (w 0x29943a3876317e2 0x246ce8439006a 0x23243e186b6806b 0x176c2e884311686) (w 0xf241a58a0714ae 0xba203bc5ef077e 0x206446386b70c52 0xd2c532807705e6)) (q (w 0x295c2ed85d10026 0x2401a81f9140e 0x1bfc16886aa806b 0x1de38c87110e62) (w 0x378a01acd9d0069 0x243a3829f1572 0xef429f832c853f 0x412c5a783370986)))) (q (q (q (w 0x2d5c2938ff901e6 0x173c004829f14ca 0x287c7f089450416 0x299201acd9d006a) (w 0x259414f82d18c22 0x24a218ca1f05e7 0x47e2b5811f2026 0x173c4b285df0861)) (q (w 0x298a01acd9d006a 0x51c5ff4431822e 0x82c1e6834b0ae3 0x17742f184310d1b) (w 0x242a01ac03514c6 0x37dc0d08abb1786 0x10c6004856b0762 0x45a01acd9d0069))) (q (q (w 0x45e2ee85e30d1a 0x5041a588b51951 0x2d5c7fd8a4701e6 0x185c14f8a65018a) (w 0x45c53180350b9e 0x2ce52880b314a2 0x1ad433884771771 0x2d5c52380f30b0e)) (q (w 0xd42e780b3018a 0x2400940b38ad6 0x2ddc46086948027 0x9046828a7d193a) (w 0x1a3620e810b0416 0x1b5c84c84010d55 0x155c3468a471b22 0x10741de85d51242))))) (q (q (q (q (w 0x129c3a4810b0bde 0x18a4528801314ca 0x177c4b2801314ca 0x45c53180b3143e) (w 0x1d3440d45d5806a 0x1e64056831b1206 0x17bc1e483bf1a6a 0xd40098a650416)) (q (w 0x45c5318a0714ae 0x177c4b285db0ba2 0x2ce2ea80b3143e 0x287c5318fe105e5) (w 0x2cc4a281170b9e 0x5044b98ea285e7 0x1d2480985ab0126 0xef47f484a712aa))) (q (q (w 0x7e42f78629083a 0x298c2e7801314ca 0x25940598945022e 0x2ce52882f30bbe) (w 0x240a18dc20f178d 0xefc69a80ad21de 0x281c2f7841d0792 0x298c01a801314ca)) (q (w 0x25942ed85d1022e 0x367405982f30bbe 0x2ce1828278806b 0x287a08bc3cd1341) (w 0x367451e82f38072 0x40344264305806a 0xc9c285843f08ee 0xef465b89210386)))) (q (q (q (w 0x2dbc36e854d0726 0x3d6c62b890b083a 0x1f820e1c9451efe 0x2dbc36e83ed086a) (w 0x247bf8f5b1216 0x25120e1c1c307db 0xc166ce830515a6 0x142e49081f50991)) (q (w 0x32dc333854d05b1 0x30415d81c88ba3 0x2b0c02a80d50306 0x1d3c08b40c18146) (w 0x35621c8319067a 0x35402a80c10afd 0x142c53184390146 0x15343ab841d0766))) (q (q (w 0x18fc16c8a65014e 0x298c1e686170c7a 0x84c33382130ba2 0xd451e830500ab) (w 0x1aaa051cd9d0b9e 0x29e4728f7f1eb6 0x1b7438c831922e1 0x3560a08cb28183)) (q (w 0x197c20e80c105e5 0x29c2e882d903ca 0x28c2e780c192ca 0x45e01a8d9d147a) (w 0x11c3cd851d1e2d 0x212c4008abf03c2 0x39d407d810d035a 0x185c0f5841d063a))))))))) (q (q (q (q (q (q (q (q (w 0xc140b383cb14ae 0x259408b8a630bd6 0x1992023cd9d0146 0x41740f28201111e) (w 0x28f452b85cf008e 0x259408b8a63006a 0x2992023cd9d0146 0x367451e804720ce)) (q (w 0x1d4a01ac5cf006a 0xd41ed40478732 0x1b5c03b40a38b22 0x2e3400e40779dca) (w 0x2744ef411781ca 0x7268ac89e8835b 0x51c41f87f11139 0x24bc10a89211f62))) (q (q (w 0x78600485cf07f2 0x8064b281030a89 0x27a451e83a503c2 0x7860518945006a) (w 0x5cc2b4803f0005 0x16d4071801f03c6 0x210c5b587f1100a 0x19c441c883f1fd6)) (q (w 0x7cc7d881470852 0x301c3548a510c52 0x173c2348577140e 0x33243aa872907f2) (w 0x72452380090696 0xd44f485cf0b22 0x1d9403b4003947a 0x2460383411dca)))) (q (q (q (w 0x2dac0d78362803f 0x51c21488391fd6 0x18a4081834b1f62 0xc4b28a3d03fe) (w 0xe051894503c2 0x173c001829f14c9 0x32344a240038146 0x28c51e8003143e)) (q (w 0x35646f185b680ef 0x2994071c0091dea 0x287c2ef896500ee 0x27a451e85cf0006) (w 0x28f2001c0a3006a 0x25140018a6300a6 0x10945a140778146 0x390c5db8a93078a))) (q (q (w 0x2eda0e4c147099a 0x13340e48e4307ae 0x10c44b241c9828e 0x298c2ee8a1f0bc6) (w 0x29942e78a3d0006 0x2d0a001c0a300ee 0x17a46d740778c6e 0xe42a98a1f0cda)) (q (w 0x27a40038a630b9e 0xe6ce8003006a 0x162479a80d902c1 0x4f45d48a1f0ad6) (w 0xecc7c140a38b9e 0x287c79a8587091a 0x1ccc3b289650bbe 0x1b5c77283f915b2))))) (q (q (q (q (w 0x4f64f485cf167e 0x47c23b912314a1 0x162479a858701e6 0xc2e78a1f0ad6) (w 0x16a42e4890a823f 0x7dc49041619f06 0x5041d98feb129a 0x424c0e5819302c2)) (q (w 0x29443a48fe92026 0x10a4314834b01ca 0x84407186cb14ca 0x25941fc8d591ece) (w 0x4f4523811f0bbe 0xc2e78a630146 0x28e51e803513d2 0x178c50f89fd12c9))) (q (q (w 0x173c51e80a30bba 0x1b4c50f40a38006 0x3e2c531821f0bd2 0x28c01a89e90006) (w 0x38c115896481c7 0xc01a89e90146 0x30b44b140039b3a 0x7e1a0801f0dae)) (q (w 0xf5454785611969 0x1fa40738425083e 0x291c50f8a930296 0x357c6fc81472066) (w 0x1d1c3b182c117e2 0x295c001820114ca 0x259408181ff140e 0x298a01ac0090696)))) (q (q (q (w 0x40c0ff80350d7e 0x28f4528834b12ca 0x151451e4035928a 0x29944a289650206) (w 0x379201ac03501e2 0x15145498a650816 0x2d5a051c14703e6 0x3cc0858a1f0c1a)) (q (w 0x38c6ac80a281c7 0x28e4a28a3d006a 0x1aaa071cbbd1e61 0x206a073c60b0bf2) (w 0x1aaa08fc3c507ae 0x10c46f881a10c16 0xa415e413d8012 0x4f40338a1f1b66))) (q (q (w 0x8e4130826f01de 0x2a3c40f83651cfe 0x1fa42128b6b15fe 0x2a4c1e283d70fd6) (w 0x295c0018bb702de 0x7cc1a58341140e 0x29940788a51028e 0x4f450f402980a6)) (q (w 0x14c53280290216 0x298c01a8a3d128a 0x10740ec40298146 0x28e66d89e8806b) (w 0x3c65f88963053d 0x196a0a5c00307c5 0x214c45586550ce6 0x1fac3f887f31532)))))) (q (q (q (q (q (w 0x29940a589e88343 0x52e0518965027a 0x298c009803514c9 0x287c085803594c2) (w 0x27a410580030296 0x28f44a280a312ca 0x317c85d40298052 0xb20a5cb6b15fe)) (q (w 0xcb4016c8d70942 0x14cc29a87930856 0x1c7c1a68c9d077a 0x457485d83690cae) (w 0x2dac53f8abf1156 0xc3f587e90fe6 0x1dc40628a470482 0x72e0788a650c52))) (q (q (w 0xb20ecc1471289 0x1e4c215832d0a26 0x1c7c1a68c9d077a 0x42ec1b486570aae) (w 0x2afc455892122ba 0x1fcc0e58b6b14fe 0x90400187eb0fd2 0x18a43b880c5148e)) (q (w 0xc02016c0f114ca 0x1cc4908557016a 0x764016816b00ce 0x28f40ff802913d2) (w 0x31452389450206 0x3c4532861112ca 0x21b2016c965147a 0x5ac6dd81d70d26)))) (q (q (q (w 0x72e0ff8073012a 0x24842ab83450e31 0x281c52b89e90396 0x26c03881d48397) (w 0x1f1c6848e990fb2 0x1b2c3ac81cb06ae 0xf1c11a877709ea 0x1ff447b81b70376)) (q (w 0x21343f588a30f92 0xf643e08ca119ba 0x291c120802d14c6 0x25940ff8103018a) (w 0x28f44a28a570006 0x114528402d8052 0x303408b832d0666 0x291c4f4860d07f2))) (q (q (w 0x2409e8a65018a 0x1140298a62808b 0x2514022c13d14ca 0x1c60168029147a) (w 0x18a46828c9d1485 0x4f45238a65083a 0x28f44a28071018a 0x28f2038c02d0052)) (q (w 0x1b145314045808a 0x11409e8b6514ca 0x15ac016807101e6 0xb60148a3d128a) (w 0x10ac3f983d52295 0x32f44558be50846 0x1160ff8629159a 0x291c0a587eb0d2d))))) (q (q (q (q (w 0x1d1c16089f700e3 0xc4f4804514ca 0x298c0858a0714ae 0xa44a28a3d09aa) (w 0x116004802d143e 0x28f402284390145 0x11142264045928a 0x15f42c187730e4a)) (q (w 0x42c5b58aff1532 0xfe421d80708137 0x26a038c10b0006 0x52c0858aff18b6) (w 0x2d641eb86970fd6 0xc4f4807114c6 0x287c0858a3d0052 0x1144b28945005a))) (q (q (w 0xa410580348053 0x287c085804512ca 0x28f44a28003005a 0x378c36d85b68053) (w 0xb600485cb0e32 0x169201ac6451f41 0x1ca4399851f0a92 0x148c59f8d5f10ee)) (q (w 0x11600483f90dae 0xf640818da51e61 0x26e00481b480e3 0xfea051c0090599) (w 0x24630414b8012 0x72e0048c76836b 0x366a0eac0091521 0x2446c41d78012)))) (q (q (q (w 0x78600488e283b3 0x23ca070c00901c1 0x2457441f78012 0x8d60048df28403) (w 0x2be214fc0091605 0x2473542bd8012 0xb360048ebe8583 0x34ca179c0091895)) (q (w 0x245cb43018012 0xc60048030860b 0x179a18ec009180d 0x24058432d8012) (w 0xcce00483de8163 0x2eaa1a6c0090b6d 0x241f943578012 0xda600490e486cb))) (q (q (w 0x285a1e3c00908b9 0x2406f43d58012 0xc8e004832281bf 0xb821edc009169d) (w 0x2436f42e18012 0x5ee004817a87bf 0x9321f9c00909f1 0x24381424d8012)) (q (w 0x46004801087f7 0x10d2211c0090b41 0x2400a442b8012 0x10c600486ac802b) (w 0x32a21ac0090d09 0x2439140cb8012 0x113600486c8888b 0x1dd222ec0090d21))))))) (q (q (q (q (q (q (w 0x1cc0f740098012 0x1c60a3807083df 0xd2c53287571e7d 0x287c0038a630016) (w 0x8644b286cb0072 0x154c1a08f210a0a 0x332a005c02913d2 0x12360a38fe315fa)) (q (w 0x127226ac33b0059 0x79c038848d00ce 0x1c531896500e3 0x287c4f485530016) (w 0x2e4a280290072 0x2c246c2191b99 0x38a005c02913d2 0xa1447b449d8eae))) (q (q (w 0xb0426e4285984a 0x354a26ecf7f19fe 0xd0c11144f581be 0x10e42a98cb709ba) (w 0x2f1227cc0290016 0x42c27c8a6311b6 0x25140148039143e 0x181c1f644f98016)) (q (w 0xa121f6c4f90052 0xfb4142ca63079a 0xc27c839114ca 0xfb64a280290016) (w 0x2c7b9866f14a1 0x25941f68039143e 0x13e601486e314ca 0x2a3c00589871289)))) (q (q (q (w 0x13e4523913f1056 0xa401c8a1f0216 0x2c4b283ed128a 0xe40388a1e89f3) (w 0x154c4b283ed128a 0x1c601484f914c6 0x287c00586070385 0x1c41c88a650072)) (q (w 0xe4453282850052 0x2514014800b00e2 0x4084049400b8006 0x287c2b580d91a76) (w 0x17143c440298122 0x191423340718eca 0x72c01b80d681b3 0xf1c23181870552))) (q (q (w 0xd0410d808b12a2 0x72c0198da6806f 0xf1c23183b30552 0x86c045803712a2) (w 0x25413140338682 0x258c77a4037812e 0x259407882d081af 0x1d6c16d87f6830f)) (q (w 0x544136884d021a 0x29a423a8c3702aa 0xc20a90d719ca 0xd2c1e58a0714ae) (w 0x61c531410d840a 0x298a086c965021a 0x4664060418793f6 0x70e0f58cd48183))))) (q (q (q (q (w 0x4fc40f82f104f9 0x5440cb818d0f76 0x14640db814102aa 0x26404a88010ffa) (w 0xd7c4158833012e 0x2b3a04bc34b06ce 0x10ec22d825f000a 0x4444908097077a)) (q (w 0xa401983f70aee 0xc2148ef314c6 0x8e41588a57140e 0x25940f683410566) (w 0x2c0488a650c52 0x116c742809a8053 0xec42d14033886a 0xcc204827d000a))) (q (q (w 0x2441588029049a 0x2c0b38b0f0682 0x2e6c88a402993d2 0xce4b280c5148e) (w 0xf9c4158a8f2229 0x1b0c523843b077a 0x25940198a1f0222 0xa45288a6513d2)) (q (w 0xf9c50f4033947a 0x23dc52387c9018a 0x298c1ec8bbf003a 0xa452889650066) (w 0x1b52019ca65147a 0x99c5ae841f117a 0xf6436686cf21da 0x298c0728b9b0d6a)))) (q (q (q (w 0x15dc06280f1148e 0x10ea04bc34b12ca 0xbc12d4099886a 0x242c3708b7b0c5e) (w 0x102c0a0803508b2 0x20ac54790ed1996 0x291c04c8a631fc6 0x25c50f81110466)) (q (w 0x25944f480290066 0xca2014ca51147a 0x206c413882f012a 0x9bc21f82d50f9a) (w 0x311c20a8197032a 0x6ec1a58e6d0796 0x2a3c3fe884d036e 0x217c415883316d6))) (q (q (w 0xc0868a1f0222 0x8141e58a57140e 0x28f40148a5112ca 0x4344168a1e805f) (w 0xa4017896504d2 0x432a014ca3d14a2 0x24415982b104ea 0xbe0b38b0f0682)) (q (w 0x11242b590211411 0x2bb42e3403392aa 0xe041c182610282 0x291c85e882b151e) (w 0xcc50f80cb0222 0xd2c2148ef314c6 0x2994314874912ca 0x27a40178a3d094e)))))) (q (q (q (q (q (w 0x2994308800b0052 0x76a017ca3d12ca 0x407476887370e4e 0x129c01780338b7a) (w 0x291a014c00b0052 0x1a6c6b7802f8466 0x87c85b8d471216 0xe450f81110016)) (q (w 0xd652889650052 0x259406a85ad0181 0x61c0148039143e 0x295c532803513d2) (w 0x1dbc017403592ca 0x2c528803502f6 0xa401c8a1f0222 0x2164504402f92ca))) (q (q (w 0x154c017895511ba 0x4ea014c00b0052 0xbe0c7818b0236 0x56c1d9813b001d) (w 0x2c0148211005e 0xbe05281f6801f 0x2c0b38b0f001d 0x108415c400f93d2)) (q (w 0x15e400e82f505a6 0x11452389430d6a 0x295c5318fe1143e 0x2c01489e90352) (w 0x28f45328c29001e 0x294400782690696 0x8cc3178a46806b 0xa407982e30306)))) (q (q (q (w 0x1bf405140458016 0x8d468886e1012b 0x33f45048573033e 0x11645ad890b008a) (w 0x8440078a5101b2 0x4f450f89e90016 0xba022c029006a 0x2dd452384b10c86)) (q (w 0xecc6659093010e 0x1140a0815b02ba 0xd43a3813d143e 0xa44f4800f0422) (w 0x1002017c00b14a2 0x3a5c39380358dae 0x46c09383db08e2 0x11c2022cfe10122))) (q (q (w 0x1bba04bc53f0942 0x14dc893409982aa 0x2ab445a86571096 0x296314841703f2) (w 0x2d5201ac035148d 0x20ac4198abf1706 0xb2401a856708f6 0x16c405281550132)) (q (w 0x105c1a58a57140e 0xefc1e483bd0c52 0xd63628a630bde 0x28242b98ba50b51) (w 0x19242628b1d090a 0x248401a87271216 0x3f8450f80030636 0x21dc2f783bd008a))))) (q (q (q (q (w 0xa43628a63012e 0x28f4532800b0122 0x14dc5c89126806b 0x195c42589031242) (w 0x2ab445a83a9129a 0x21dc01a81410766 0xf241df8a631036 0x17bc36282e9077a)) (q (w 0xc53284170c52 0xd2c0d48a57140e 0x25c51e802903f2 0xb6c7c840358016) (w 0x9b442680991532 0x3fcc7da8c3b004a 0x298c1e68c3919b2 0x7e401a84150026))) (q (q (w 0x295c50380030696 0xf6a012ca3d0052 0x83c87384c31a96 0x4344490808d0aae) (w 0x9fc5e68a8f1096 0x2c014834b04d2 0x3b643d740358872 0x1bac55f88a71722)) (q (w 0x3e943cc884b10a6 0x107431481f9064e 0x28f401a8a64808b 0xd60178a51004a) (w 0x242a052c2691f4d 0x292060c0d908b2 0xd40098a6303f2 0xa451e802f004a)))) (q (q (q (w 0xf3424e401394a2 0x3ff456285d114c6 0xc0c480f32126 0x9600580290426) (w 0x92017c6070ba1 0x2484045809f0766 0x3c00183a103ea 0x2c109802f14c6)) (q (w 0x8ac4f4400f8052 0x9600580290026 0x4c1c8800f14c9 0x9fc6a5400f8052) (w 0x15456285ad0766 0x84c0128439001e 0x3e014800b0026 0x2aa2009c6292139))) (q (q (w 0x17ec7b384690e12 0x35640658ea70e4e 0x962538fe107f2 0x12442089ef0b8d) (w 0x30a454b82611206 0xbe21484a70e92 0x133c6c8853f1d4d 0x4c2998858806b)) (q (w 0xd42e381410766 0x3f8401289e903f2 0xd2c214802f14c6 0x1d24014800314ca) (w 0x28f4005800f094e 0x4e25380328007 0x349446e8ae71411 0x255425380130006)))))))) (q (q (q (q (q (q (w 0x3cca001c00b001e 0x5a468e400b877a 0xe8420b80e30462 0x3e1e6834b0eae) (w 0x2672012c5fd0d55 0xa620b83cd0f0a 0x2a02017c3cb2265 0x14c4f64033811e)) (q (w 0x15c202ac399161e 0xd2c1058a21079a 0xe6ce80028117 0x294a04fc33119a9) (w 0x18444b040a5856a 0x350c36a895e8197 0x20f41e483bf0796 0x105c13490ed17a2))) (q (q (w 0x40c69540d58696 0x22ac4fa8ada81b3 0x371479987f3077a 0x259451e810303fe) (w 0x298c2ba8f15000e 0x28bc0a7834b13d2 0x5340b740e38006 0x31402c863a821b)) (q (w 0x2a34792411b8aa6 0x2a1c562882b1eaa 0x117c00883bd183a 0x14c44b28341029e) (w 0x28bc08d8a1f0696 0x1c53189450006 0x28bc0718ee08023 0x41c4f340e38006)))) (q (q (q (w 0x125c0e48ebd0d9a 0x272c2b2826d0abe 0x393c29e8a850596 0x2a3c54688bb0542) (w 0x5243f587e914fe 0x19c41a5862303e6 0xd7429b8b0a8237 0x16542f086cd2146)) (q (w 0x22ec72784870596 0x32140b98623151a 0x52408d816f01ee 0x3b64851412783e6) (w 0x188c2438eaf0bc2 0x7cc0a48c8502e6 0xf5c1228c008277 0x14f486f84251d7a))) (q (q (w 0x228409d88951082 0x321407b81271056 0x291c071811b02de 0xd2c8968a1f018a) (w 0x7cc0a48a57140e 0xc5178a51128a 0x17246278a9281c7 0x1da48af8d6b0816)) (q (w 0x242c38880e705de 0x1bd44c48981060a 0x29944b280c501c2 0x44b4029835b143e) (w 0xd044a281f30292 0x38c0288a6313d2 0x291a071c003145e 0x436450f80c505fe))))) (q (q (q (q (w 0x25140f9814914a2 0x38c0018a2f0c46 0x102c03988a48237 0xc1472f845b1242) (w 0x259406282bd0dea 0x14c1ad8a1f14ca 0x7cc4f483a5225a 0x14453180e3128a)) (q (w 0x14e0018a2f0236 0x3ee206cc3d901b1 0x1c5c4c487a1158a 0x8642a983410022) (w 0x460298a3d13d2 0x299400882ff1985 0x263450f810b12fa 0x295c50380d912ca))) (q (q (w 0x25140018a2f0292 0x14c51e800714c6 0x2ac2008ca5113d2 0x52408181e707b2) (w 0x26344be8a1e81b3 0x299431a80d912ca 0xc517801106d2 0x28f40038a63128a)) (q (w 0x432008c9e900a6 0x423c2ba40538416 0x28ba071d1c701b3 0xf2c001810d9af2) (w 0xe344a281030022 0x298a08dc01112ca 0x38e30b8a2f01c6 0x2512091c0030245)))) (q (q (q (w 0xc07183cd021a 0x1804571410d8022 0x2514085810c824f 0x48c51e8127143e) (w 0x20da086c6170236 0x38c0f286690b9e 0x287c2a980110006 0x46c0918a3d024e)) (q (w 0x38e08689450c2e 0x25bc2738a8d08fd 0x107429c80af0fd2 0x82c54e814910a2) (w 0x44443769190815f 0x1b441787bb1036 0x295c50380ae80db 0x2514008811b0352))) (q (q (w 0x36b2057c003145e 0x2bc5328adb077a 0x38c4a280110416 0x298c2ba860d145e) (w 0x5aa057c11b0006 0x23f43f9834f00da 0x1e1c3aa8d0b1206 0x19fc1de83c9077e)) (q (w 0x7c4532803d0292 0x3e3c63280931242 0x36452e868b0586 0x291c33880af147a) (w 0x15d43068a51018a 0x295c5038a6300a2 0x25140088003145e 0x36b2057c11b01c6)))))) (q (q (q (w 0x25140018a2f18ae 0x4405783cd01c6 0x390c0809096815f 0x25bc24d8a8d1156) (w 0x5cc54187e90fe6 0x110c767911081b3 0x1a6034806c821b 0x1a248488e2b1391)) (q (w 0x9ac44a88ab1172 0x3dc08582410d6a 0x201c0f1406d8416 0x428c757803f112a) (w 0x3641e483bf00d2 0x1b40a4841d0bde 0x295c503805114a2 0x291c07b810701c6))) (q (q (w 0x2bc0858a1f018a 0x82c0018a2f14ca 0x298a01fc011128a 0x299401f8051928e) (w 0x25140018a2f0022 0x1d743af8e50807f 0x107442584c91002 0xef43fa810d0292)) (q (w 0x1e1c41787bb1242 0x281c0f0803d1f1e 0x2acc0d48a2f14ae 0x315c0288a1f0c02) (w 0x28bc532803f147a 0x46c07180110006 0x42c07b810701e6 0x1ec945015e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,1761333),(3,16980385985),(4,1148557008570081332),(5,57123700556860616949809172),(7,527425930027137760396243804185),(8,136349642915893),(9,1148554259925229721),(10,56221839806623085169639464),(11,17047683286),(14,4685936921013209440297),(15,9335169519912998150184),(16,59156649663194098976360092661241380869),(17,138555177050236),(18,1013431426824708302),(19,126035128831256813606764588),(20,4686035995257544810537),(21,8412152194057900466201),(22,77078171616935695953174704),(23,11806488217657465544733),(24,140204712960052),(25,123708212650024),(26,1108012516154925254),(27,2150098843603199928217192131338253),(28,15101255893),(30,139654620971061),(32,139104932773974),(33,3468379734760782635015),(34,172881056756109266926182807578849527013393),(35,16711688232),(36,15503843494),(41,170158797820741757707318536198358858645524),(42,628948802415102500871445323816),(43,1148548761964421310),(44,140202833780896),(45,12953264180),(46,572025878662660121),(50,7932847631706153353351),(56,1139540462795194523),(59,2576128491667399616550149602787372),(60,79723788034088),(62,84121834545192),(64,9195020328),(65,9076816019291618295955),(66,84121834528808),(68,1031425481549848616),(69,76170148492104238562189337),(71,9731907624),(72,10268778536),(73,9798992004),(74,140203773083820),(75,118211392774184),(76,218257487486980),(77,140200686117036),(78,2040001),(79,67705454280643519814574140),(81,12483674284),(82,76170812710008776531812393),(83,1139534415682830551),(85,1148544913940840488),(86,1720444884026662977),(87,136349642825748),(88,139102986289204),(89,126455716831273),(90,127008023117960),(91,936844939492425863),(92,9335160511064878801074),(94,1531277205459083332),(95,37782916652445147639054358),(96,1148554258851397782),(98,1876181),(101,69518990584005409204871221),(102,7748194942241065057763209997778960),(103,7637744768020833730696),(104,62871743399174749788635270),(106,564547810707035277113344466976),(107,9335169511116435366061),(109,1445707163271413785),(110,423374100778622995),(111,1139534415615680711),(112,140203236368577),(114,486445391383273513),(115,121510330744989),(116,4685936918815998222361),(117,117112150016204),(118,61964717119177838510112915),(119,792724804889280552),(120,1148557009845149909),(126,869295894159228968),(128,1540284404982276118),(130,7140250064340820585500926894383129),(135,16711360552),(138,29319919505389520752607257),(139,76472675230031511806189609),(140,207993875794555023565875363844),(141,136349912072245),(142,84122639949876),(143,14610384314609596538926),(144,86321663205428),(145,136345952182325),(146,117107988783156),(148,86321931657268),(150,84122639835188),(151,7859141721853539688500),(152,117108257234996),(153,86321663090740),(154,1108012516221624453),(155,117108525670452),(156,117107988668468),(159,954848892909838389),(162,12013690932),(165,103915527053364),(175,9335065927771692523604),(176,74962477582580656228229270),(177,15532653963203970900038),(178,16644743268),(182,227806659927586938473215590408),(184,127008694263944),(191,828753601908244520),(194,1445703311289425927),(204,9335083923479846879284),(205,3137823),(206,828757448319205416),(208,695760084589329389408634708000),(211,138546787024920),(213,423328047859794258857536158411816438046742),(214,136904230830144),(216,11806335077677747380245),(217,309515538777373061912037949457),(218,106115557081140),(220,38387896201690913408499734),(222,1008922871139590228),(224,76776087740495375929868492),(225,4686035995257544867869),(227,139654621479124),(230,71636972226331059244212378),(233,314468810091766587698415312928),(234,139100905914420),(235,1148553159809417388),(236,1148557008301629588),(238,1139528367697231896),(240,1139534415078260870),(247,10330361342607443001361),(253,586846449257846766231025156228),(256,7859141735599918260276),(257,37782916796570230849773585),(260,16980295766),(276,13134568225872583925796),(278,1032506372676056076587421311017),(279,139103590686896),(280,126038375953625141144420405),(283,119860593524838),(285,89462466222551896017911816),(287,27808430027330176501858324),(292,419244492735331101101125312557280397508614),(293,95118829191208),(295,90718635196456),(296,125905154768936),(297,140203236532439),(298,869295894293446696),(299,1116978478018699361),(300,125905155432500),(302,1026915284114505769),(303,1026915284114505781),(306,3300654586388159879863221498903696558469988356),(312,96218475716648),(313,1040432680737505320),(314,127004801294376),(315,16644710416),(316,126455515504681),(317,8523364120095464931460),(318,126455515504774),(320,154484739457046),(321,2576140869556192473976843096408108),(323,136349710696585),(325,139103590383803),(326,6004207332275452842885534624022536),(327,16644874324),(328,16711950376),(330,89464347790445215167488007),(331,4686035980413332357142),(332,140203236450508),(333,101716034101288),(334,91820295004200),(335,1148524020200898612),(337,15237506057474526461990),(338,1148554259789586471),(339,140203236507863),(341,828759099600830504),(342,95668719894569),(343,792358703388123861764077527072),(344,828759099600601128),(345,828759099466383400),(347,2150158271677774314969489882955825),(350,140203236270257),(352,119861197504711),(353,123709353599123),(354,3579060197555651739662),(355,9187491964739139117108),(356,14647097636781151133702),(358,1040453574142902404),(364,1117016417613045964),(367,136903627644980),(368,9408708775685859410080),(370,1067454278367510568),(374,1135037413527748797),(377,8117526774614909304884),(380,8194885793540530675554462311194649),(381,1117023562759479335),(384,8301904129064263073949),(385,188022998622293),(387,968389928563171462),(388,140203236532400),(390,9408879935014304120873),(393,123155570753623),(394,72240992360238507778736264),(395,15089999660526313381934),(397,707149264204234897),(398,139102986444974),(399,436899747228794905),(401,9335047911177784369204),(402,980563370873363775201135149088),(405,32038895664264827462058000),(406,1139548158973821085),(407,11879702568),(408,123155503390753),(409,9408708773486836031641),(411,4685765761686911057940),(412,125908041441320),(415,869295894159302696),(416,12953460776),(417,11879456808),(419,135255434215631),(420,1008892088639037473),(422,1148539965200146604),(426,12550823988),(427,12483698833),(428,136901613223976),(429,4612122915423555657753),(432,1072088114281993257530836820006),(434,1139516820946157620),(436,140203236532417),(437,1008889889078911009),(438,103916265316404),(439,103916265185332),(440,101715899752500),(441,702645111263600673),(442,846779546632224820),(443,846777896961998900),(444,828760198978109492),(445,846774597487591476),(446,846777896022474804),(447,68916594074382001775902852),(452,4685909891720541683777),(453,106115287646248),(454,1116978479695929377),(455,136902151184436),(456,140202833797277),(457,123708816728209),(458,136901614051380),(459,139104194699489),(460,136902151184424),(461,851228162691342361),(462,136903627317288),(463,864792843481686057),(465,4685909891719199367190),(467,1116998273120534569),(468,71947041444919404058340413643203772438),(469,14362550358),(470,4685896368825353682976),(471,11400551763843016368132),(472,1148554258851471495),(473,1117010915356762244),(475,76776087812551869449257115),(476,7121298999746991915048),(477,108864805740689),(490,139103590424628),(493,118210855846020),(494,38387305766268417840873500),(495,1031410636598706216),(496,307041168527758110209454997532),(497,572010485164548121),(498,136903559790678),(500,103916399468596),(501,139100906020916),(503,106115557072948),(504,106115556941876),(505,1148557009710850100),(506,74961333744809006574108724),(507,9372085506265398509741),(509,9408708776236152127540),(510,391859901187727385),(511,139100905775156),(513,139103322087612),(514,76473007694820935024934952),(515,136896043286552),(516,77078319028741654399123509),(519,1139540462862049332),(520,1031444175261040773),(524,37782658519626953905217568),(525,11806488200064071442464),(529,9408708769087514419240),(533,12483698728),(534,8302034750494611742760),(535,1148524020469530799),(536,140204578758864),(537,1035945576334688389),(541,139103590424764),(544,4686035991409254072349),(546,9408979023553499947060),(548,1040449725718012039),(550,9408979023552627556404),(553,4685864840878713151508),(554,1022420481855356980),(558,1148557007630352436),(560,968387732492722311),(562,67),(563,1117014767808667798),(565,462804790350093481308189430282135533568004),(566,4650222623862570666762513321887046147733078020),(567,869264005636980760),(568,114362498097192),(569,53332153114649),(574,1459212463857246217),(582,1117016417075994781),(583,138555176222816),(584,115465033918153988346748953),(585,1026937276964839556),(588,69824827531302),(591,56826647007790112698964401252586405894),(597,140203235794984),(599,999917328669024391),(601,15237582622516415488022),(602,8781713155606768705588),(603,8486331033006531444776),(604,17114005528),(606,9799016488),(608,108864805740584),(611,3837386685926659661849),(612,38387896201692564689485856),(613,507587455961990950708201242668),(614,15053020595190753755202),(616,4021840609816753848364),(617,17047232638),(618,77078171616935695953174701),(619,175926222913561),(620,9076766470898214682664),(621,123709823656081),(622,139103322169520),(623,32946918338680239438708780),(624,47833118318621),(629,2398355975300804952081),(630,123709353992340),(631,4685765757837211050004),(632,869298094524981408),(633,64987621964039613358063668),(634,76472970819354333479076048),(637,122112945239820544485171238),(638,391859900986597405),(642,1067476821175042208),(644,138554371768461),(651,1445724206037172275),(653,309517049491786097645614063637),(658,210015244525627),(659,139102516387973),(660,846777895284269108),(663,16040190086),(668,1261055728781828116),(672,210562315698229),(677,14429650968),(679,1022632168038130917407990292518),(682,841870561786871402707760619572),(685,1139548158973935773),(689,1396185707030372393),(696,292766964483620889),(698,139104865665236),(709,1022615549662047239505006895127),(710,1062190941012775680964485652501),(713,626473225601125891704227274776),(715,93394131737687874263891990),(716,29319919527919614054105110),(717,123708414099592),(718,3210116292387920879638),(719,1144053407936053374),(723,122060220711062),(726,123709488226454),(727,227055661408294),(729,108864805675048),(732,14093884496543492988990),(733,864775247806234688),(735,828752501658509364),(736,1013396238089224232),(737,15385147566806989971524),(739,76775866352537745550262422),(741,15369609392),(745,4612100396326712680468),(758,119688268305299409180672066),(759,572010483352567861),(761,139103322218702),(762,15385147560759206051860),(769,76775497444674020832813096),(775,554655172828296330144885407784),(777,7859141721854412103720),(778,888905331254898457229746675753),(782,17114595424),(787,7748194943147648823083879971110956),(789,14227914836),(791,15369609352),(792,76473781926588441193521193),(803,139103322153120),(805,123159664394264),(807,38388006922706995980443689),(808,6936804518167793008680),(816,8486331026406911295528),(821,8486398591398317195304),(827,15436906723),(829,120410818715796),(830,4612068869480053645341),(835,13134550211474074664996),(837,123709353599109),(845,123708011388968),(846,16711360564),(847,846789374361613980964590247961),(848,11474343244840013709353),(849,130855843930257),(850,869298092712796223),(851,127008022847528),(852,1108012517094187048),(853,14631420108),(855,1139534415010627648),(856,1031448024155627666),(857,123709689569484),(860,10957937993567776972841),(861,1148544913673560104),(862,210015244607553),(864,9335115476717939425444),(866,572025878662881333),(867,1860038328989302809),(874,108202661339683947062591529),(881,140204712927447),(882,28412966809682178847457300),(883,1135037413527748780),(888,423386198090915860),(889,1648386740299874350),(898,1040457422433624104),(899,1148544913002143784),(901,123709689569486),(902,1040455773166641329),(903,968391031631585332),(915,16644784337),(922,1040411787466358824),(926,119695093600579740726640644),(928,1135037413527888044),(929,9076816018191838306356),(944,15717068780757343856017412),(947,1387177408263987241),(949,77078282130749906077515828),(950,37782068079683264107937804),(951,1148543814162112665),(956,1002816060207582238714305232900),(957,127008022667409),(958,572013783364026409),(959,125909182316717),(967,10330568516987066195975),(968,1540282755446259737),(970,1148544913942257870),(971,1139532216055480524),(975,8449401510561984184360),(978,117111746928680),(980,140203706269886),(981,963868736682508340),(982,38387453493361539474243616),(984,170432825442329),(985,1769950938648330244),(986,19647332235236435579551764),(987,139102516387987),(988,15237379929192538488851),(989,1823994134176776196),(990,1842008532686258180),(991,7748326147773932134452),(995,11806479192864413949969),(996,3547445),(999,29319845686869884097708052),(1002,37782068178760806374227988),(1003,1148557009844699232),(1005,2988723844902211919876),(1006,38388006895683750760792096),(1009,14499618272979467206722),(1010,1387164214594281513),(1011,1585336894333091865),(1014,3449113),(1016,3514649),(1017,3547417),(1020,3416349),(1022,3514653),(1025,4683326650489069047411050351887271777408286737),(1026,3514655),(1028,130857387548838),(1032,3449129),(1033,3481897),(1035,1927609368179474524),(1036,14942340130748496445506),(1037,1783483730447679532),(1039,1819512527466643500),(1040,1842030525603495980),(1044,1176501089039917271056484411686916),(1047,1787965337157812228),(1053,3137847),(1056,3547447),(1058,208915598762076),(1059,117111746961561),(1060,13023815693936053395461),(1066,3547457),(1069,990909028358987828),(1070,139103590449316),(1076,3726634151795065528361),(1078,14610298737421724516418),(1082,8301755456944138100789),(1088,136902083592256),(1091,227053312294950),(1092,990909030103982132),(1094,1544803399852851260),(1101,846777896961876020),(1106,71939609054679744297246728),(1107,3514721),(1113,15201058422391413899296),(1114,1860056471401144342),(1119,1139534415078768788),(1120,114362497409033),(1129,4422080338314117699579800034803847),(1131,4095636594410358423596),(1134,127008693756039),(1135,391848905266298909),(1142,2150190459327278751536607739977749),(1143,1860038328989302806),(1146,12987210473002788159575),(1149,1139534415615606868),(1151,38387896273771601955659817),(1157,136354073264332),(1165,76171108312835801694470319),(1167,562997786539630624),(1173,1139533865390080096),(1185,4685936921012739637289),(1187,4686035992508765741081),(1189,69825498578969),(1194,127008022667411),(1195,1040471),(1201,1139547059999383758),(1213,563003285574426689),(1214,69824827531317),(1216,9408974511706863960236),(1220,17114456240),(1222,123709353894045),(1223,123709353992352),(1225,1148541615004549255),(1226,123709957546129),(1228,11401101217296038764597),(1242,130857387729111),(1247,391848905736101913),(1248,869295894763405364),(1249,846777894210412596),(1253,188022595969049),(1255,314474552710761668426827472944),(1294,1139528367697264668),(1302,14905446628856040898589),(1314,8302003219251382648884),(1318,4612068857384486019092),(1326,139103322153165),(1328,4612122914324849532953),(1332,175926223011869),(1333,1139511872674177076),(1336,828760199582089268),(1338,227057674985566),(1339,1540282755446382614),(1341,623979815286658157105034461236),(1343,3416421),(1346,1540284404713701401),(1350,3383639),(1351,3383607),(1353,2287634973514098982932),(1354,262474421489161483201370275844),(1355,210015244755041),(1356,3416445),(1358,8322211925),(1360,1139511871331786804),(1361,1022420481855488052),(1363,140203706269907),(1364,130857387704535),(1365,1265563178176782358),(1366,1589840493758890006),(1367,53332488675393),(1369,138003474981012),(1370,391848905736101908),(1375,3383679),(1376,3137917),(1378,1117016417478754461),(1380,117112082309172),(1381,1022418281489924148),(1384,101715093749800),(1385,46733606690841),(1386,1067469668241670228),(1388,139104798736604),(1389,140204712886460),(1390,1148557007965921332),(1391,841883854657747412419073966085),(1392,3210116313280856506393),(1393,15101313244),(1394,1013428127953821748),(1400,96725429056282854917668884),(1401,2040039),(1407,3416405),(1408,136899399237656),(1410,107599010100150317097787460),(1411,15973843089),(1412,990910129816969268),(1414,15503720512),(1416,3449173),(1418,1927609368179343420),(1419,123709354033357),(1420,101715093651496),(1421,140204713017532),(1423,1720444884831944769),(1425,15101116552),(1426,2629943),(1429,1112492474402766900),(1431,9371513496329654018113),(1432,6308091860250353609142682482032660),(1433,7268863942936511954996),(1434,15101296800),(1435,959370085729984564),(1437,1139548159443738676),(1438,1116976830227316788),(1439,139103590645948),(1440,968358592548855860),(1441,262470492037476332793191841836),(1442,8302030216658414452820),(1443,16711868600),(1444,846777895552704564),(1445,959370087072161844),(1448,1139527816062410804),(1449,136903627317300),(1451,120960709206164),(1457,4686035998008136040480),(1458,1139527817807241364),(1461,3416373),(1463,139101979771037),(1469,15369609380),(1470,117111746961555),(1471,2398355981898344538134),(1474,17114800312),(1476,1860043277261791273),(1480,1720444883154198590),(1485,11474338740137854574621),(1487,1135037963283595461),(1489,1062963875161702575),(1491,779210707002597512),(1494,118211795263540),(1495,990910129816936500),(1498,26296534932603932594405401),(1504,32945590051500394952376348),(1506,1387177409069359124),(1507,720660063086346385),(1510,1396185707835703334),(1511,1855518784765788192),(1513,4686035998005988163613),(1514,828754151395762311),(1516,2629929),(1519,139652204519508),(1523,1585320401323089985),(1525,140204712976577),(1526,1441221704109391904),(1527,1441221706257014832),(1528,140204712845519),(1529,4686022485557972975654),(1530,123709822853153),(1531,1711498158918287452),(1532,139102986281012),(1533,1720444885033271361),(1534,562985691508899862),(1536,169328817643556),(1545,391848905736077344),(1546,314474552489432276285918773270),(1547,3514711),(1548,2810167),(1551,8052809885368284702762095335383058),(1552,4219246330294658315468693994274948),(1554,1711437685778513980),(1555,93695662009124756369096708),(1559,29319919527907518889558048),(1560,423386198426787893),(1561,15385147574503101579341),(1563,4612235510912603635741),(1568,10330613578272711319569),(1569,1135037963283595468),(1570,101716705206406),(1572,37783433354935644885319712),(1574,3468379744108309430294),(1575,8117414155484147056661),(1576,7896071240446439505981),(1577,227055661408321),(1579,136349642924065),(1580,1139536614906896436),(1582,139102919041076),(1585,9298172439627897766044),(1586,1148554259522642124),(1589,1148557009710989502),(1592,114362498097287),(1593,153935990169608),(1594,2941239),(1597,15385147558010427047996),(1598,139103590695076),(1599,1013427027905290292),(1601,1121513416210718772),(1602,1261025489527685125),(1603,71947041447395284874866505534908137497),(1604,6530440170156371214358),(1607,139654620438613),(1608,17047216301),(1610,1396172513494769689),(1612,572025878662881309),(1613,529902414568618331010683641881),(1614,1720444882952634419),(1615,2287567419519688425480),(1618,257511174986999934456344789009),(1619,3210116313278843133972),(1621,139102516387892),(1624,3394583751267159580692),(1626,27808430166941764950343700),(1627,9335169517714109235360),(1628,93096623288784281955377193),(1629,1261030437799796743),(1630,38386973864499874327928857),(1631,170428664692761),(1632,136903559659584),(1634,10921215611965601529864),(1636,1139548158973976733),(1637,1396172512890789910),(1638,15369781453),(1640,3578961113414436593686),(1641,1860034479557951510),(1642,4686035995257544867872),(1648,8523538517),(1651,572025878662783005),(1653,11806353092076122742801),(1658,806214160677085222),(1660,3210012724991264759828),(1661,2398355979149968146454),(1662,968361891083747463),(1663,139103322087600),(1664,9371959420870940672028),(1665,11806353092076257116189),(1668,11806479192864883712025),(1670,1013427027301343385),(1673,292754868647698440),(1675,7822122132367738052740),(1676,9408979010356273111092),(1680,125909249073204),(1686,3468402264857574031380),(1691,1396172514904227881),(1692,15101100168),(1697,3481959),(1698,140203236532443),(1699,123709488226464),(1700,1013430327111319709),(1704,1855533629716447300),(1705,1026942225304125638),(1706,139102986395700),(1708,139101979811997),(1709,15238127624039675797529),(1711,139105000005820),(1712,609136323133138821465012076679),(1714,7859159753297231028276),(1715,1873567272162672702),(1716,120960574447668),(1717,140204511650014),(1718,1013430326977044532),(1721,15973753008),(1722,130302598029444),(1724,3210003713942310035476),(1726,136903559987286),(1729,14362534021),(1733,127008962355252),(1734,990909030104014900),(1738,1720444885033402430),(1739,127008693616775),(1740,1720444885033214017),(1742,2040023),(1743,170430141308966),(1744,1139537163924963430),(1749,842263300809064500),(1754,121508518396059),(1755,552147553871704218008820039700),(1756,16711139414),(1759,114859759342613973703311405),(1760,1612349146651205673),(1761,1585320401255964704),(1762,10330613578271906013204),(1764,1013406683718885509),(1766,1117016417075724445),(1767,8449491592452016078900),(1768,1261054627055607827),(1769,15532775520806256164884),(1770,12987070831177568526368),(1771,4685909893919564873760),(1774,170428463259667),(1777,1148554259388358860),(1780,3394583749617892139028),(1782,11806208965891655467037),(1783,12987070831176427241489),(1784,140202162692303),(1789,869299194036617249),(1791,64685353340895792359718977),(1792,1720545490481061935),(1794,25388807397082652290990086),(1795,7674638256169058181253),(1796,1787976885251268612),(1798,1878069770868924493),(1800,12987070831176964505632),(1801,14362001472),(1802,1711436584052072507),(1807,628943061604271189872566714500),(1808,28412966877236173258014740),(1810,32039854998555396720312336),(1812,127008492937426),(1816,114859759342597481028755488),(1817,3467936037169352932579636176921313463501062169),(1821,1459212464192790532),(1822,1639378441399312433),(1824,140203236393136),(1834,140203236540631),(1835,108864805675144),(1836,115465402853049207104331808),(1841,37782510824074424638218265),(1842,1288081174836748302),(1844,1148555359436914878),(1846,1396172513696170031),(1847,11437553330685716373529),(1849,13960249479),(1852,421967749342211455522532582618571519180804),(1856,76170591758968490734878868),(1861,37783433323410446352719904),(1862,14021056788617746849869),(1864,391859901187923993),(1865,118211459817607),(1871,981893583572369541),(1872,13288743047),(1873,13960265861),(1874,4686036001307006148633),(1875,1026937277233332422),(1877,31132238211055851418157078),(1879,12618036868861837647879),(1882,1148541614467260561),(1884,292760366608547862),(1885,139104999022653),(1886,421967749342159459622477478531062644752388),(1888,14093884498192760496175),(1890,1148556458747240655),(1893,2089209),(1894,29318849481636657039179805),(1906,139105000005852),(1910,1108007568553976006),(1916,3579082729299630096406),(1921,16912449632),(1924,28413151353713248545513494),(1926,129757876101284),(1929,1148557007496118429),(1930,1148557007496159389),(1932,1148557009912316094),(1936,15839535280),(1937,139654889177175),(1939,4612122917624860639254),(1940,15101313184),(1941,126035128835760413234176053),(1947,463918595878305799),(1948,12987070831176628543513),(1950,170430141308981),(1952,10330613566177009647636),(1962,123709958095008),(1966,140202833731774),(1968,1071986468787331217),(1974,1261030437330010129),(1975,4685909891720541642777),(1976,127008694263941),(1977,127008962781399),(1980,4612122915425703575617),(1983,139103322202327),(1984,16711688345),(1991,123709353599121),(1996,139653010940109),(2001,2398355985747843219478),(2002,1441187619047546897),(2004,136893492953112),(2006,4686035995257544638493),(2007,1026937276561793160),(2008,170432825565209),(2018,175928370536496),(2019,14905469169393964777511),(2021,122060220711091),(2022,572010484829167681),(2028,123709823778911),(2030,38387195238940657773453353),(2031,1139527817807241369),(2033,1387177410411536413),(2035,720660063086346375),(2036,139102986592444),(2038,833213764114645015),(2039,140202833797280),(2040,1441221704109490201),(2041,4611978786491584479254),(2046,1013428127551135879),(2047,14942245541958624911366),(2048,123709823361177),(2049,1067478470241157318),(2052,130857387614374),(2055,421967749342159461738097653846165642330116),(2057,1040449725516685447),(2058,1076486769141743812),(2061,136348636086288),(2062,140203236311206),(2063,1261061224729354257),(2066,127008694264004),(2067,1008928926910300366),(2070,1117016417478811854),(2071,1860038328989499417),(2072,7859141725703172726920),(2074,1013431426018943123),(2076,1468229559052197894),(2082,628937923005189289626902700085),(2083,127008962699471),(2085,1116972981131706408),(2086,140203236565207),(2090,423386199433420853),(2095,1108003719121936531),(2097,1135030266232430748),(2098,572025877991792678),(2099,140202833838295),(2102,567044848352715553701045698645),(2103,1135044003617046552),(2104,1040453574143418566),(2105,170430141087763),(2106,139103590383780),(2110,1013428127551398041),(2111,4686035991409253941277),(2112,139652338819167),(2113,1116978477884252253),(2114,122060220211335),(2116,123709823328401),(2117,2040019),(2120,1585320401457225760),(2129,19948751844240868136501252),(2130,136905774579814),(2132,4686035998007800348697),(2133,38386973855493776128262164),(2137,869299194304897169),(2138,124833028351989302738337814),(2147,2535563671855448907461402672087084),(2149,8523364126693675565190),(2150,8744747577974843482260),(2152,11806488217657465446417),(2153,119687567288493311217205314),(2154,170978420686877),(2155,292766964483596310),(2157,120960574496901),(2160,1540300897388216345),(2161,462816753787436183301046310123763551748100),(2165,13134550210374361653293),(2175,38387896273750158592942105),(2178,2150098845719447346883892655210500),(2179,107598235323386772274356229),(2188,19647332149671341664157713),(2196,11806353092076256960529),(2197,106390084249001693230407705),(2202,12544240884268099321933),(2205,1720444884832075841),(2206,9298185948227756982471),(2209,38388006841624610166013981),(2212,572025878663102529),(2216,906280312266797303404293373993),(2217,1711436585126035507),(2223,140204511649982),(2234,139101174472756),(2235,138552828133500),(2236,12544348973407935283220),(2244,14020088505352482988085),(2267,11363649248705133297709),(2271,15089819494548301324294),(2273,1116978479696093205),(2278,1013422629388877957),(2279,436899747228983361),(2283,9408956494008477286557),(2288,9408956494009484419229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28bc306839b15b5 0x287c08d80110006 0xf44a280af0216 0xf344df8944807b) (w 0x28bc008803d14c6 0x360c30940118006 0x24415983f704be 0x441a08ad10f1a)) (q (w 0xc2ba89e9003e 0x10cc06b825e807b 0x2fac04889890566 0xd0400f803d14ca) (w 0x15d44f4801115a2 0x255c517401f8006 0x2e6c0b2403d8006 0x2fac4b28a511996))) (q (q (w 0x7c01e8a651e2a 0x27a40018a630aea 0xfe1a08422807b 0x1462ee888d14ed) (w 0x1a65328ce712c9 0x8448188051143d 0x188c532875700d2 0xc51780110122)) (q (w 0x2604172871080a3 0x1732034c3410dea 0x68c0c684c10b0a 0x9f4006805f00c6) (w 0xb9c388845b0f42 0x10cc12f82bf05ca 0x242c075876900d2 0xac400180c50f4a)))) (q (q (q (w 0xd044c480910566 0x36008803f0812 0x178c0068f09143d 0x188c028803f12ca) (w 0x440018a2f15a2 0x3601e877113d2 0x1462ee8c1514c9 0xa3a00bc003002d)) (q (w 0x1f943b38a47004e 0x2944665883916d6 0x18e0b28a1e80bf 0x409c2e481cd12c9) (w 0x80c04d844b089e 0x1da4490915f1ad6 0x242c29985570d96 0x38472089890e22))) (q (q (w 0x255c53286f5057a 0x19340018a2f00be 0x1f942ae806280bf 0x2e24134882b189a) (w 0x18e1a58003145e 0x1b2c4b282031241 0x1c4419985330aae 0x4437a82bd1c82)) (q (w 0x1a40318a5080d3 0x34091805f002e 0x28bc0ab89e9007a 0x20ec2b1400d8006) (w 0x146c626403d9d82 0x7c531405f9a5a 0x7b40d58382803f 0x10ec52381570852))))) (q (q (q (q (w 0x27a400683bd14c6 0xc5178a650c42 0x3322031c01f0696 0x1a6306812b1566) (w 0x15d4034806312c9 0x444f48a630006 0x1b2c0728a5080c7 0x7c0318b1b17d6)) (q (w 0x27a4531843b148e 0x332a00fc00d077a 0x2a5a031c6d518ea 0xc51784290a82) (w 0x4332034ca65003e 0x2604388898901ce 0x18c52886f5057a 0x3140958a4702ae))) (q (q (w 0x44108803f145e 0x55c02f406d8006 0x1b450f855d0bba 0x1a401f86230696) (w 0xf641e283d712ca 0x27a4006801f0ee2 0x440018a2f14ae 0x1eec7e3879a801b)) (q (w 0x3ec026875f157e 0x13244258247048a 0x3b3427783ad16fe 0xd2c10283cb005e) (w 0xef4609401f882e 0x28bc2ba860d15b6 0x138448f896514c6 0xd2c0018a2f002e)))) (q (q (q (w 0x3600681f9001a 0x2a6463d8f2b08d9 0x17742e98113079a 0x1364bd8a9c807f) (w 0x3451e869b0021 0x13dc632405f93d2 0x2022034c6670cda 0x1384517406d8e02)) (q (w 0x2992057c05f0006 0x21044818d9900d2 0x34343238a631e7a 0x2bc4b282130c02) (w 0x28f40088003145e 0x166a034c05f001a 0x287c27e89650426 0x244238841500d2))) (q (q (w 0xc517805f0aa6 0x17e0068a3d0022 0x1a663289951241 0x15d2057c6e91b29) (w 0x31944ca40d78bfe 0x27a206cc21d131e 0x6ea071ca63000e 0x1ee43fe8385006e)) (q (w 0x20ac419841f151e 0x4442f48fe309fa 0x1641ec8a1f0aba 0x27a410f800714c6) (w 0x281c1a5815711be 0x440018a2f14ae 0x5c0068a3d00be 0x27a4193803783d2)))))) (q (q (q (q (q (w 0x28f4008805f043e 0x294207dc965001a 0x20ac1848a8f1996 0xdc0ab8fe30632) (w 0x5c02f8003145e 0x298c50f800d147a 0x5c07d87d700b2 0xde4b2800d147a)) (q (w 0xeec09f80611fcd 0x319428384ff01a2 0x42244ca87d718c6 0x2484046821d01b2) (w 0x5c0088553006e 0x3ca201bc00d147a 0x17e109900123c2 0x3451e8017006e))) (q (q (w 0x3e044f2400d8022 0x3e044a440119282 0x3e044ed401793da 0xeac49c4037926e) (w 0x1060208a3080c3 0x6cc0d090a302e5 0xf3424d8a950bc2 0x20aa068c20b1e4e)) (q (w 0x46dc13786f30546 0x1f8c5a1882f11a2 0x366338834b21a6 0x46dc47b88411cf1) (w 0x178436685972312 0xc66040fb8696 0x1d411d410d801a 0x1f44675900f09f6)))) (q (q (q (w 0x1ecc4268839101e 0x3cdc134803f0f76 0x29841e6855d0696 0x288a01fc11301fe) (w 0x11c4ee40759d96 0x1b14023c00d0006 0x446001800d0082 0x23f42218bf517f5)) (q (w 0x3c11885cf109a 0x28943a5872d082e 0x1041e687570222 0xc5098047001a) (w 0x1d4a007c00d1b72 0x10e40068047873e 0x3e0b3800f021a 0x3e0078ad30219))) (q (q (w 0x23ba086c14f1525 0x188454684b30d3e 0x254c1de855a8223 0x44e1a58dc506c6) (w 0x3cc0818b6512a5 0x4443f4882b0226 0x1ca43968fed13da 0x278c3a587531d96)) (q (w 0x2744ef89eb13b6 0x446006800f15e6 0x27b41de80f308a5 0x1ca439687870b12) (w 0x1d2c2ff83991d96 0x44401186af0ea6 0x37ea088c00d001e 0x44e67c8d790816))))) (q (q (q (q (w 0x2744ef80550ea5 0x156088800d0f1a 0x3402a809d1101 0x46e04e800c80ab) (w 0x1e72091c59b0985 0x18d42148fb11076 0x31458b8c430dd2 0x1cb44f687570aa6)) (q (w 0x46c4ed874b1d96 0x3c088877100aa 0x102c5494055801a 0xef4231845b03ca) (w 0xe640a4810b0226 0x42e007800d0682 0x34007897d1101 0xd2202ac0550216))) (q (q (w 0xd8c0b783bd0ab6 0x2d944ae410b82ce 0x42e08580f30206 0x1cb40858947091d) (w 0x124450a874b0e52 0x2dac3f88c171206 0x39bc41c883f1082 0x53c1a58055001a)) (q (w 0xef4789410b801e 0x10545bf8bb512c2 0x294c6d08a550416 0x345798003146e) (w 0x1aaa088c00f029e 0xb3c52d87690996 0x75c78c87a70df6 0x185c30c861f0f52)))) (q (q (q (w 0x1b94205840d0826 0x34232820b021a 0x31f2089c00f029e 0x2a08dcee50e62) (w 0x18345b2878701e6 0x1ca43968cd112d2 0x299c520820b0e96 0x34007814f0696)) (q (w 0x2e00680551d96 0x2bc430b90911685 0x214c4558c6b0202 0x10342098b6b151a) (w 0x1fc43f984970816 0x44c08687eb0fd2 0x3c0a784651e82 0x406006873f0416))) (q (q (w 0xbdc41480c302e5 0xf241df8c310096 0x15c416281150fd2 0x3dc0de841518a6) (w 0x288c1058101020e 0x2c5108a1b142a 0x53c1a580550222 0x362005c00f0216)) (q (w 0x39c07d85990a1a 0x104c2c480d10b9e 0x41c07b8a4b0e5a 0x2ff4793896901e6) (w 0x14c062874b1fe6 0x297c520820b06b6 0x2bcc232805514aa 0x3b2c006800f029e))))))) (q (q (q (q (q (q (w 0x22c50a404b801a 0x15400587710096 0x97c077400b8216 0x24c15d832f04e2) (w 0x149c3db832d097a 0x8c441c404b818a 0xf34737875700a7 0x2b8c0f28db68117)) (q (w 0x22fc1de80f3166a 0x17fc394872d0f0e 0x34011800f0e96 0x30c7658bde8187) (w 0x3c0a7800b001a 0x40c68085888187 0x1cb40458ab501e6 0x34007874b1d96))) (q (q (w 0x1d2045c055079a 0x154007814f052e 0x2c061808b001a 0x251c5a2895881a3) (w 0x3440f281fd0cda 0x154061808b0aa6 0x154748800b001e 0xc840400b801e)) (q (w 0x3404e8046801f 0x2e0058167008f 0x1aaa02ac0c51495 0x1abc495408b8aa2) (w 0x381460040c38002 0xe8a068c34b06c6 0x18347f440d982ae 0x4ac52983bd16ca)))) (q (q (q (w 0x24fc06586c50bde 0x32e005800d15e6 0x3be006800b1f51 0xc005862300c1) (w 0x3ee062893c81ef 0x12c4934101821e 0x25243a5801f0e52 0x34232810f1282)) (q (w 0x1840778f230016 0x3400581010006 0x240c3e480d08097 0xe8c5fd815302b2) (w 0x25044a480fb003e 0xc005806108ca 0x3bc006810f079a 0x276a00fc0f70096))) (q (q (w 0x27400f8a2301b2 0xc0058061001a 0x7200fc00d1d96 0x1d2c07287291d76) (w 0x101c00b906f0b76 0x12e005800d013a 0x3457980cb14a9 0x1e1c306895e8197)) (q (w 0xbc06883bd1abe 0x2a3c3aa8b6b1096 0x126c5f981531072 0x3f7420b83a3179a) (w 0x2c030834b00aa 0xbe00f82690006 0x7421e860d01a9 0x34633c8943022e))))) (q (q (q (q (w 0x1b5442682051bd9 0x18545b5840d12d2 0x32e431890451fbe 0x3443a587290e5a) (w 0x12c065802f0d6a 0x7c0078047001a 0x2c00180611e46 0x24c43278948801f)) (q (w 0x2c0068af3127e 0x18c0378e08805f 0xa4c1e2811f0656 0x90435a80e505ae) (w 0x250c35c803d003a 0x101c00b85bb04d2 0x2c03084650022 0x3404e802f0006))) (q (q (w 0x2bcc0528a548023 0x82017c00d003b 0x8b41d788b9101e 0x90435a87e506c2) (w 0x9a43278a5f00aa 0x18400883cd005e 0x3c3b8800b0006 0x3e0068ecb003e)) (q (w 0x2b5448a86e9160d 0x240c31890d10f36 0x2a3c42087551096 0x193c5e68bf31442) (w 0x1845118621082e 0x2c134834b0006 0x3b2c0068af31432 0x27400f800f13b6)))) (q (q (q (w 0x79419b400f801a 0x164c45f8b3501e6 0x359a008c00b0bfe 0xf343ab86e90462) (w 0x2c5c008848f1886 0x154c20b87290e5a 0x24c44a4874b018a 0x274005864b021e)) (q (w 0x22fa008c003001a 0x11c32381812116 0x2c325848f0ea6 0x7e008800d0006) (w 0x340308957002d 0x14a010c0030016 0x1d2c3ab8bcd0e5a 0xf341a5800d00aa))) (q (q (w 0x443b8802f04d2 0x7c01083cd10d2 0x2c00780610022 0x460068ecb0006) (w 0x1d5c2e78fd917e5 0x7e1a584170052 0x9a4247855300ea 0xdc49b810f02be)) (q (w 0x3c32580111432 0xc005800d15e6 0x2c4423b80bc801f 0x12541b588f10b66) (w 0x17741c481d3184a 0xf344a084650c96 0x2a74006809d1262 0xc0058061001e)))))) (q (q (q (q (q (w 0x3fc79b82488023 0x2f14600834b139e 0x157423280111332 0x24c41e68af3127e) (w 0x3c54e800d013a 0x2c04001800b00c2 0x46023800d0016 0x2bfc2f6913510d9)) (q (w 0x18b431988390592 0x3cdc82a8f3d156a 0x24fc2ae84650696 0x24c41e6894115e6) (w 0x3c54e800d013a 0x44001800b00c2 0x3b2c4be80168023 0xc0058061001a))) (q (q (w 0x43c0064017801e 0x401740218022 0xc0058061001e 0xa452f803e805f) (w 0x842e98465005e 0x2c0308a9d0bba 0x5c765800f0006 0x1840088313001a)) (q (w 0x72010c0030016 0x2c030800f0002 0x34008810f0006 0x84c43a401d802e) (w 0x157454e867d12d2 0xc0058061001e 0xa60088021002e 0x154c0148269003d)))) (q (q (q (w 0x1840078a9d003a 0x8408780030016 0x3b2c00b800d0022 0x18e43554003801a) (w 0x362ff80a68017 0x1e5a007c54d0d65 0x173c5ab40118c12 0x5e0b7865501e6)) (q (w 0x9200ec3410e2d 0x3145718ec50be2 0x18bc31e800a803f 0x24a005c08f085a) (w 0x12f469c8d970912 0xd0c5be82228043 0x8476286ab00b2 0x3146a283690612))) (q (q (w 0x19042188d6a8043 0x19b2012c7950a86 0x84c7bf8d470e16 0x255404940298c0e) (w 0x3dc413d402f810e 0x26d4249402f805e 0x171c7cc852b08c2 0x140ae8449059a)) (q (w 0xba01bc4a70e92 0x33c073402f91ba 0xf6050833d03a2 0x404c256905f0125) (w 0xc5a9403f8e92 0x235c42a841a808f 0x14341e783c11156 0x4461787ad0caa))))) (q (q (q (q (w 0x1d0a025c2050b9e 0x94408d40538006 0xfac14540558006 0xf4c0e140638006) (w 0x21e547854e80df 0x2860a2812506f1 0x282052d0d5197d 0x334c5e740a18006)) (q (w 0x32e27484de817b 0x33e3b984e909a1 0xc7658b531291 0xc3008d8c81a3) (w 0x36654790b481ab 0x39647a85af1141 0x3be0018b191289 0x1984750822717a9))) (q (q (w 0x1c14048866b02fe 0x3de00183df04a2 0x21604980850cc1 0x2514326843901ed) (w 0x24a07bc06101de 0x19d44aa8d21006e 0x33d41bd40fb8006 0x11449040ff8006)) (q (w 0x3fc12c83b30636 0x295c1de83c307a2 0x31450f85dd04d2 0xc64c89650252) (w 0x1140fc8cd4808b 0x294450f8a650bba 0x193423280c501f6 0x11600180f7034e)))) (q (q (q (w 0x5842d58b4107b5 0x1cac39b848b0766 0xc63e8b7b10ba 0x2f343148c9c81ff) (w 0x43444258a8f157e 0x105c18d81019242 0xc07f82590766 0x15cc03887be8207)) (q (w 0x18bc26183db0582 0xc36b808d0aae 0xdc41b683b30202 0x294413480ff04b2) (w 0x299420b864d01f6 0x11607b80450006 0x122c19382770989 0x5041d9817d19f6))) (q (q (w 0x44a45ec828c80e3 0x19c0468921064e 0x2dec31784830472 0x105403880c10db2) (w 0x1c7c443407183f2 0x10545348c371096 0x9a4038410187a6 0x3dc022830d14a2)) (q (w 0x5742d540458006 0x130a038c09307b6 0x122c1d9410787b6 0xc5bd8dcf0182) (w 0x11540df87be8217 0x63466682870e6e 0x9641d983f50182 0x4044b281290216)))))))) (q (q (q (q (q (q (q (w 0xc8268a5104d2 0x3048a48a648183 0x3060628a1f0bba 0x9a453281290205) (w 0x193400480fb14a2 0x14a41ed41038006 0x2342ab83bd0986 0x19343148227075a)) (q (w 0x40c00181e50872 0x96452883f504d2 0x2407f8a6501f6 0xc32680c1034e) (w 0x251451780f7008a 0x24e402d89dc808b 0x16c4f440c18006 0xc02280f7928a))) (q (q (w 0x3140268a1e808b 0x11600180f7008a 0x195432d861b0195 0x270c04940cb9cb2) (w 0x3de00183f11692 0x298c36b83ff0d81 0x31450f85cf0bba 0x155207dc00304a2)) (q (w 0xc57f8a9917ee 0x33429b828281ff 0x2fb4895913b1c02 0x213441c88a311fa) (w 0x1f746eb862501fe 0x105c1de83c307a2 0x1d5c128820b19aa 0x2a8c83640cd8006)))) (q (q (q (w 0xfc41c5810386fa 0x287c3ab80cd13d2 0x3ec1288a57018a 0x9bc67d410b8006) (w 0x37a426682b7237e 0x51c20a8dc317fa 0x82c32a912b0a22 0x287c52b8def021b)) (q (w 0x294407d80c50416 0xc0858a650156 0x13942e18838821f 0x9840868cbf09d2) (w 0x248480d83430f3e 0x295c0558a51021e 0x44ac0858a6501f6 0x43e00180c5143e))) (q (q (w 0x39b475e80f922f1 0x294407f871f0e3a 0x19e401380ab077a 0x385457f825114ae) (w 0xc0628a1f1532 0x21544208a991c62 0x43c45588a31092 0x31450f80fb0416)) (q (w 0x3da013c10b14ca 0xd041c582b30102 0x299207bc00304a2 0x28bc004c00907c6) (w 0x27a40138a9d14c6 0x31450f80fb01ee 0x1b5c20740278006 0x287c2e785dd14c6))))) (q (q (q (q (w 0x1dca07dc003018a 0x22ac47b89030196 0x1d5c66a83d1190e 0xc08140cb8416) (w 0xa940398d1281ff 0x40e022820b14ca 0x389457f8a991d19 0x82c65f8dc31072)) (q (w 0x1444081810ba256 0xa94105912b0caa 0x295c07d80cb14ca 0x9c33c80c5143e) (w 0xbe2081c465008a 0x32ec3bc8e151c62 0x212442a87f31532 0x43e10588ab1146))) (q (q (w 0x295c0628a1f0206 0x114232802701f6 0x28bc00180088207 0x3ec0818a9d14c6) (w 0x2602280c5143e 0x173c2ee8b3f14c5 0x205a07dc0c5143e 0x42ac2138bc10b1a)) (q (w 0x295c0a790a900a2 0x14600187570f1a 0x27a41f880fb0fcd 0x13541a641038006) (w 0x185c3118533145e 0x31450f86551c22 0x3ec0818a6503e6 0xc53189e907e2)))) (q (q (q (w 0x30cc69b8a508207 0x16e437484df096a 0xb741ee8b911b2a 0x1dcc3bb8a2f0d96) (w 0x295c33c875700a2 0x27a41f880fb0352 0x21040628a1f14c6 0x2afc4518a991156)) (q (w 0x9c00481031142 0x1460018465008a 0x407c64a86a51241 0xc1f8904d14a2) (w 0x53c2ae8ef88223 0x299408881f3145e 0x22ac42087f300a2 0x9c0628a1f0206))) (q (q (w 0xfc407d804508ca 0x9e001800913d2 0x14600183f10875 0x1fbc5bd88131989) (w 0xd34039901f1bc6 0xc641a2833b1242 0x1440134073854a 0xf8a004c00913d2)) (q (w 0x9e0628a1f0bbe 0xb540a1801b1d79 0x5d45288413081a 0x41346818d0902de) (w 0x28bc42688390fd6 0xff42fa876d149a 0x287c0188a6307a6 0xc0ff8a57018a)))))) (q (q (q (q (q (w 0xf52013c02714ca 0x95c53140518006 0x119401389e900a2 0x59c00491c312ca) (w 0x1460628a1f008a 0xe2c25b83fb085d 0xc12880ab0682 0x1f3c299802c81f7)) (q (w 0x1672016c14700e6 0x3ec0168a2f029e 0x9c4f481ff0bbe 0x244b281672386) (w 0x1445328465008a 0xa02004c0c5143e 0x24da013c16f047e 0x116001802d8d3a))) (q (q (w 0x11454e8d9d00c1 0xb2028c009018a 0x1a72016c003018a 0x3f344a440738006) (w 0x2e1403080731262 0xc0048359168e 0xc34e800881f7 0x2a6420d80ce8207)) (q (w 0x2d8c48188fd10aa 0x1d5c2ee81f9152e 0x27c33c83d10786 0xb42ee864d01a2) (w 0x18204fc09d1262 0x40c498809f239e 0xb42ee809d01f6 0x167a028c0510012)))) (q (q (q (w 0x3674018804101d2 0x31431589db1442 0x102018c003013a 0x240188a9d1b3a) (w 0xfa41ba403180a2 0x326c511409f8006 0x3141ac8b85168e 0x3143158ea50006)) (q (w 0x33e06289db00ea 0x17747b78a2b0199 0x540a28092819b 0x3cc21583790112) (w 0x15744b48cb5013e 0x334519814f07fa 0x9441ac8b85168e 0x82c04e80cf0bba))) (q (q (w 0x2b0435e40158006 0x2262ee80cb108a 0x51c20a84eb0215 0x43c6ea912b0a22) (w 0x2954134820b0bba 0x540448af314be 0x3b2c33c809d019e 0xef42c68b14802b)) (q (w 0x18840a780ff1a5a 0x2d1c4f689dd0eae 0x17741288359170a 0x27b2044c00313ca) (w 0x2241348ecb00ba 0x2bcc00a89e3019e 0x240288465013a 0x2a7402040098062))))) (q (q (q (q (w 0x3140168a1e802b 0xc60018378805b 0xe3a028c00306ed 0xc1f7405d8006) (w 0x32e001837a8113 0x4da066c00306f9 0xc08e40cf8006 0x3a6001812481a3)) (q (w 0xdba07dc0030259 0xc09c40ff8006 0x42e00181448207 0xfaa087c00306a9) (w 0xc12c41118006 0x45600191748227 0x222208bc00307fd 0xc59e411b8006))) (q (q (w 0x47e001814a823b 0x2702092c0030369 0xc53541278006 0x4b60018a708257) (w 0x75209bc00314f5 0xc56541398006 0x4f600187aa8277 0xf8209fc0030ed5)) (q (w 0xc56441438006 0x52e0018adc828b 0xaa08cc0030231 0xc100402b8006) (w 0x54e001829e829b 0x2c220aac0031135 0xc59941598006 0x5860018b3a82bf)))) (q (q (q (w 0x2eb20b2c0031681 0xc5d741698006 0x5f60018bf882f7 0x31620bfc00305e5) (w 0xc62e41818006 0x61e0018c828307 0x1d820c5c0031955 0xc237418f8006)) (q (w 0x6860018d18833f 0x2d220d1c0031655 0xc55041ab8006 0x6d60018d548367) (w 0x2b92058c0030161 0xc6b241bd8006 0x70e0018d68837f 0x2d2a0e4c00305bd))) (q (q (w 0xc0cc41cb8006 0x73600182c68333 0x4ba0e8c0030969 0xc279412f8006) (w 0x69e00181a683a7 0x2cda0eac00306c9 0xc63f41d78006 0x78e0018d8a83b7)) (q (w 0x35b20f4c00316a1 0xc09041ed8006 0x7de00183948243 0x4c2094c0030251) (w 0xc42d41318006 0x80e00183f08403 0x2912099c0030265 0xc6d542118006))))))) (q (q (q (q (q (q (w 0x87e00183228437 0x942115c00306b1 0xc02d422d8006 0x8c60018b1880b7) (w 0x14a2119c0030715 0xc12742358006 0x8ee001824a8473 0xfca11fc0030b7d)) (q (w 0xc32842418006 0x91e00183b8848b 0xfea124c0030b81 0xc0ce424b8006) (w 0x9360018404833b 0x1172127c0030899 0xc22242518006 0x96e001870e84b3))) (q (q (w 0x28a001c0030155 0xc2c08580d10332 0x8bc1cb86b100c6 0x6660238a3d0157) (w 0x11c10e8559196d 0x2a740cc83aa843b 0x6660d38009005a 0x3140cc854b03b9)) (q (w 0xe7451e4199834e 0x1f43358b230c96 0x24118823f010a 0x1d4a03ec22d0d32) (w 0x1f44a281dd8456 0x192c0238a3c80fb 0x29d4425423f8012 0x24843328fa50c2e)))) (q (q (q (w 0x344109831b206a 0x27a420b815b0b5a 0x2f1c490425f80b6 0x110466a832703ca) (w 0x97c4b285e907a6 0x3440ad89e914ca 0x16c3b785530d62 0x17a4037425f808e)) (q (w 0x184134906484c7 0xc9c2e5806884cf 0xf4c0f5843f0632 0x2a3c425805f12ca) (w 0x1cc53284151b3e 0x21e134808680d3 0x184134826700d1 0x66403e823f04be))) (q (q (w 0x1cc4f44069805a 0x152c034c05b00d2 0x25248328930847f 0x9a43a98ecb00ba) (w 0x1a411f8939128a 0x28f2034c19900fa 0x1a40048a3715e6 0x2ae05581a680fb)) (q (w 0x78c0e886f90145 0x664055893e8333 0x2a7436b820900c6 0xecc6b040ab834e) (w 0x10420ccc7490126 0x411c10981131a92 0x5942b983b68227 0x4a408981990216))))) (q (q (q (q (w 0x299413189650426 0x27a433a8749004a 0x16c3b88d9d14a2 0x29440128c8e8227) (w 0x2ac089806100e6 0xb603e8069005a 0xb449f8af31289 0x264613402d80d2)) (q (w 0x3fc45928c9480d3 0x133418b807d882e 0x17942eb86ed0dd6 0x246ce8a3c8133) (w 0x59c1988d128157 0x327c047836a8227 0xacc155806704c2 0x27c520842b082e))) (q (q (w 0x59c116822b170a 0x395c48c4199829e 0x15ec7b6806708ee 0x3e423585e50226) (w 0x126c57f87f10212 0x20fc5988495092e 0x10541c38ae11072 0xff44ae819904d2)) (q (w 0x28dc51c84650cf2 0x28542ae814f15e6 0x28940d680c50012 0x285451e80ab002a) (w 0x2ae0168009018a 0x15447d85430499 0x87a089c0c51442 0x15483a85f30a86)))) (q (q (q (w 0x2ac6ce8a63045a 0x484825810680ab 0x2bc38941078266 0x312442586cb157e) (w 0x32c21583bd0886 0x248410381070436 0x154c5bd800b0422 0x36743ab822d02ce)) (q (w 0x2ac0168055082e 0x25941c6907e8017 0x31450f800b015f 0x1546ce802d02ce) (w 0xe342f48cb08017 0x29941c889652386 0x59c062800b143e 0x1540558d9d005a))) (q (q (w 0x1b6402982368017 0x1d243548f0d0146 0x294433a81e3208e 0x210464a4053845a) (w 0x4ac18580a280ab 0x298c0318397045e 0x59c21c8d9d074e 0x4ae099809280c7)) (q (w 0x24847498dc90125 0xef418c83270356 0x51c0f8807d1d56 0x10e46ce83a7082e) (w 0x287c057855302ce 0x36740058063018a 0x1f601681670156 0x367403e8f7314a1)))))) (q (q (q (q (q (w 0x1ac882407d8156 0x10fc00d8197032a 0x212c0dd81b702d6 0x20fc54787f90fe2) (w 0x51c20a8c951072 0x470c1c685cf07a6 0xe445718a5112ca 0x31450f81671ee6)) (q (w 0x4ce31f8d9d14ae 0x6560b38c571a25 0x18c03e813314c9 0x2ac2328d9d0016) (w 0xc64755400b805a 0x18ac03a822f082e 0x53c00081fd0226 0x6041048a1d0aea))) (q (q (w 0x71a000c0c522ee 0x18e3c680c50522 0x1f650f8ce1145d 0x18e055800b00c5) (w 0x3ca438b81e51911 0x2fec6ca86170dd2 0x53c1c388411206 0x105c3158a1304d2)) (q (w 0x31403e41138aa6 0x154481407d8016 0x245a02ac41717f6 0x3ca410b81472232) (w 0x9a420b80550c2e 0x31448a1895a80ab 0x338421c81f100aa 0x1546708a2880ab)))) (q (q (q (w 0x314089807d15e6 0xb4055800b0002 0x2b7c417405580c6 0xd446df881b11da) (w 0x21046ee83830e3e 0x23ac3f4887f112a 0x53c8178a771096 0x18e137826d0aba)) (q (w 0x3e8c59883d111d9 0x1f60a78bfd0706 0x9b447690c71969 0x4243688a948227) (w 0xf443da8c49017a 0x53c31686330226 0x1f438f83530aba 0x53c5fe841500c6))) (q (q (w 0x35cc10d809480c7 0x33ec598831901e6 0x53c33c8063070e 0x29444b28c57082a) (w 0x299400183fd0672 0xa4450f8a57145e 0x40b380c50aa6 0x23042bd4003845a)) (q (w 0x3e441785ed032a 0x20e45988aff0212 0xe1c24a84970936 0x94528841515c2) (w 0x29940a7855d054a 0x19e450f8a57145e 0x154c0018001018a 0x42407c90e280c7))))) (q (q (q (q (w 0x20e459884bb15fe 0xe1c24a84970936 0x10542ae814f15c2 0x3b2c8528a5f04d2) (w 0x18c3a58db900ea 0x406286790aa6 0x119400580550006 0xaaa000c0ab005a)) (q (w 0xd0400e84b7061e 0x1a642a980038466 0x411689e900a6 0x48a005c0ab1b3a) (w 0x5ac49080670442 0x25948e181e703de 0x1ec441f87f1091a 0x154c5288269028e))) (q (q (w 0x31450f81671ee6 0xb400089e91b3a 0x2e00580ab1b3a 0xd34029c33b0efd) (w 0x27a40058a650c7e 0x2e00080ab1b3a 0x27742ae877d0521 0x15606289db13d2)) (q (w 0x19c2f481e702d9 0xacc4b291c30aba 0x3dc5178a1f02ae 0x8b414882330682) (w 0x314003917702ce 0x28bc24c8a1e80c7 0x18c13480c5013a 0x2ac000800b00aa)))) (q (q (q (w 0x2c344f14055805a 0x1ba42ac86a280fb 0x24047b6879d1242 0x43848178c170fd2) (w 0x15740a784290c6a 0x1c8bb8757145e 0x18c04e80c50c56 0x4005805500fa)) (q (w 0x27a202ac02d0156 0x1b1c3f440959102 0x3d5449086171eda 0x80c10c8ac52166) (w 0x79c01340bd829e 0x2f44b291c30bd2 0x3d7450f814f02ce 0x27453280530136))) (q (q (w 0x2ac04a806304d2 0x384c0619177005a 0x2c004800100aa 0x945324009818a) (w 0x2403e809d14a2 0x6055800100aa 0x24c2004c10f0145 0x2942005c9450392)) (q (w 0x15d2012c9e30392 0x28ba013d177002a 0x125c653402d87ca 0x157454e88ed0226) (w 0x470c3ea4053829e 0x1574013816712ca 0x162c4254055945e 0x34c2a3808a80c7))))))))) (q (q (q (q (q (q (q (q (w 0x2cc15d88d280fb 0x1fc032822704f2 0x9740eb406599fa 0x5946da82bf076a) (w 0x19203fc00102f6 0x24c0ae84af0a5a 0x4c40b4853f00fe 0x1962fb801104b6)) (q (w 0x194118407f82f6 0x42032c69902f6 0x1fe03f817b012e 0x69c045d14913d1) (w 0x5ec2e7860d012f 0x105402589648157 0x1d2477686170462 0x29440bd8011095a))) (q (q (w 0x2ac04b806513d2 0x12e4a2817b0b9e 0x69c0bd85cf0115 0x1c541ab822680cb) (w 0x4443c081910a42 0x12b40e9812f20e2 0x1fc809803f0dee 0x5ec0328fdf0022)) (q (w 0x12c4a2856b0262 0x12e1a386aa807f 0x287c51e803f00c1 0x22d43f48016807f) (w 0x105c0a38629155a 0x27a45178a1f0416 0x97200bca3d007e 0x40c049403f82aa)))) (q (q (q (w 0x8c4307406581d2 0x3ec1ed8fae80ff 0x4048818d01a2 0x43c01f809e8117) (w 0x1c3405a403f8002 0x8e404282b30276 0x5740ad83b301f6 0x21611880910116)) (q (w 0x50c41c8a7f21d5 0x9a437683ad179a 0x432c39c80ca8117 0x255401b8aa9050e) (w 0x1ba438d808b14a2 0x2b42928b1f193a 0x105c5238a570f1a 0x4a40d48a3d0c52))) (q (q (w 0x50418d40378002 0x106c19089210752 0x240c42a8bef21a2 0x295c0d38117006e) (w 0x251409481a9147a 0xc6c00c83b2806f 0x106c192892100d2 0x21544208a9921a2)) (q (w 0x2a5c745890311fa 0x4a401b87570bba 0x105c51e8a5708ca 0x15dc4a28085148e) (w 0x38f434140198002 0x11e4467865717de 0x208453f88a71096 0x20e441f8a8f1032))))) (q (q (q (q (w 0xeb45e68a2d079e 0x18a413486ed0dd6 0x33ea01bc5df04c6 0x3ebc19381890282) (w 0x2484113828705f6 0x29443bd8955094e 0x3274374871b006e 0x2e440568525163e)) (q (w 0x105c5238a5708ca 0x28f43148577010a 0x441a01bc00112ca 0x1dec0348a510ce2) (w 0x37b41e089211036 0x29fc22190d10836 0x240c47e88551082 0x119400c8965006e))) (q (q (w 0x28f420b8a4714ae 0x42bb8945010a 0x212c0a088b48033 0x18a401a90d10b8e) (w 0x1d243bd84a71242 0x21400c86b514a2 0x7e43c68a470aee 0x5c0008a3d128a)) (q (w 0xd60cd8e648033 0x196422380c902e5 0x22d4556884b0fd2 0x1e6a01bc20b082e) (w 0x38942898515006a 0x105c0a3894b006e 0x11942ed862914ae 0xf8c20b820b1bae)))) (q (q (q (w 0x229c0824035947a 0x213c4298aff0fda 0xd400c4037909a 0x5e51789e9002e) (w 0x91a00cc23304a9 0x33201ac1150682 0x9c400c40698472 0x40c034408b8102)) (q (w 0x62034c1cb0126 0x4aa00cc08104ea 0x14fc1bf40978242 0xacc16086ab0472) (w 0x12f41a08d590306 0x27e00082330366 0x173c2ee8159143d 0x7cc31484290fba))) (q (q (w 0x298c51e805b128a 0x22c70f84be8157 0x1404084a90032 0x95a00cc0010682) (w 0x28bc51e8a630156 0x62c04f408b802e 0x27e0458017145e 0x18242fb854711a5)) (q (w 0x35d403e40ab8022 0x5843c583110eca 0x1403c80ab063a 0x8cc08a80691922) (w 0x287a034c0350682 0x8943148069197a 0x1e3401a81d50816 0x8cc02d8945147a)))))) (q (q (q (q (q (w 0x27c00b808b12ca 0x8e429781fa806b 0xcfc38b80190e32 0xd04119808f0aae) (w 0x251401580348033 0x400b805b147a 0x1d4201acd9d002f 0x13241de80698346)) (q (w 0x1043ab820b0456 0x18a41d58939082e 0x5c0208dff019e 0x2f4a03cc03513ba) (w 0xeac4ad837318a2 0x1e401a89dd0082 0x36745124041802e 0x5c04e8041002e))) (q (q (w 0x12543508386802f 0x9a42d485a50282 0xeac01589388083 0x401a8a25002e) (w 0x3ac2528092802f 0x436c238811b0386 0x44f435540358f4a 0x28c08781be80f3)) (q (w 0x1f6139819d0272 0x9cc0ce80090299 0xac40e184bc8013 0x5a045c0b1065e) (w 0xaec12e401792ae 0x31c410f82ad0196 0x124251853f013f 0x1cbc2c481450022)))) (q (q (q (w 0x12a055c0010e5a 0x163c39b856d0902 0x3a8c04f404b8236 0x128c1a3853f0e72) (w 0x2ac02580110092 0x4b412e40118002 0x1a60fb8068813f 0x1cb4173814504b9)) (q (w 0x7dc3a8818700d2 0x2b8a034c0010262 0x4006855309ea 0x18f42f981b4801b) (w 0x3626e800d0856 0x45138d9d148d 0x3ff404940ab92ae 0x100c12282350d56))) (q (q (w 0x2e8a056cf7f0462 0x4e42f987810a86 0x2d61d9818c8167 0x2cc0538cff05b1) (w 0x36740568139065e 0x3a7c01d8030815b 0x3f2c1d9817702f2 0x17cc06f846720fa)) (q (w 0x154c65b8f7f014e 0x12548e6403b808e 0x212c0388287010e 0x69421f873302ca) (w 0x6d41de878315b2 0xb6432e84030dba 0xbc65b8a510076 0xc9c7bf80290aa6))))) (q (q (q (q (w 0x7d4023821d1242 0x5c023821d1242 0xbc5284029882e 0x2b402380290d6a) (w 0xa60558017034e 0x5ec4b285cf00dd 0x3732017c017037a 0x98c4b28213008e)) (q (w 0x5c023802f143e 0xa6030854b0052 0x91a00ec5530039 0x27a2017c0891922) (w 0x304005805b008e 0x13c4180400b8052 0xd0411982190406 0xee03281e08053))) (q (q (w 0x36326800d1e05 0x45c5b782d915c5 0x345c2d340478c0e 0x844160805102aa) (w 0x3dfc01c840305b2 0x19347818d9d008e 0x4e419a84dc80df 0x32dc023822300de)) (q (w 0x1c6ce8553074e 0x3400b864d1e06 0x824005801702ce 0x1e00b864d1e06) (w 0x6e41de8193039d 0x1b2c28486171892 0x133c302860315c6 0x1d5c3b8878d0382)))) (q (q (q (w 0x400b85530072 0x136408f80ec801b 0x4094353904b1d4e 0x1d247b884a702e2) (w 0x42a981070072 0x1dcc3668626808f 0x315c0a3800c80df 0x11c2a98107082e)) (q (w 0x59c01c8a1f015e 0x240c0374071802e 0x20e442080991532 0x11943ab8c9511fe) (w 0x4214183406f882e 0x5aa044ce29059a 0xef43f48193189e 0x185c26488b50372))) (q (q (w 0x354c03380890a06 0x129c0b890250926 0x2ff40378a511ee2 0x1d5c62b81471d16) (w 0x2bc20b855314ae 0x59c00b8039143e 0x200a038c00100e2 0x129c30b8a5102c6)) (q (w 0x400c57184e3092a 0x1ba449087410dce 0x7400c802f1e42 0x11943b8878d0682) (w 0x25942f4855314ae 0x10a401c8a1f091a 0x3d8200ec001002e 0x1ba449082210a0a))))))) (q (q (q (q (q (q (w 0x350c3f88dc103de 0x154c64a883d107e 0xe450f848d2386 0x200a04cc14702ce) (w 0x5ac30b89210fda 0x224053c4e309b6 0x5c47538d5300ce 0x2640128f71094e)) (q (w 0x79c0a38429003a 0x12344b291c30bd2 0x154c50f807113d2 0x11940b380170072) (w 0x1da00ec00114ae 0x17ac2ec86cf05fa 0x312405290ff0992 0x2c00e800680e3))) (q (q (w 0x3200ecd9d0156 0x10a42a98047020e 0x59c62b8017028e 0x135c1448cbe801b) (w 0x22d4481884b1082 0x5c4044861717f6 0x3435a8a511ee2 0x1c0b380ab002e)) (q (w 0x27a40058147003a 0x1c2006c017091a 0x1d5c1e98fad17fa 0x11e214814703ce) (w 0x185c69c8dd31005 0x248433184e30a02 0x1d0437391c30bd2 0x154c7908a1f0032)))) (q (q (q (w 0x1dc40b3878d0072 0x25940f38a0714ae 0xbc0008341002e 0x10a40a3878d0682) (w 0x281c4b2804713d2 0x17a4053401994ae 0x354c03380892386 0x5c48128a1f0926)) (q (w 0xe42a98f71094e 0x27a400c86b5004a 0x5c0a38429008e 0x79c5038a5702ce) (w 0x2c006800112ca 0x367400e80ab000e 0x341488a2e801b 0x3e3c48b4019802e))) (q (q (w 0x3aac03783271426 0x7c45fe80191d16 0x1d5c00580ab002e 0x340168a2b000e) (w 0xfc21b40198852 0xa40e684f1024e 0x277402e82190406 0x2c3c681470032)) (q (w 0x660068017145e 0x2ac00380471981 0x2c5178a2b13e6 0x1e006801912b6) (w 0xb400386b50521 0x2ac00b800d145e 0x35c2a98034800f 0x1e4ab80068017))))) (q (q (q (q (w 0x2041118d750629 0x2cd47908717000a 0x62c19785530076 0x8cc06b85750162) (w 0xec138808a800b 0x11f4343400d8162 0x21843dd82430526 0x2da00bc821103e)) (q (w 0x2cd410082230152 0x62c2a98a5d0076 0x35c2ba80b102fa 0x404f80308033) (w 0x115c1768ba2803b 0x5ca012c001024a 0x1ac7ff40299556 0x1e1a014c0291c42))) (q (q (w 0xb645f85ff01fe 0x2a017c07908e1 0x35c00640318b22 0x7b40ed802e801b) (w 0x2512017c0010aa6 0x3ba01dc9e900b6 0x244818403f8456 0x452340478462)) (q (w 0x1840788a6480bb 0x258c01a4061800e 0x89c1a185571312 0x2c0f480910322) (w 0x2514118811d14ca 0x69c21c80610b22 0x3082005c0070aee 0x68405c406b8176)))) (q (q (q (w 0x2fc412087a10d56 0x1be3a3825904a2 0x299434c86770872 0x9c003800100e3) (w 0x2e0d3800b143e 0x1c517807114c5 0x212c0d840718002 0x188c18f8c530de2)) (q (w 0x140064077882a 0x62c4b28077147a 0x162c8857502ce 0x1fa406e8c850231) (w 0x188c03b8c530de2 0x2a006c20b029e 0x165318071000a 0x21409881690169))) (q (q (w 0x28bc4a2803f0122 0x1c607381588017 0x1624740810b0105 0xec403bc0650126) (w 0x5a42b58df100e2 0x28bc3a387710072 0x43203cc00714ca 0x20e441f8e0d114e)) (q (w 0xf4405f40818bba 0x32fc47680838d9e 0x10546f48bfd0102 0x11942ee820b028e) (w 0x2c03c8a1f14ae 0x1a6433b805d000a 0xe4451e40818002 0x1c5178a650102)))))) (q (q (q (q (q (w 0x6c28887da8103 0x3ce432a82d5018e 0x1fac4518d0902ea 0x295c2fa876d006e) (w 0xf4c0b391c3071a 0x6e50f89650bd2 0x1c64297850901a5 0x23c0198343173e)) (q (w 0xce00085530446 0x419c6a98fef0952 0x6c51e80010aa6 0x19dc21c80790102) (w 0x17400287710d32 0x28bc532800b02ce 0x398a005c001000e 0x259401bc3d30416))) (q (q (w 0x714252815e80f3 0x14fc01a8471098a 0x11c048867b0d56 0xd60678231108e) (w 0xd4023d083155d 0x28f201ac00b000a 0x143b88035005e 0x25ec51e4035928a)) (q (w 0x2c01a8a1f000a 0x11dc6698d508103 0x13140ab8415092a 0x25942f4855308e2) (w 0x287c2ae80810492 0x2c0028091006a 0x264c00f4035928a 0xb0c067809309da)))) (q (q (q (w 0x120473940818d16 0x7c02c803318ca 0x299404084390aa6 0x367a00fc0070ee2) (w 0x188c1378eaf1832 0x11940408a3d001a 0xd453280050ee2 0xce00385770016)) (q (w 0x59c01b801f1479 0xd4002803312ca 0x37444e58a94803f 0x38343f88c17190a) (w 0x367c5708839107e 0x53c5fe808300a6 0x1194019c41503e2 0x2c00f8a1f14ae))) (q (q (w 0x1601a805d000a 0x407402480e702fd 0x1cd42b780a1053a 0x2600380090956) (w 0x2942005c4952039 0x28bc53280050e0e 0x1c200fc007128a 0xde51780359be2)) (q (w 0x7c03c800714ca 0x1d1437a825914c6 0x29945178253147a 0x126003800514a2) (w 0x25c028829b0195 0x12ac8048739023e 0x294437a8e550d4e 0x1c5328a2f000a))))) (q (q (q (q (w 0x96453180490036 0x291c12986f5147a 0x29940028a510e8a 0x4003801f145e) (w 0x4f409b8e688037 0x4fc03e9063204e 0x244255804b00fe 0xfc53287450012)) (q (w 0x10e400389450262 0x19342c8800514a2 0x3de401340098036 0x24315855d0b22) (w 0x2292004c0050036 0x1054311800d0086 0x294423286f50416 0x6c0048a65000a))) (q (q (w 0x31ca00fc0070aee 0x3462987e90086 0x11cc315400d8c46 0x1400d8009003e) (w 0x2514018802e8013 0x7e0048a3d0036 0x1d146a2824f0041 0x28f4532800514a2)) (q (w 0x1c00f81670012 0x2e7c0488d38803f 0x294437a8d45001e 0x140048a3d14ca) (w 0x6c2c8801f0aea 0x860038001128a 0x1e8c157861701b5 0x105462b8c430862)))) (q (q (q (w 0x1d1437a8d45001e 0x2451e8a6514a2 0x840b385910aea 0x400d8005003e) (w 0x272c24f4005800e 0x6145468cd31c1a 0x53c2ae884b109a 0x160ee80048013)) (q (w 0x3e25e823301f9 0x26a00dc00714c9 0x484112401f8476 0x8ec007833f019a) (w 0x59c125845b0136 0xd0411981530076 0x3e00d800513d2 0x92c001801f08b5))) (q (q (w 0x1aec1a082330aa6 0x6c00289e9001e 0x1a4532400383ba 0x1c4a48a23000b) (w 0x1644030400f8006 0x29a40d78be6803f 0x2014453884b03be 0x55c311883f151e)) (q (w 0x259410284151b3e 0x67c1348a2f13d2 0xc0d3801f147a 0x4c4008401f800e) (w 0x62c00f894514a2 0x3c7658003034e 0x7e0228a1e8023 0xc19382691d71)))))))) (q (q (q (q (q (w 0xd5c0354021841a 0x360c12e821b0146 0x83c0468ba70312 0x1aac0ab80211242) (w 0xec33d88470e4e 0x7c01b8035019e 0x246a010c0010006 0x31c400e82ad188a)) (q (w 0xd1c03684a30e72 0x1bd439386ab026a 0x294433d88470e8a 0x7c06787710042) (w 0x864a280030002 0xec40b4867700ed 0x28bc009856b0e8e 0x4007801f0ee2))) (q (q (w 0x11c01d402f928a 0x44010802f147a 0x3b2c51e800f003e 0x144a4400f801e) (w 0x1aaa002c003000e 0x40f681db1d8a 0x14007813103b2 0xe9c39d801c801f)) (q (w 0x263406780d50d16 0x102c02b40118006 0x3c25c401d8dd2 0x27b2002c01f000a) (w 0x283c532809d001a 0x1c00180050056 0xc9c652400f8002 0xa5400b401f8006)))) (q (q (q (w 0x1c641a884130632 0x1b348398385070e 0x1a0c420823d0d96 0x231440688b10d0e) (w 0x40546e080d908ee 0x2c5c0118c430dd2 0x1ad43388269005a 0x29544f687290e5a)) (q (w 0x2bcc04e87530e96 0x297c002814f14ca 0x28cc2a98a4b141e 0xc0078a410072) (w 0xaa007c0070002 0x3200bc0030002 0x36002801708ca 0x8541a2803d05c1))) (q (q (w 0x31040b9892100ce 0x80c0f980cf029e 0x2c52840218006 0x2e243c8800b84c2) (w 0x843f48a8d0d8e 0x860018ecb0c46 0x173c528826901c9 0x27a4531814b17d6)) (q (w 0x44c040238006 0x8a45c488b0805b 0x1b3c11e802d14a2 0xc5238771059e) (w 0x1ad4582402d8002 0x40e471d850f0a76 0x1e442ca86530e42 0x20fc53f8c17114e))))) (q (q (w 0x188c016873d1072 0xd14002814f14ae 0xc52388791242 0x219c01185e30002) (w 0x3d460f87bd10c2 0x31043c78c8502de 0x25940ff814f02ce 0x3c76589e90042)) (w 0x10c003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,40),(2,688152),(3,127),(4,53337808894544325522603205813044772889),(5,1148554251267006503),(6,6510248001),(7,17047396436),(8,1117016416941482136),(9,1148554259925229721),(10,136903559970901),(11,6510264345),(12,76473708689113432026710168),(13,2081016),(14,1148541614332698687),(15,3837215522199764647953),(16,84632666122896440746852416),(18,76170001413613587185246369),(19,117661972267093),(20,8214608648503584993561150522335254),(21,1026874047126118425),(25,2535563674878353792851176858329113),(28,15101255893),(32,4990022472863264538361347852189737),(38,53332153114689),(42,74961296977419445133844502),(44,140202833780896),(45,1581209),(46,2031716),(47,1148554259522101401),(49,794834582433537268923568037911),(50,14295408774),(55,1148557008368754880),(57,2039961),(58,136903425769556),(67,15237479035874883125289),(74,12885934144),(77,140200686117036),(78,2040001),(82,292766963678289945),(102,103366442385556),(108,15237506058024617558038),(112,140203236368577),(113,136354542354496),(128,563003284097646621),(148,10537345173),(155,76169411045734638318485652),(159,9408969986663806894228),(199,1033125767164584837124),(224,76776087740495375929868492),(247,10330361342607443001361),(251,16711622809),(306,3300654586388159879863221498903696558469988356),(332,140203236450508),(339,140203236507863),(350,140203236270257),(385,188022998622293),(388,140203236532400),(397,707149264204234897),(436,140203236532417),(456,140202833797277),(457,123708816728209),(467,1116998273120534569),(473,1117010915356762244),(510,391859901187727385),(524,37782658519626953905217568),(562,67),(611,3837386685926659661849),(617,17047232638),(619,175926222913561),(630,123709353992340),(651,1445724206037172275),(668,1261055728781828116),(727,227055661408294),(782,17114595424),(827,15436906723),(881,140204712927447),(980,140203706269886),(995,11806479192864413949969),(1032,3449129),(1113,15201058422391413899296),(1343,3416421),(1346,1540284404713701401),(1350,3383639),(1351,3383607),(1356,3416445),(1358,8322211925),(1363,140203706269907),(1393,15101313244),(1401,2040039),(1407,3416405),(1431,9371513496329654018113),(1476,1860043277261791273),(1586,1148554259522642124),(1610,1396172513494769689),(1697,3481959),(1709,15238127624039675797529),(1726,136903559987286),(1739,127008693616775),(1742,2040023),(1795,7674638256169058181253),(1801,14362001472),(1802,1711436584052072507),(1817,3467936037169352932579636176921313463501062169),(1877,31132238211055851418157078),(1882,1148541614467260561),(1893,2089209),(1921,16912449632),(1966,140202833731774),(2018,175928370536496),(2039,140202833797280),(2070,1117016417478811854),(2155,292766964483596310),(2179,107598235323386772274356229),(2196,11806353092076256960529),(2216,906280312266797303404293373993),(2217,1711436585126035507),(2273,1116978479696093205),(2283,9408956494008477286557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753632 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x16bc5c4800b1509 0x2e0018a8d0c46 0x119400680210fd2 0x3c7658005002e) (w 0x28ba006c00f0c3a 0x1cbc3d140178072 0x40b47ae86fb026e 0x13b409f8c6515c6)) (q (w 0x365c6ad40219d96 0x19429c807b0fd2 0x88c20a802101e6 0xe9c00880170032) (w 0x140b38ecb00b2 0x10e40068039001e 0xbac06640118006 0x26c22784510e2a))) (q (q (w 0x40b47ae86fb004a 0x3b2c2768c6515c6 0x325200bc0590aa6 0x1fa454780d9003a) (w 0x9a400b80f303de 0x88452889210d6a 0x27a40a7877106d2 0x3b2c02c8a4701c6)) (q (w 0x3c00280111c26 0x4001800d0072 0x1403a8a1e800b 0xac51e4005800e) (w 0x12006c0030002 0x381c1d9400f8aee 0x248418d820f0aae 0x10547e291290632)))) (q (q (q (w 0x1602008c0030252 0x454c0c782650d02 0x385402781510e4a 0x20441c38381220e) (w 0x21c57f8a7f1532 0x212c426884f151e 0x105408089650022 0x1064134867114ae)) (q (w 0x291c4a281f90bba 0x298c0008003000a 0x4c33b8a5100de 0x400d894513d2) (w 0x4c5284011945e 0x344a280110d6a 0x6c51e8a47145e 0x27a402680010006))) (q (q (w 0x3aaa008c005147a 0xc9c3e3841500c6 0xe444b28eb51242 0x79432686e31e06) (w 0xa9c52886b51fde 0x40018a470c7e 0x4c05289448027 0x3c0c52883d304d2)) (q (w 0xe4437182a712ca 0x27a4001863f0c9a 0x435a009c01b0022 0x17a40f584430a2e) (w 0x259420a815707a6 0x140138a2f00be 0xc6426b4017801e 0xcc52880090612))))) (q (q (q (q (w 0x281c5238a5703e2 0x251420a8001000a 0x3c0138a2f002e 0x52402a4009800a) (w 0x5e0078005145e 0x27a400880130011 0x125c71940098036 0x1435a84c7192a)) (q (w 0x367400440118006 0x6676580088027 0x1ea4553840b0081 0x2cbc519401b8006) (w 0x290400280070026 0x760048ecb000e 0x10946a188d522a1 0x7cc00888910052))) (q (q (w 0x125c0a783030c46 0xc00386b5098e 0x1cc4988011800a 0x544ef89e513ae) (w 0x2457989e313c2 0x1400e801313ba 0x4c6be401d8002 0x292a010c0070012)) (q (w 0x1c00080091d96 0x25a41c989248047 0x25240a783fd003e 0x1d4c76581f70382) (w 0x4c00a877115e6 0x8c35a82690042 0x14003801d0012 0x60018001001e)))) (q (q (q (w 0x2bcc000801914a9 0x1c04a80070012 0x7ba004c05b0003 0x1ba449080d90fd2) (w 0x470c00d8221028e 0x1d1c1c8863f1fde 0x9a44a28a2f001a 0x299402e86710d6a)) (q (w 0x140008003013a 0x42001c0070012 0x17454e8a5708ca 0x404e89450006) (w 0x2992008c009000a 0x1c000821923ae 0x2740088a3d0aa6 0xc2c880170002))) (q (q (w 0x24000809d128a 0x400384d28007 0x9c2ee88b2800f 0x1c5c31181f30016) (w 0x1bd414c8a3d001a 0x29440708369057a 0x2744a28003000e 0x24000800f000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h100 h108 h116 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753632 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4091,Z791,Z791⟩,Z1546,Z2368⟩,⟨⟨(R u100 Z177 100),Z3708,(R u100 Z177 100),(R u100 Z177 100)⟩,Z990,(R u100 Z1749 100),Z2560⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,(R u21 Z1145 21),(R u101 Z1937 101),Z2849⟩,⟨⟨Z603,Z3997,Z603,Z603⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2142 u58 58),Z3204⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,Z4122,Z823,Z823⟩,(R u27 Z1566 27),Z2388⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,Z1026,(R u100 Z1796 100),(R Z2615 u59 59)⟩,⟨⟨Z491,(R Z3915 u60 60),Z491,Z491⟩,Z1193,(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z651,Z4017,Z651,Z651⟩,(R Z1442 u91 91),Z2214,Z3257⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z898,Z4140,Z898,Z898⟩,(R (R Z1628 u28 28) u64 64),Z2416⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3789,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1064 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,(R u120 Z1226 120),(R u100 Z2044 100),(R u121 Z3027 121)⟩,⟨⟨Z709,Z4037,Z709,Z709⟩,Z1503,(R u101 Z2307 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z4161,Z936,Z936⟩,(R Z1657 u128 128),Z2476⟩,⟨⟨(R u1 Z421 1),Z3841,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2795 120)⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z3954,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R (R Z1310 u28 28) u58 58),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨⟨(R u15 Z748 15),Z4071,(R u15 Z748 15),(R u15 Z748 15)⟩,Z1525,Z2343,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z795,(R Z4098 u60 60),Z795,Z795⟩,Z1551,Z2372⟩,⟨⟨(R u100 Z183 100),Z3715,(R u100 Z183 100),(R u100 Z183 100)⟩,Z996,(R u100 Z1753 100),(R Z2566 u58 58)⟩,⟨⟨Z474,Z3898,Z474,Z474⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨⟨(R Z613 u108 108),Z4001,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R u27 Z1367 27) u59 59),(R (R Z2166 u108 108) u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4126,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u27 (R u15 Z1572 15) 27),(R u15 Z2392 15)⟩,⟨⟨(R Z298 u69 69),Z3763,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1036,(R u100 Z1800 100),(R Z2620 u59 59)⟩,⟨⟨Z497,Z3920,Z497,Z497⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨⟨Z671,Z4023,Z671,Z671⟩,(R u21 Z1449 21),(R Z2219 u108 108),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z906,Z4146,Z906,Z906⟩,(R (R Z1632 u28 28) u64 64),(R Z2432 u79 79)⟩,⟨⟨Z372,Z3800,Z372,Z372⟩,(R u85 Z1069 85),(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z519 15),Z3939,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1235,(R u100 Z2048 100),(R u121 Z3039 121)⟩,⟨⟨Z719,Z4042,Z719,Z719⟩,Z1511,(R u101 Z2317 101),Z3339⟩⟩,⟨⟨⟨Z146,Z3661,Z146,Z146⟩,(R u27 Z945 27),(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128)⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2806⟩,⟨⟨Z566,Z3960,Z566,Z566⟩,(R (R Z1314 u28 28) u58 58),Z2086,(R u121 Z3143 121)⟩,⟨⟨(R u15 Z779 15),(R Z4076 u60 60),(R u15 Z779 15),(R u15 Z779 15)⟩,Z1532,Z2348,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z815,Z4102,Z815,Z815⟩,Z1557,Z2377⟩,⟨⟨(R u100 Z187 100),Z3721,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1011 u28 28),Z1758,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z478,Z3904,Z478,Z478⟩,(R u85 Z1169 85),(R u37 Z1960 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z617 u108 108),Z4007,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1434,Z2170,Z3231⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4131,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1600 u79 79) u91 91),Z2399⟩,⟨⟨(R u15 Z309 15),Z3775,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1040 u116 116),Z1811,(R Z2644 u116 116)⟩,⟨⟨Z501,Z3925,Z501,Z501⟩,Z1216,Z2009,(R u121 Z2939 121)⟩,⟨⟨Z684,Z4027,Z684,Z684⟩,Z1470,Z2276,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z924,(R Z4151 u60 60),Z924,Z924⟩,Z1640,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z401,Z3820,Z401,Z401⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2773⟩,⟨⟨(R u27 (R u15 Z524 15) 27),Z3944,(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R u57 (R u27 Z1248 27) 57),(R u120 Z2053 120),(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨Z723,(R Z4047 u60 60),Z723,Z723⟩,Z1515,Z2330,Z3352⟩⟩,⟨⟨⟨Z155,Z3668,Z155,Z155⟩,Z968,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57)⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,Z1129,(R u37 Z1912 37),(R Z2829 u56 56)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3984,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1328,(R u121 Z2102 121),Z3158⟩,⟨⟨(R u15 Z783 15),Z4082,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1538,Z2356,Z3437⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z819,Z4117,Z819,Z819⟩,(R u15 Z1561 15),Z2383⟩,⟨⟨Z262,Z3739,Z262,Z262⟩,Z1016,Z1784,Z2594⟩,⟨⟨Z484,Z3909,Z484,Z484⟩,Z1182,(R u37 Z1970 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4013,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1438,(R (R Z2195 u44 44) u59 59),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z883,Z4135,Z883,Z883⟩,Z1606,Z2409⟩,⟨⟨Z333,Z3783,Z333,Z333⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1851 100),Z2700⟩,⟨⟨Z505,Z3930,Z505,Z505⟩,(R u120 Z1221 120),(R (R Z2032 u36 36) u56 56),(R u121 Z2943 121)⟩,⟨⟨Z695,Z4032,Z695,Z695⟩,(R u85 Z1493 85),(R u37 Z2290 37),Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z929,(R Z4157 u60 60),Z929,Z929⟩,Z1649,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u120 Z2791 120)⟩,⟨⟨(R u27 Z532 27),Z3950,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u121 Z1280 121),(R u120 Z2057 120),(R u57 Z3111 57)⟩,⟨⟨(R u15 Z740 15),Z4066,(R u15 Z740 15),(R u15 Z740 15)⟩,Z1519,Z2339,Z3378⟩⟩,⟨⟨⟨Z173,Z3691,Z173,Z173⟩,(R Z984 u91 91),Z1729,Z2541⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨Z596,Z3991,Z596,Z596⟩,(R Z1338 u122 122),Z2135,(R Z3183 u58 58)⟩,⟨⟨(R u15 Z787 15),Z4086,(R u15 Z787 15),(R u15 Z787 15)⟩,Z1542,Z2362,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3463,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z4092,Z792,Z792⟩,Z1547,Z2369⟩,⟨⟨(R u100 Z180 100),Z3710,(R u100 Z180 100),(R u100 Z180 100)⟩,Z992,(R u100 Z1750 100),(R Z2562 u58 58)⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,Z1154,(R u101 Z1938 101),Z2850⟩,⟨⟨Z605,Z3998,Z605,Z605⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2143 u44 44) u58 58),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z824 u79 79),Z4123,(R Z824 u79 79),(R Z824 u79 79)⟩,(R u15 Z1569 15),(R u15 Z2389 15)⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,Z1027,(R u100 Z1797 100),(R Z2616 u59 59)⟩,⟨⟨Z492,Z3916,Z492,Z492⟩,Z1194,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4019,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R Z1443 u91 91),Z2215,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z899,Z4141,Z899,Z899⟩,(R (R Z1629 u28 28) u64 64),Z2420⟩,⟨⟨Z359,Z3791,Z359,Z359⟩,(R u85 Z1065 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u27 Z515 27),Z3935,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u120 Z1227 120),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨⟨Z711,Z4039,Z711,Z711⟩,Z1504,(R u101 Z2310 101),Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),(R Z4165 u60 60),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z1658 u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R u1 Z424 1),Z3854,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u85 Z1104 85),Z1905,Z2796⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z3955,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R (R Z1311 u28 28) u58 58),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨⟨(R u15 Z749 15),Z4072,(R u15 Z749 15),(R u15 Z749 15)⟩,Z1527,Z2345,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z4099,Z796,Z796⟩,Z1553,Z2373⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,Z1001,(R u100 Z1754 100),(R Z2567 u58 58)⟩,⟨⟨Z475,Z3899,Z475,Z475⟩,(R u85 Z1159 85),Z1957,(R u120 Z2889 120)⟩,⟨⟨(R Z614 u108 108),Z4002,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1431,(R (R Z2167 u108 108) u122 122),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z61,Z3563,Z61,Z61⟩,⟨(R u21 (R u1 Z842 1) 21),Z4127,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u15 Z1573 15),Z2394⟩,⟨⟨Z300,Z3764,Z300,Z300⟩,(R Z1037 u116 116),(R u100 Z1801 100),(R Z2641 u116 116)⟩,⟨⟨Z498,Z3921,Z498,Z498⟩,(R Z1206 u56 56),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨⟨Z677,Z4024,Z677,Z677⟩,(R u21 Z1452 21),(R Z2220 u108 108),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z920,Z4147,Z920,Z920⟩,Z1633,(R Z2434 u79 79)⟩,⟨⟨Z375,Z3810,Z375,Z375⟩,(R u85 Z1073 85),(R u37 Z1879 37),Z2753⟩,⟨⟨(R u27 Z520 27),Z3941,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u57 (R u27 Z1239 27) 57),(R u120 (R u100 Z2049 100) 120),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z720,Z4043,Z720,Z720⟩,Z1512,(R u101 Z2322 101),Z3341⟩⟩,⟨⟨⟨Z149,Z3663,Z149,Z149⟩,Z946,(R u37 (R u1 Z1677 1) 37),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),(R u37 Z1909 37),Z2823⟩,⟨⟨(R Z586 u28 28),Z3981,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1319,(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z780 15),Z4077,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1533,Z2349,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z816,Z4114,Z816,Z816⟩,(R u27 Z1558 27),Z2379⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,(R Z1013 u28 28),Z1763,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z479,Z3905,Z479,Z479⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z618,Z4008,Z618,Z618⟩,Z1435,(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4132,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1602 u79 79) u91 91),(R u15 Z2400 15)⟩,⟨⟨(R u15 Z318 15),Z3776,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1041 u116 116),Z1817,(R Z2645 u116 116)⟩,⟨⟨Z502,Z3926,Z502,Z502⟩,(R u120 Z1217 120),Z2011,(R u121 Z2940 121)⟩,⟨⟨Z687,Z4028,Z687,Z687⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3319⟩⟩,⟨⟨⟨Z113,Z3618,Z113,Z113⟩,⟨Z925,Z4152,Z925,Z925⟩,Z1643,(R Z2457 u44 44)⟩,⟨⟨Z402,Z3823,Z402,Z402⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R Z2776 u56 56)⟩,⟨⟨(R u27 Z528 27),Z3946,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u57 (R u27 Z1251 27) 57),(R u120 (R u100 Z2054 100) 120),(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u15 Z734 15),Z4048,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1516,Z2332,Z3353⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,Z969,(R u101 (R u65 Z1703 65) 101),Z2511⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R Z2830 u56 56)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3987,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1331,(R u121 Z2106 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u15 Z784 15),Z4083,(R u15 Z784 15),(R u15 Z784 15)⟩,Z1539,Z2358,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z820,Z4118,Z820,Z820⟩,Z1562,Z2385⟩,⟨⟨(R Z270 u5 5),Z3742,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1017,Z1785,Z2598⟩,⟨⟨Z486,Z3910,Z486,Z486⟩,Z1187,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z631 15),Z4014,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1439,(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z4136,Z894,Z894⟩,Z1609,Z2411⟩,⟨⟨Z336,Z3784,Z336,Z336⟩,(R u85 Z1060 85),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z506,Z3931,Z506,Z506⟩,(R u120 Z1223 120),(R (R Z2034 u36 36) u56 56),(R u121 Z2944 121)⟩,⟨⟨Z697,Z4033,Z697,Z697⟩,Z1496,(R u37 Z2291 37),Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z930,Z4158,Z930,Z930⟩,(R Z1654 u128 128),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3833,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1083 21),(R u101 Z1896 101),(R u120 Z2792 120)⟩,⟨⟨Z542,Z3951,Z542,Z542⟩,Z1288,Z2064,(R u57 Z3112 57)⟩,⟨⟨(R u15 Z743 15),Z4068,(R u15 Z743 15),(R u15 Z743 15)⟩,Z1520,Z2340,Z3380⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3696,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z986 u91 91),Z1732,Z2542⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u120 Z2840 120)⟩,⟨⟨Z597,Z3992,Z597,Z597⟩,(R Z1339 u122 122),(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1543,Z2365,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z793,Z4093,Z793,Z793⟩,Z1548,Z2370⟩,⟨⟨Z181,Z3712,Z181,Z181⟩,Z993,(R u100 Z1751 100),(R Z2563 u58 58)⟩,⟨⟨Z472,Z3895,Z472,Z472⟩,(R u85 Z1156 85),(R u101 Z1939 101),Z2852⟩,⟨⟨Z608,Z3999,Z608,Z608⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2161,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z825 u79 79),Z4124,(R Z825 u79 79),(R Z825 u79 79)⟩,(R u27 (R u15 Z1570 15) 27),Z2390⟩,⟨⟨Z290,Z3760,Z290,Z290⟩,Z1029,(R u100 Z1798 100),(R Z2618 u59 59)⟩,⟨⟨Z495,Z3917,Z495,Z495⟩,Z1196,(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4020,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R Z1444 u91 91),(R Z2217 u108 108),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z901,Z4143,Z901,Z901⟩,(R Z1630 u64 64),Z2425⟩,⟨⟨Z360,Z3792,Z360,Z360⟩,(R u85 Z1066 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z516,(R Z3937 u60 60),Z516,Z516⟩,(R u120 Z1228 120),Z2046,(R u121 Z3036 121)⟩,⟨⟨Z713,Z4040,Z713,Z713⟩,Z1507,(R u101 Z2311 101),Z3334⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨Z943,(R Z4166 u60 60),Z943,Z943⟩,Z1659,(R Z2483 u108 108)⟩,⟨⟨Z429,Z3861,Z429,Z429⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2797⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z3958 u60 60),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1529,Z2346,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z4100,Z797,Z797⟩,(R u27 Z1554 27),Z2374⟩,⟨⟨(R u100 Z185 100),Z3718,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1008,Z1755,Z2586⟩,⟨⟨Z476,Z3901,Z476,Z476⟩,(R u85 Z1166 85),Z1958,(R u120 Z2895 120)⟩,⟨⟨(R Z615 u108 108),Z4003,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1432,(R Z2168 u122 122),Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4128,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1583,(R u15 Z2395 15)⟩,⟨⟨(R u15 Z305 15),Z3773,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1038 u116 116),Z1808,(R Z2642 u116 116)⟩,⟨⟨Z499,Z3922,Z499,Z499⟩,Z1213,(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨⟨Z678,Z4025,Z678,Z678⟩,(R u21 Z1455 21),(R Z2221 u108 108),Z3263⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z922,Z4148,Z922,Z922⟩,Z1637,Z2435⟩,⟨⟨Z396,Z3816,Z396,Z396⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z521,Z3942,Z521,Z521⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z721,Z4044,Z721,Z721⟩,Z1513,Z2325,Z3347⟩⟩,⟨⟨⟨Z152,Z3665,Z152,Z152⟩,(R u27 Z954 27),(R u37 (R u1 Z1678 1) 37),(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),Z2824⟩,⟨⟨(R Z587 u44 44),Z3982,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1325,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨(R u15 Z781 15),Z4078,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1536,Z2353,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z817,Z4115,Z817,Z817⟩,(R u27 (R u15 Z1559 15) 27),Z2380⟩,⟨⟨Z258,Z3724,Z258,Z258⟩,(R Z1014 u28 28),Z1765,(R Z2592 u122 122)⟩,⟨⟨Z480,Z3907,Z480,Z480⟩,(R u85 Z1171 85),(R u37 Z1962 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u15 Z619 15),(R Z4011 u60 60),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1436,(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4133,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1604 u79 79) u91 91),(R u15 Z2401 15)⟩,⟨⟨(R Z323 u5 5),Z3778,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1044 21),(R u100 Z1845 100),Z2651⟩,⟨⟨Z503,Z3927,Z503,Z503⟩,(R u120 Z1218 120),Z2020,(R u121 Z2941 121)⟩,⟨⟨Z690,Z4029,Z690,Z690⟩,(R u85 Z1481 85),(R u37 Z2285 37),Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,Z4153,Z926,Z926⟩,Z1644,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z403,Z3824,Z403,Z403⟩,(R u21 Z1079 21),(R u101 Z1892 101),(R Z2777 u56 56)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z3947,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,(R u121 Z1268 121),(R u100 Z2055 100),Z3105⟩,⟨⟨(R u15 Z736 15),Z4049,(R u15 Z736 15),(R u15 Z736 15)⟩,Z1517,Z2333,Z3359⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3689,(R Z163 u36 36),(R Z163 u36 36)⟩,Z972,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,(R u21 Z1131 21),(R u37 Z1915 37),(R u120 Z2837 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3988,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1336 u122 122),(R u121 Z2109 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u15 Z785 15),Z4084,(R u15 Z785 15),(R u15 Z785 15)⟩,Z1540,Z2359,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3522,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,Z4119,Z821,Z821⟩,(R u15 Z1563 15),(R u15 Z2386 15)⟩,⟨⟨(R Z272 u5 5),Z3746,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1018,(R Z1787 u36 36),Z2604⟩,⟨⟨Z488,Z3911,Z488,Z488⟩,Z1188,(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨⟨(R Z643 u5 5),Z4015,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1440,Z2209,(R Z3237 u59 59)⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z896,(R Z4138 u60 60),Z896,Z896⟩,Z1620,Z2413⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3786,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1061 85),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z507,Z3932,Z507,Z507⟩,(R u120 Z1224 120),(R u100 Z2042 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z698,Z4035,Z698,Z698⟩,Z1500,Z2299,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z932,Z4159,Z932,Z932⟩,(R Z1655 u128 128),Z2465⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1085 21),(R u101 Z1898 101),(R u120 Z2793 120)⟩,⟨⟨Z547,Z3952,Z547,Z547⟩,Z1305,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨(R u15 Z745 15),Z4069,(R u15 Z745 15),(R u15 Z745 15)⟩,Z1521,Z2341,Z3388⟩⟩,⟨⟨⟨Z175,Z3703,Z175,Z175⟩,(R Z988 u91 91),(R Z1734 u36 36),Z2548⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,(R u21 Z1142 21),(R u101 Z1935 101),(R u120 Z2841 120)⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,(R Z1340 u122 122),(R (R Z2140 u44 44) u58 58),Z3192⟩,⟨⟨Z789,Z4089,Z789,Z789⟩,Z1544,Z2366,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R Z4097 u60 60),Z794,Z794⟩,Z1550,Z2371⟩,⟨⟨(R u100 Z182 100),Z3713,(R u100 Z182 100),(R u100 Z182 100)⟩,Z995,(R u100 Z1752 100),(R Z2565 u58 58)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u85 Z1157 85),(R u101 Z1940 101),Z2858⟩,⟨⟨Z612,Z4000,Z612,Z612⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R Z2164 u108 108) u122 122),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z827 u79 79),Z4125,(R Z827 u79 79),(R Z827 u79 79)⟩,(R u27 Z1571 27),(R u15 Z2391 15)⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,Z1032,(R u100 Z1799 100),(R Z2619 u59 59)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,Z1199,(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4021,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R Z1445 u91 91),(R Z2218 u108 108),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z903,(R Z4145 u60 60),Z903,Z903⟩,(R (R Z1631 u28 28) u64 64),(R Z2430 u79 79)⟩,⟨⟨Z365,Z3799,Z365,Z365⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z3938,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,Z1229,(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨⟨Z718,Z4041,Z718,Z718⟩,Z1510,(R u101 Z2313 101),Z3337⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨(R u27 Z944 27),Z4167,(R u27 Z944 27),(R u27 Z944 27)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2804⟩,⟨⟨Z565,Z3959,Z565,Z565⟩,(R Z1313 u58 58),(R u57 Z2083 57),(R u121 Z3138 121)⟩,⟨⟨(R u15 Z778 15),Z4074,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1530,Z2347,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3509,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z814,Z4101,Z814,Z814⟩,(R u15 Z1556 15),Z2375⟩,⟨⟨(R u100 Z186 100),Z3719,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1010 u28 28),Z1757,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z477,Z3903,Z477,Z477⟩,(R u85 Z1168 85),(R u37 Z1959 37),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z616 u108 108),Z4004,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1433,(R (R Z2169 u108 108) u122 122),Z3227⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4130 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1588,(R u15 Z2398 15)⟩,⟨⟨(R u15 Z308 15),Z3774,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1039 u116 116),Z1809,(R Z2643 u116 116)⟩,⟨⟨Z500,Z3923,Z500,Z500⟩,(R u120 Z1215 120),(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨⟨Z681,Z4026,Z681,Z681⟩,(R u21 Z1456 21),Z2222,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z923,Z4149,Z923,Z923⟩,Z1638,Z2439⟩,⟨⟨Z400,Z3817,Z400,Z400⟩,Z1076,(R u101 Z1889 101),Z2771⟩,⟨⟨(R u27 Z522 27),Z3943,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u57 Z1245 57),Z2052,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z722,Z4045,Z722,Z722⟩,Z1514,Z2329,Z3351⟩⟩,⟨⟨⟨Z153,Z3666,Z153,Z153⟩,(R u27 Z956 27),(R u101 (R u65 Z1692 65) 101),Z2488⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),Z2826⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3983,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1326,(R u121 Z2100 121),Z3155⟩,⟨⟨(R u15 Z782 15),Z4081,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1537,Z2354,Z3436⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z818,Z4116,Z818,Z818⟩,(R u27 Z1560 27),Z2382⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,(R Z1015 u28 28),Z1782,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z481,Z3908,Z481,Z481⟩,Z1180,(R u37 Z1969 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u15 Z621 15),(R Z4012 u60 60),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1437,(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4134,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1605 u79 79) u91 91),(R u15 Z2402 15)⟩,⟨⟨Z332,Z3780,Z332,Z332⟩,(R u21 Z1052 21),(R u100 Z1848 100),(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z504,Z3929,Z504,Z504⟩,Z1219,Z2026,(R u121 Z2942 121)⟩,⟨⟨Z694,(R Z4031 u60 60),Z694,Z694⟩,(R u85 Z1490 85),(R u37 Z2287 37),Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z4156 u60 60),Z927,Z927⟩,Z1646,(R Z2459 u64 64)⟩,⟨⟨Z404,Z3825,Z404,Z404⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u120 Z2790 120)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z3948,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R u121 Z1271 121),(R u120 (R u100 Z2056 100) 120),(R u57 Z3106 57)⟩,⟨⟨(R u15 Z737 15),Z4065,(R u15 Z737 15),(R u15 Z737 15)⟩,Z1518,Z2335,Z3372⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3690,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z983 u91 91),Z1712,Z2537⟩,⟨⟨Z462,Z3879,Z462,Z462⟩,(R u21 Z1132 21),(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨Z592,Z3989,Z592,Z592⟩,(R Z1337 u122 122),Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u15 Z786 15),Z4085,(R u15 Z786 15),(R u15 Z786 15)⟩,Z1541,Z2361,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3524,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,(R Z4121 u60 60),Z822,Z822⟩,(R u27 (R u15 Z1565 15) 27),Z2387⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,Z1020,(R Z1788 u36 36),Z2613⟩,⟨⟨Z489,Z3913,Z489,Z489⟩,Z1190,(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z650,Z4016,Z650,Z650⟩,(R Z1441 u91 91),Z2213,Z3251⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z897,Z4139,Z897,Z897⟩,(R Z1627 u28 28),Z2414⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3787,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1062 85),(R (R u100 Z1867 100) u116 116),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z510,Z3933,Z510,Z510⟩,Z1225,(R u120 (R u100 Z2043 100) 120),(R u121 Z3026 121)⟩,⟨⟨Z700,Z4036,Z700,Z700⟩,Z1501,(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z4160,Z934,Z934⟩,(R Z1656 u128 128),Z2470⟩,⟨⟨(R u1 Z415 1),Z3840,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1086 21),(R u101 Z1901 101),(R u120 Z2794 120)⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z3953,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R Z1309 u28 28),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z747 15),Z4070,(R u15 Z747 15),(R u15 Z747 15)⟩,Z1524,Z2342,Z3395⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3707,(R u100 Z176 100),(R u100 Z176 100)⟩,Z989,(R Z1735 u36 36),Z2557⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,(R u21 Z1144 21),(R u101 Z1936 101),(R u120 Z2842 120)⟩,⟨⟨Z602,Z3996,Z602,Z602⟩,(R u27 Z1358 27),(R (R Z2141 u44 44) u58 58),Z3194⟩,⟨⟨Z790,Z4090,Z790,Z790⟩,Z1545,Z2367,Z3458⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
