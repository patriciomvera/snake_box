import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92368640737296) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 44535120453701) (lf 2007251)) (node (node (lf 9961593105864873598982) (lf 117659019165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416622097) (lf 12396644407632502292496) (lf 137455464202430)) (node (node (lf 1319061) (lf 123158724870216) (lf 1319061) (lf 1319061)) (lf 1116998272919437480) (lf 6241869851) (lf 3227943)) (node (lf 53328528793629) (lf 12953575607) (lf 66527500738601) (lf 3211601))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 647245) (lf 16980549845)) (node (node (lf 3422724115) (lf 15436513332) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 14430134419) (lf 3350935)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 68725718491165) (lf 3211569)) (node (lf 123708011454623) (lf 11806208975238779502624) (lf 15638012073) (lf 3293533))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 4094009357) (lf 1053962173398220994) (lf 16712114409)) (node (node (lf 46732801122309) (lf 12885450816) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125476) (lf 188022797295686) (lf 3490067)) (node (node (lf 51131384569877) (lf 16643981419) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187765) (lf 15101264032) (lf 3244349)) (node (lf 29139809902597) (lf 55531042054213) (lf 15906676941) (lf 3539301))) (node (node (node (lf 13490266249) (lf 13422362659) (lf 13490266249) (lf 13490266249)) (lf 3154436111) (lf 6375989319) (lf 8389501021)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 12819292311) (lf 15101272279) (lf 3522845)) (node (lf 52231030431771) (lf 7084401006900703232156) (lf 130307766132933) (lf 3162439)) (node (lf 25841275035655) (lf 8412670172895966150788) (lf 16040960209) (lf 3539321)))) (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 12101532526851584983048) (lf 2023635)) (node (node (lf 927837190414786694) (lf 11275165736) (lf 927837190414786694) (lf 927837190414786694)) (lf 11215908654132681342992) (lf 123709085556937) (lf 8120967233)) (node (node (lf 972865490509791368) (lf 138551887888456) (lf 972865490509791368) (lf 972865490509791368)) (lf 4228341787) (lf 16846119067) (lf 3424553)) (node (lf 35736342732817) (lf 12819325087) (lf 136904835916005) (lf 3391829))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 745551) (lf 16443416757)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 186923151433796) (lf 3383707)) (node (node (lf 981871590655615122) (lf 15772418144) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 53332690001951) (lf 3375413)) (node (lf 123705863938193) (lf 869299194305052832) (lf 876643) (lf 3318163))) (node (node (node (lf 40133315338247) (lf 109961766567966) (lf 40133315338247) (lf 40133315338247)) (lf 11879686285) (lf 6241755205) (lf 8389615675)) (node (node (lf 14295408787) (lf 117660629778496) (lf 14295408787) (lf 14295408787)) (lf 12685058213) (lf 1108004270019068102) (lf 3293461)) (node (node (lf 88521223397525) (lf 138555109113976) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021045) (lf 1859683) (lf 3326271)) (node (lf 55528894275589) (lf 55531042021381) (lf 15906480301) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 15301640227) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 6375989263) (lf 139105067180221)) (node (node (lf 10256777044238822162438) (lf 15301640259) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12953510069) (lf 123709622493385) (lf 3178785)) (node (lf 86441664369572614550798358) (lf 35738356244535) (lf 9003056068993060733092) (lf 3342663)) (node (lf 127005338443943) (lf 12027628456416746422278) (lf 130857723298000) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 114912455614601) (lf 2056371)) (node (node (lf 82209907429028706310520840) (lf 105565196386356) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879702673) (lf 14027432081) (lf 3187075)) (node (node (lf 50029859676187) (lf 15772319828) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 51133398294557) (lf 3195179)) (node (lf 10625756967207516209168) (lf 7084410014100092207262) (lf 15638257865) (lf 3539285))) (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (lf 128655344124076) (lf 1695949) (lf 2023655)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 1098997070630109380) (lf 3326217)) (node (node (lf 1286173) (lf 15301697636) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 1843297) (lf 3522869)) (node (lf 15101075617) (lf 811075) (lf 1925347) (lf 3162467))) (node (node (node (lf 9740205138888510980100) (lf 15436333086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12684992653) (lf 100344827939109294114897932) (lf 16980599003)) (node (node (lf 12147925125) (lf 12885778496) (lf 12147925125) (lf 12147925125)) (lf 34638307680279) (lf 1108004270018969750) (lf 3293463)) (node (lf 720662262378037388) (lf 139101174472885) (lf 1876069) (lf 3473729)) (node (lf 125905692598437) (lf 112713432342661) (lf 1958119) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 16040714439) (lf 139105000063164)) (node (node (lf 12282224791) (lf 1925187) (lf 12282224791) (lf 12282224791)) (lf 1499305) (lf 16711885013) (lf 3178789)) (node (lf 88521357615255) (lf 35738356146207) (lf 131407143297191) (lf 3162443)) (node (lf 127005338427527) (lf 127008023060679) (lf 129757943038128) (lf 3416479)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 16712114405)) (node (node (lf 7674638256168252850312) (lf 116560312827956) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 14430150867) (lf 3260675)) (node (node (lf 10404369013426501148690) (lf 125358687682646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824091) (lf 68725987057693) (lf 3326251)) (node (lf 10805829777) (lf 4362592305) (lf 15638241481) (lf 3178845))) (node (node (node (lf 79187223900077411688054791) (lf 136349911810076) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315267629) (lf 1695939) (lf 16577781943)) (node (node (lf 46732801122323) (lf 15436529718) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1098995421161226388) (lf 3211535)) (node (node (lf 33537319477269) (lf 1884267) (lf 33537319477269) (lf 33537319477269)) (lf 68723570810909) (lf 6510321697) (lf 3506487)) (node (lf 811043) (lf 1859779) (lf 68726792429613) (lf 3342691))) (node (node (node (lf 9731907717) (lf 12080021539) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 13758931085) (lf 2072701)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 136903762043093) (lf 3277083)) (node (lf 846764701413179532) (lf 103915996946589) (lf 13134568226422340206660) (lf 3227973)) (node (lf 810742502202318980) (lf 117111747289221) (lf 1958063) (lf 3408249))) (node (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 53331750412361) (lf 137455464202430)) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (lf 2039989) (lf 9150593986187843240136) (lf 3309861)) (node (lf 855771900802154638) (lf 11732417495893935505438) (lf 9076870068535266164902) (lf 3293515)) (node (lf 1035927981531652230) (lf 8486430125394151096454) (lf 203417839222834) (lf 3342721))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (lf 26940786647049) (lf 40136939708425) (lf 2007219)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605737) (lf 123709085573321) (lf 8389599329)) (node (node (lf 1220745) (lf 125357748158536) (lf 1220745) (lf 1220745)) (lf 4228358203) (lf 8255168603) (lf 3309863)) (node (lf 35736342749201) (lf 12953575599) (lf 57731139051561) (lf 3293521))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 876603) (lf 630851) (lf 16980549813)) (node (node (lf 1812127763) (lf 12080472116) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 14698569875) (lf 3416479)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 3244337)) (node (lf 12953329821) (lf 12953575613) (lf 9150634525732254580904) (lf 3342685))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 5436448837) (lf 1121531563521933528)) (node (node (lf 10182836931262867980292) (lf 13087801408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136125460) (lf 188022797295638) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 16644923512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187741) (lf 15101198496) (lf 3326269)) (node (lf 55528894308389) (lf 46734143692805) (lf 15906676909) (lf 3178861))) (node (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (lf 4228243471) (lf 7449731143) (lf 8389369917)) (node (node (lf 47832447049751) (lf 14362894422) (lf 47832447049751) (lf 47832447049751)) (lf 16577388711) (lf 136903762043081) (lf 3408159)) (node (lf 52228882882575) (lf 9298023808194401697964) (lf 9003074085041039229124) (lf 3211591)) (node (lf 30239321546759) (lf 1630279) (lf 16040960177) (lf 3162491)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 10920940892388331913224) (lf 12101532530700077023240) (lf 2023603)) (node (node (lf 927837191354310790) (lf 136350717116456) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702697) (lf 14027432137) (lf 211114555015264)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 8254906427) (lf 137453652033690) (lf 3457321)) (node (lf 53328528777233) (lf 12819292335) (lf 128108608659657) (lf 3424597))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 876623) (lf 2040055)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 186923151433748) (lf 3457287)) (node (node (lf 981886983952629915) (lf 136354475212896) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977645) (lf 52232909938719) (lf 3391797)) (node (lf 123708011454621) (lf 1597507) (lf 1007723) (lf 3342687))) (node (node (node (lf 40134925950983) (lf 116558836432926) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 7315497029) (lf 8255135803)) (node (node (lf 10537312389) (lf 123158187999296) (lf 10537312389) (lf 10537312389)) (lf 12685058197) (lf 972895731106496662) (lf 3211543)) (node (lf 103914654638235) (lf 139100906021021) (lf 13060772240729089523746) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 97926681079912863791333380) (lf 139104127590573) (lf 3285391))) (node (node (node (lf 9887797121270329483268) (lf 1884195) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702671) (lf 14027448519) (lf 139105000128748)) (node (node (lf 10671546515) (lf 15302418532) (lf 10671546515) (lf 10671546515)) (lf 1499317) (lf 136904298930389) (lf 3211553)) (node (lf 86441664369572614550798350) (lf 35738356244511) (lf 9003074083391570215076) (lf 3375433)) (node (lf 127005875314855) (lf 12027664488512300269574) (lf 130857723297968) (lf 3309947)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 119311039013061) (lf 1859795)) (node (node (lf 82209907429036952849072140) (lf 12080144436) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686313) (lf 15101206729) (lf 3195139)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107355) (lf 53332555767885) (lf 3244331)) (node (lf 10805829789) (lf 1581121) (lf 15638257833) (lf 3359063))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 1679555) (lf 2023639)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 972894631594852500) (lf 3178765)) (node (node (lf 33537051025429) (lf 15772450916) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311901) (lf 53332690051153) (lf 3359031)) (node (lf 303139) (lf 1614019) (lf 2056427) (lf 3195235))) (node (node (node (lf 9740205152082650513412) (lf 136350046027806) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 15906349229) (lf 14027432133) (lf 16980598971)) (node (node (lf 14295408773) (lf 15772155968) (lf 14295408773) (lf 14295408773)) (lf 30239992635415) (lf 1108003719927611542) (lf 3326231)) (node (lf 846764701413228692) (lf 106115557073053) (lf 59930162520133) (lf 3522881)) (node (lf 125906229469349) (lf 125908377215173) (lf 16040911055) (lf 3391859))) (node (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 16040714383) (lf 1139548161054703804)) (node (node (lf 14429708439) (lf 1597547) (lf 14429708439) (lf 14429708439)) (lf 2039991) (lf 15101272265) (lf 3195173)) (node (lf 7010483411371519295630) (lf 34638576148511) (lf 9076870068535266394310) (lf 3195211)) (node (lf 127005875298439) (lf 127008023109831) (lf 1007715) (lf 3441021)))) (node (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 8560262138234951729288) (lf 16712114389)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 14698586323) (lf 3293443)) (node (node (lf 87421711769747) (lf 15436791894) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 68725718556749) (lf 3457325)) (node (lf 12953329823) (lf 4362575921) (lf 15638241449) (lf 3195229))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 1794255) (lf 16577650871)) (node (node (lf 29139004465157) (lf 12214689846) (lf 29139004465157) (lf 29139004465157)) (lf 33538661834773) (lf 1098997070629994644) (lf 3244303)) (node (node (lf 51129505521685) (lf 1925350) (lf 51129505521685) (lf 51129505521685)) (lf 68723570745373) (lf 12986944728738600452128) (lf 3522871)) (node (lf 1351717) (lf 1613893) (lf 13429720636300764741676) (lf 3391845))) (node (node (node (lf 11342520453) (lf 12214255651) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 1695823) (lf 8389615709)) (node (node (lf 30238650327059) (lf 13423370312) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 14564384981) (lf 3326235)) (node (lf 1302559) (lf 139100905971885) (lf 13134568226422340206628) (lf 3260741)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 16040714415) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 44535388905489) (lf 16779231422)) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (lf 1581225) (lf 1794139) (lf 3326245)) (node (lf 1318945) (lf 11732417495893667069982) (lf 9076870067985174806694) (lf 3342667)) (node (lf 1384489) (lf 8486466154191170060422) (lf 2023669) (lf 85771570872336))))) (node (node (node (node (node (lf 548869) (lf 100065222246416) (lf 548869) (lf 548869)) (lf 10920940892388331929636) (lf 44535120453641) (lf 2056439)) (node (node (lf 96217938911367) (lf 125355600674856) (lf 96217938911367) (lf 96217938911367)) (lf 26941055115281) (lf 14027448521) (lf 8389599297)) (node (node (lf 1777813) (lf 15436677192) (lf 1777813) (lf 1777813)) (lf 4094124083) (lf 8255135771) (lf 3326247)) (node (lf 53328528793617) (lf 12953575583) (lf 66527500509225) (lf 3342673))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 745549) (lf 16443547861)) (node (node (lf 3422740499) (lf 136351522422836) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 1744981) (lf 3514795)) (node (node (lf 120409073901723) (lf 15436873824) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504349) (lf 53332690034775) (lf 3277107)) (node (lf 15100813469) (lf 12953575585) (lf 893035) (lf 3211615))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 90673421238059478307602444) (lf 6241787981) (lf 2056315)) (node (node (lf 10182981046450943836164) (lf 109964048269376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1387137825643986964) (lf 188022327394326) (lf 3227925)) (node (node (lf 85837127663781805736280076) (lf 16912449643) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472891) (lf 123709555343520) (lf 3162431)) (node (lf 55528088969221) (lf 55530236715013) (lf 16980484301) (lf 3244397))) (node (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 5302181903) (lf 68726792364093)) (node (node (lf 47832446984199) (lf 15033172035) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 14564384969) (lf 3490079)) (node (lf 52231030431767) (lf 9298023808194401632412) (lf 9003074085041039229092) (lf 3227975)) (node (lf 10846892702916925472774) (lf 47834058006599) (lf 16040927409) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 116557896908816) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 12101532530700077006856) (lf 2056419)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 15101206733) (lf 211114554818624)) (node (node (lf 17044376608787) (lf 123159530176596) (lf 17044376608787) (lf 17044376608787)) (lf 8254873627) (lf 53332555817045) (lf 3522857)) (node (lf 10625612834976808796176) (lf 12819292319) (lf 128108608659625) (lf 3473749))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 876635) (lf 16712130791)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 186922681532436) (lf 3178761)) (node (node (lf 981886983818403986) (lf 138553498501216) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 52232641437727) (lf 3473717)) (node (lf 12953329809) (lf 565315) (lf 1941739) (lf 3490145))) (node (node (node (lf 40134925950981) (lf 123155906297886) (lf 40134925950981) (lf 40134925950981)) (lf 12684992677) (lf 5167947789) (lf 13946297033705294348346)) (node (node (lf 12147990677) (lf 125357211287616) (lf 12147990677) (lf 12147990677)) (lf 9002857884217955877012) (lf 1108004270019068054) (lf 3227927)) (node (lf 103914654638229) (lf 106115557138605) (lf 15504023779) (lf 3375425)) (node (lf 88255274378863047984037892) (lf 97926681115943859833552900) (lf 9298226494919463764140) (lf 3342703))) (node (node (node (lf 9887797121271134789636) (lf 1925155) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040468655) (lf 16040730831) (lf 1139548161054703804)) (node (node (lf 14429642899) (lf 1884227) (lf 14429642899) (lf 14429642899)) (lf 16711606453) (lf 15101272277) (lf 3244321)) (node (lf 86441664369572614550765582) (lf 35738356211759) (lf 9003074085041038983332) (lf 3408201)) (node (lf 127004935774343) (lf 118211393167559) (lf 130857723101360) (lf 3342715)))) (node (node (node (node (lf 106662426886276) (lf 15436218384) (lf 106662426886276) (lf 106662426886276)) (lf 11342749833) (lf 8560262142083443769540) (lf 9224480056518695862450)) (node (node (lf 82209907429036952849072136) (lf 13087703092) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751766673) (lf 123709085524113) (lf 3227907)) (node (node (lf 10404369013426501156891) (lf 138552693194836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819325107) (lf 68725987057749) (lf 3260715)) (node (lf 106113677910173) (lf 35738356260913) (lf 136904835915977) (lf 3490135))) (node (node (node (lf 4764917767) (lf 15436316700) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 1794253) (lf 2023607)) (node (node (lf 29139004465171) (lf 123157516910646) (lf 29139004465171) (lf 29139004465171)) (lf 12550856883) (lf 1098997070630109332) (lf 3244301)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 33538661785629) (lf 6510338141) (lf 3408183)) (node (lf 319523) (lf 1630403) (lf 1941613) (lf 3228003))) (node (node (node (lf 11342520455) (lf 138549069316126) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 15906513101) (lf 2056411)) (node (node (lf 14295670933) (lf 136352327729216) (lf 14295670933) (lf 14295670933)) (lf 34638307581975) (lf 123709622509781) (lf 3162395)) (node (lf 846764701413228684) (lf 139101174472877) (lf 55531981545509) (lf 3547567)) (node (lf 125905424130181) (lf 117111478853765) (lf 16040911023) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 100066832859176) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 1071971074416623758) (lf 139104597409980)) (node (node (lf 14429642887) (lf 16643981379) (lf 14429642887) (lf 14429642887)) (lf 1581237) (lf 16711950553) (lf 3227941)) (node (lf 720663361889681550) (lf 34638307647519) (lf 9076870068535266394278) (lf 3244363)) (node (lf 819750800968704134) (lf 127008023044231) (lf 1007667) (lf 3506557)))) (node (node (node (node (lf 2483200005) (lf 10469269532) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 8560262142083443769480) (lf 16712114357)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 14295916691) (lf 3318163)) (node (node (lf 102815008792731) (lf 15772336214) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029082) (lf 51132995575837) (lf 3522863)) (node (lf 15100813471) (lf 4362575905) (lf 128108474212521) (lf 3244381))) (node (node (node (lf 11208351879) (lf 10603487262) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 1925327) (lf 2039929)) (node (node (lf 46731190509573) (lf 136351656640566) (lf 46731190509573) (lf 46731190509573)) (lf 29140480991253) (lf 1761367) (lf 3326223)) (node (node (lf 33537050976269) (lf 16644882552) (lf 33537050976269) (lf 33537050976269)) (lf 95509714830349899919622172) (lf 15101264080) (lf 3359035)) (node (lf 29140078370853) (lf 46734412161093) (lf 13429788191944845393964) (lf 3457381))) (node (node (node (lf 13490004101) (lf 12885426211) (lf 13490004101) (lf 13490004101)) (lf 3288719375) (lf 5436465223) (lf 8389615677)) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973036613654) (lf 123709622509769) (lf 3440925)) (node (lf 52229017165847) (lf 139100905971869) (lf 13134550210374361710628) (lf 3293509)) (node (lf 1368103) (lf 7822338331541218279556) (lf 16040911055) (lf 3473785))) (node (node (node (lf 25840603750407) (lf 109962437656616) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622121) (lf 53331750363153) (lf 16779165886)) (node (node (lf 1319063) (lf 116561655005256) (lf 1319063) (lf 1319063)) (lf 2040001) (lf 6376104027) (lf 3162407)) (node (lf 18144022470673) (lf 11732412989545260630046) (lf 1908841) (lf 3391821)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 2056437) (lf 86871082516496))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 2023651)) (node (node (lf 783713206245908614) (lf 15436415016) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416572945) (lf 15101206735) (lf 8389402689)) (node (node (lf 1777801) (lf 136352864600136) (lf 1777801) (lf 1777801)) (lf 8254890043) (lf 14698569883) (lf 3408169)) (node (lf 53330676293663) (lf 12819325111) (lf 15638257893) (lf 3375445))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 876621) (lf 16443547829)) (node (node (lf 10109040946669330530323) (lf 138550545711156) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959857203) (lf 51132995510293) (lf 3547567)) (node (node (lf 837756402579759250) (lf 15033262176) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 53332690001999) (lf 3309875)) (node (lf 106113677893777) (lf 12953559201) (lf 909419) (lf 3277151))) (node (node (node (lf 22541129293831) (lf 10603749406) (lf 22541129293831) (lf 22541129293831)) (lf 12685025453) (lf 7315529805) (lf 8389615707)) (node (node (lf 10537312403) (lf 116561118134336) (lf 10537312403) (lf 10537312403)) (lf 1387141674136010772) (lf 119311441649815) (lf 3277077)) (node (node (lf 85837127663781805736230924) (lf 16913358972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103916399665309) (lf 123709555343520) (lf 3277119)) (node (lf 55528894341157) (lf 55531042086981) (lf 16980484269) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 15033172003) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 7449862223) (lf 14020088513050138345532)) (node (node (lf 10256632915856606773254) (lf 15033983072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 9076653868811560468630) (lf 16711885015) (lf 3522847)) (node (lf 86440483642843358226989070) (lf 1564735) (lf 8707908163813707907236) (lf 3260743)) (node (lf 10846928735012479320070) (lf 47833655336967) (lf 15906709713) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 11342766245) (lf 128106595147973) (lf 2056403)) (node (node (lf 82209907356971112272592904) (lf 100067638165556) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12953460911) (lf 123709085556881) (lf 3162371)) (node (node (lf 32437673631771) (lf 15436775508) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3162411)) (node (lf 10625756967207516225564) (lf 12819226783) (lf 16712016103) (lf 3490133))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 12175328519692063703106) (lf 16712130775)) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 1531274456545656852) (lf 3211529)) (node (node (lf 981886983952621714) (lf 15436906596) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 12913153249393756454942) (lf 3506485)) (node (lf 15100813457) (lf 581699) (lf 1958123) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 125354929586206) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 7315628109) (lf 2072827)) (node (node (lf 14295474325) (lf 15436611648) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 9076770979996205891734) (lf 3277079)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 1053968771944571074) (lf 3440961)) (node (lf 88255274414894044026257412) (lf 117111747322053) (lf 201218077835342) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 16643981347) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 14027448463) (lf 139105000128700)) (node (node (lf 10671546503) (lf 1884355) (lf 10671546503) (lf 10671546503)) (lf 1581239) (lf 14564368585) (lf 3326241)) (node (lf 86441664369572064459407374) (lf 35738356211743) (lf 128108608413863) (lf 3490121)) (node (lf 127005875364007) (lf 127007486189767) (lf 130857454665904) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (lf 15637749897) (lf 7969930299079227113608) (lf 16980582645)) (node (node (lf 6493974569610265067656) (lf 109963242962996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 15101206673) (lf 3252619)) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819325083) (lf 53332555767837) (lf 3309867)) (node (lf 123705863954589) (lf 4362592317) (lf 16712016101) (lf 3539287))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 1925325) (lf 16577781975)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 837769598330101906) (lf 9002984002601856041108) (lf 3260685)) (node (node (lf 51131384569883) (lf 138553766936676) (lf 51131384569883) (lf 51131384569883)) (lf 68723570810925) (lf 6510338129) (lf 3473719)) (node (lf 417827) (lf 1728707) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 13490004103) (lf 11274616867) (lf 13490004103) (lf 13490004103)) (lf 1433647) (lf 15906480325) (lf 2056379)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 119311441764553) (lf 3244315)) (node (lf 846763051944411276) (lf 139101174472861) (lf 59930162274341) (lf 3178821)) (node (lf 125906229502117) (lf 125908377247941) (lf 1958095) (lf 3375481))) (node (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 1712209) (lf 16779231470)) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (lf 1482921) (lf 16711885001) (lf 3260709)) (node (lf 855771900802187414) (lf 11732417495893935570974) (lf 9076843046387410583718) (lf 3260747)) (node (lf 1035923583082487942) (lf 7896134315035445444742) (lf 811059) (lf 3383707)))) (node (node (node (node (lf 4630683653) (lf 92369446043676) (lf 4630683653) (lf 4630683653)) (lf 876589) (lf 8560262142083443753096) (lf 16980549861)) (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (lf 12953460881) (lf 14698602707) (lf 3326211)) (node (node (lf 120407194837147) (lf 136353804124246) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 68725718556701) (lf 3178801)) (node (lf 106113677910161) (lf 4362477601) (lf 16712016073) (lf 3277149))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 1794243) (lf 25233924200)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 52232641372183) (lf 3522833)) (node (node (lf 51129237020685) (lf 16913318012) (lf 51129237020685) (lf 51129237020685)) (lf 95509714830349899516968988) (lf 123709555343520) (lf 3391803)) (node (lf 55528357437477) (lf 55530505183301) (lf 16980484325) (lf 3506533))) (node (node (node (lf 13490069641) (lf 1597475) (lf 13490069641) (lf 13490069641)) (lf 4228243495) (lf 6376005711) (lf 68727731888189)) (node (node (lf 47832446984211) (lf 14228676692) (lf 47832446984211) (lf 47832446984211)) (lf 12819292327) (lf 136904298930391) (lf 3490077)) (node (lf 34636696870935) (lf 139100905906333) (lf 13134568226422339960868) (lf 3342661)) (node (lf 30239724216359) (lf 8412634141899923931268) (lf 16040911023) (lf 3506553))) (node (node (node (lf 9961593105863934074886) (lf 116559507521576) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941189333009) (lf 12396644407632502292552) (lf 16510730430)) (node (node (lf 1777815) (lf 117661166649416) (lf 1777815) (lf 1777815)) (lf 2039977) (lf 8255152219) (lf 3211559)) (node (lf 35736342749213) (lf 12953575611) (lf 66527500738633) (lf 3178833)) (node (lf 22542605918217) (lf 1646665) (lf 2007267) (lf 9663963152))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c2326c5ab0c99 0x1eea1bfc37f0706 0x17f433847bb8fe2 0x18cc26446718cea) (w 0x1e4e3fb87928ceb 0x1fba399c7f70e65 0x9cc17347ef8fe2 0xd7c118838b0cf2)) (q (w 0x15b24a5c6710696 0x2222b3c5670bfe 0x183c33b456d84f2 0x9c1ef494d8c12) (w 0x19ac25884b50b7e 0x253e24d86210ca2 0x5260a480ab024d 0x5440ac8313025d))) (q (q (w 0x12ec30084b292a3 0x19ac30784b48967 0xa9416c44bb8c42 0x19aa4aac0e312a7) (w 0x13324abc6210c9e 0x256e07989598c66 0x13424aec0e30989 0x7e2265c4cb0c12)) (q (w 0x21da268c26f05be 0x227a4afc8d505fe 0x21da4b0c8a70b7e 0x19ba4b1c2f705ea) (w 0x35425a49658c9e 0x25a617e895e92cf 0x257c4b482fb1115 0x6c40cd884c92bf)))) (q (q (q (w 0x25b6249853c92d7 0x25be43f84ed1105 0xd444b8c62312c9 0x1aa43e885f892e7) (w 0x1f4630d86428d53 0x25d6327835b0cdd 0x24324bbc38f0461 0x23f2486c90109de)) (q (w 0x23f648684f309da 0x1ca2486c3850cf5 0x1fc43c449798e66 0x25f62df856292f7) (w 0x22a24bfc59d0ac5 0x21d24c0c87705e2 0x260e4c082ef05f6 0x4623d6c7af0f59))) (q (q (w 0x133a08cc505061a 0x1f6c3c5450587e2 0x51c25786dd0f17 0x231427988ca8dbb) (w 0x261e327866c930b 0x206a4b3c62912cd 0x1b2c07349898346 0x2636399874c9317)) (q (w 0x255a0b9c19302e5 0x98416b498f8b8a 0xf3c259426384c6 0x5d60c98174879f) (w 0xb124c8c4930a8d 0x185c4534993854a 0x16fc338461d8c3a 0x1a7634e86d0932b))))) (q (q (q (q (w 0x244a352c6a50dbd 0x21ca368c6170c42 0x1b7e4b1889105f6 0x10bc38b87a90ef1) (w 0x17641184997844a 0x266e2ec85ea9333 0x267631183510cdd 0x1c624cfc31f0cdd)) (q (w 0x1f6238cc2250d42 0x5e24d0c72b0fe2 0x17dc2ae49a3870a 0xd74311866e934b) (w 0x1b363ea86cc934f 0x223a4d4c6210969 0x21d24d5c87305e2 0x26ae4d582f705d6))) (q (q (w 0x26b640f82f11045 0x1caa369c6a10da5 0x23dc00a49af8fe2 0x222417888ba91ef) (w 0x26ce2e286709363 0x26d63c787af0e5d 0x1e324dbc4ad058a 0x157425687bd0f9e)) (q (w 0x26ee32789a69373 0x1e3a4dec3870461 0x6c4448478f8f5e 0x6c446449bf913a) (w 0x68c46549c1922e 0x64c42649c3834a 0x16d433849c5834a 0x27264bd87d8938f)))) (q (q (q (w 0x6742a049cb895a 0x273e328850a939b 0x259238bc7170449 0x6742a249d18c42) (w 0x275622b85e893a7 0x252e4a586030cd5 0x128e25181210a15 0x275e2e382930be1)) (q (w 0x19ea4d1c1a11345 0x1a8c39a49d98bfa 0x264c152872b05b2 0x51e28c81468e57) (w 0x1d3a4edc2f91131 0x190a384c7090fb6 0x193c33b474f8c5a 0x1c4c3ea86948fb7))) (q (q (w 0xd6c11849dd8012 0xa94160435b8692 0x27863ea877493bf 0xb5a4f1c11f0a15) (w 0xd7c11849e5854a 0x1a8434f49e78696 0x1a8c3c484a88d3f 0x1a8e3d787948d43)) (q (w 0x70c10247898e72 0x27a632886148f2b 0x27ae28b80bf0955 0x27b60e185830ab9) (w 0x27be46683c11189 0x17ac23585c90881 0x17a24f8c3b50bde 0x190a125c5ef0496)))))) (q (q (q (q (q (w 0x17324f9c61b09b2 0x7d24fac5e90496 0x8c2108c2670422 0x1e2416d49f78cae) (w 0x27ee23585ee93f3 0x1ebc3b749fd87ee 0x27fe1e084a88edf 0x223c5c78b0fe5)) (q (w 0x158a34ac6970d2a 0xf0441546978c32 0x11542e647f39066 0x5da500c5eb0bde) (w 0xf0444f4a03823a 0xf044574a05912e 0x1a9c3864a07916e 0x1cee353873a8e1b))) (q (q (w 0x1cc2504c1e90461 0x277411246a78d4e 0x1c4e38982248e63 0x8c23bac775085d) (w 0xd1c11843418682 0xd1e469882506b2 0x1db21acc65513c5 0x2bc15b49dd8f76)) (q (w 0xade2e58564815f 0x1a3e348868f0011 0x1312348c7cf0e15 0x16cc4fb470b93f2) (w 0x27de1b782dc93c7 0x81a4fcc64f0cf1 0x1b52505c1c30b06 0x2cc25c46d58fca)))) (q (q (q (w 0x283e1c48680941b 0x284645481eb10ed 0xbcc1fb821113f5 0x18b432184e709ee) (w 0x15c42b78043076a 0x285627b86429427 0x280250bc2ff03e9 0xbfc10881f5044e)) (q (w 0xbcc2b8856f0086 0x284c30b8619128e 0x284e32b8a0e8423 0xd0250cc3391049) (w 0x10c50b4341869a 0x1f4627887d0869b 0x280632186191401 0xed427384f713f9))) (q (q (w 0x99c02186591402 0xbcc1a68227045e 0x844316856f0ae2 0x8be4bc82c28423) (w 0x14fa1a6c3bb0965 0x1c34102456f88d6 0x280624c84b693fb 0x285e16285f70ab5)) (q (w 0x286e2f784550bd5 0x12aa50ec2710115 0x4444cb4a1f8a3e 0x177c1184111821e) (w 0x288e24f84c89443 0x251e1a889470681 0xd0e1a183530461 0x151a512c493083d))))) (q (q (q (q (w 0x1e2c3334a278912 0x28a624385448f17 0x43403c807b0e61 0x5f40b4816d021e) (w 0x5f6330855e82db 0xc72398c7cf0f79 0x1614482431d823a 0x28ae01f81f48f7b)) (q (w 0x19b2172c26f05ca 0x35425b4a2d8b7e 0x15342e8857a945f 0x19da519c6311463) (w 0x1a7c0044a358ba2 0x28de027840c8d3f 0x1d4a4dec38b1379 0x278c33c47538eaa))) (q (q (w 0x124c2c8841c9473 0xd541a282309477 0x28fe05f8a1e947b 0x28f2520c54d0ae5) (w 0x1d543734a43851e 0x291634288548dcf 0x19fc33d85d913c5 0x15ec4778440948f)) (q (w 0x19dc2d9860d0caa 0x10bc4f087589493 0x25dc52349e18796 0x18c42e88a1312ef) (w 0x215407188be9497 0x19ac306856a949b 0x8c41c4867a949f 0x181433f4a5193c6)))) (q (q (q (w 0x38c45c467d8cfa 0xf0449b467f90a2 0x11cc2b64a539212 0x15b601e8a1c88e7) (w 0xfe21fec3b507f9 0xee42a743f9876a 0xfde1da83f68a9f 0xf721f0c3b307c1)) (q (w 0xecc1ef43dd8766 0xfee1da83fa87bf 0x27ca2e6c5ad0b99 0xc6405749f38c5e) (w 0xc662d285bc815f 0x79a2ddc5a50b75 0x6d40f241e7836a 0xabe0db82ae83cb))) (q (q (w 0xf2a1e6c3ad0799 0xebc1f543cb875a 0xfa61d783e887d7 0x173a0e5c1b30395) (w 0x16a42a545a78b4e 0x7360d981cc8a97 0x25d20e7c1b3039d 0x187c15b45bd8c46)) (q (w 0x173e3148a2e856f 0x27da4b4c63d12d1 0x187c527497581c6 0x8ae11589f093ef) (w 0x252a4a7c43f129d 0x1a6c004494b8c9e 0x1a4e34980088d37 0xe2004c6990011))))))) (q (q (q (q (q (q (w 0x1b0405340398d56 0x1a663878224814f 0x892355c7110449 0x1c6c12242258e2a) (w 0x99638e8264848b 0xaba360c725055d 0x1cf418742af8e4e 0xc3e39f830e8e1f)) (q (w 0x10ba388c771085d 0x1ddc21747158ee6 0x1c763bc842e8e37 0x1142217c77b085d) (w 0x1ed42a544518efa 0x1c9e3dc854a8e4b 0x152a39ec7b30a95 0x1ec42a5473f8f6e))) (q (q (w 0x17e63e985f88a97 0x19323b8c7e90c99 0x1fac32647738fda 0x19363f1864c8eef) (w 0xc3a387c7f70e1d 0x1fc4228430f8fe2 0x17e63f885f888a3 0x91201cc7cf0071)) (q (w 0x1ebc37242458f9e 0x29e3d780a68dcb 0x1afa370c7550dc1 0x1d5413246bf8eaa) (w 0x1d163f2874484cb 0x1d8237ec7e50df9 0x1f9434c47558fca 0x1c463f287108d33)))) (q (q (q (w 0x19322a5c7e50a95 0x1f9c379464d8fca 0x1d863f3879a8de7 0x1aaa349c7e70d25) (w 0x1f9c38a46ab8fce 0x1cf63f3873c8e2b 0x1bd2362c7d50d89 0x1f5438046f58faa)) (q (w 0x1d663ea87588e03 0x1c923b2c7d50ec9 0x1f2c37b47258faa 0x1d6e3e5875a8def) (w 0x1d9a35bc7cb0d6d 0x1f2c00447678f96 0x8963e582248013 0x1b2238dc7cb0e35))) (q (q (w 0x1ea43ae46c98f52 0x1de63d487828ebb 0x1a6a3bdc7a90f41 0x1ea438e469b8f52) (w 0x1d263a587488e3b 0x1bea35ec74b0d79 0x1d2c36d46fb8e96 0x1c163a587048db7)) (q (w 0x1d0a358c74b0d61 0x1d2c37747438e96 0x10e621c80148ddf 0x521dbc3b70029) (w 0x217c00a43b38766 0x1df647980148e97 0x521d5c3ab0029 0xee400a43b5876a))))) (q (q (q (q (w 0x10ce21980148773 0x5221fc43f0029 0x23ac00a478390f6 0x1e8646d80148f37) (w 0x523d4c8df0029 0x23ec00a47af9186 0x1ece47180148f63 0x523dac8ad0029)) (q (w 0x239c00a47b791de 0x1f2e44a80148f73 0x110200ac8290029 0x3422040138026) (w 0x460088440801b 0x1cfa220c1b90e4d 0x6e42a547278372 0x1cf60dc873c8a97))) (q (q (w 0x253a392c1b90e49 0x18d44a54435886a 0x1f3e0e18a168e7f 0x175c008800d076d) (w 0xe823e9c49d129a 0x1f561b78955131a 0xb023f1c1c30abd 0x1f4a3f2c1c3134a)) (q (w 0x12ec24d85ad0b8a 0x20ea3e9c621096a 0x240a3f3c32d065e 0x107a3f4c5850b02) (w 0x1f923f5c59907a6 0x23da3f2c9af0f76 0x250c00680110026 0xdbc07182d88fdb)))) (q (q (q (w 0x7ac31c85768fe3 0x1fde39d82d883d7 0x20a62e0848d0bd1 0x18fa42fc2530cdd) (w 0x17aa43dc0bf1396 0xe4244ac5930ba2 0x193c3ed867b04ee 0x1a423d8450915b)) (q (w 0x1a62db8521077e 0xefe296852b0e39 0x2422228c4870a79 0x1b7223dc9370afe) (w 0x1f52290c3c900ca 0x8bc4aa45b7865a 0x1b761b7822f854a 0x15d42e181e913c5))) (q (q (w 0x18c42e888950cf2 0x19ea3eac59b0a9a 0xa3411848c38c9e 0x28c089428d852a) (w 0x6d40d982048147 0x213c0cf88128227 0x20140d3882291b7 0x237e15682d8834f)) (q (w 0x812471c6910fb9 0x18cc46148e783ce 0xddc110837a91d7 0xe041c2884286ef) (w 0x23be329866e86f7 0x1eba1f6c3ed0ce9 0x23ce00680110026 0xea247dc1e305b5)))))) (q (q (q (q (q (w 0xeec5064943870a 0xde411287469297 0x941ef47478606 0xeb4254494f88b2) (w 0x26962e38986931b 0x250a4e5c5c706fd 0x1f0c18c49f1832a 0x8e42238a0d8e22)) (q (w 0x169450644478b4a 0xa2434c871e941b 0x287600f855e942f 0xc623bfc7110efd) (w 0x17443ed4a2f8472 0x29561c688c2949f 0xb7252bc5a90ab5 0xb5a52cc25b04b2))) (q (q (w 0x6cc1034a5b84b6 0xf1c3504a5d836a 0x67e0cf894294bf 0x188c530c3510599) (w 0x234417488ba94c7 0xd441a7883a94cb 0x299e3ec863e869f 0xde22d6c5ad1395)) (q (w 0x17442f749cb8616 0x28760e28a1c94d3 0x29ae311835b0599 0x1f7634887dd0c7d) (w 0x157a536c2e910b9 0x1f22537c449089e 0x29c62d28a2f0e32 0x29ce4a2897311a1)))) (q (q (q (w 0x19f253ac44f0ab1 0xfc42b94a778ba2 0x157a53cc5d10b22 0x169452b4a7b8b72) (w 0x29f6332855e94af 0x1e6a53fc01d040d 0x2a0600680130022 0x1412541c5d10d01)) (q (w 0x1f7a542c49909ae 0xa3c1184a878ede 0x2a2e03581449513 0x235a469c8d311e5) (w 0x1562479c6890d06 0x1f6a546c5a50b52 0x7741734a8f8bae 0x2a4e14b83a89523))) (q (q (w 0x2a561c28195148e 0x1c5a54bc01103e9 0x15d213ec27d0506 0x1eca0f7c5d503de) (w 0x2474009800d0022 0x16f44de867a923b 0xdfc5234a998c9e 0x156c2f986669537)) (q (w 0x1eec11c8235046e 0xdfc51c4a9d8fde 0x102251cc297051e 0x171c3384a9f878a) (w 0x16442e88a1a9543 0x1072551c5d11472 0x1fb2552c59107e2 0x19b2553c4850916))))) (q (q (q (q (w 0x9dc5284aa98ca6 0x2aae2de88eb0fb6 0xf7a556c5d50af1 0x18342ba4aaf801a) (w 0x2ac62c785d10cee 0x2ace33b860d0ae5 0x163c55885d10422 0x1c2638483a09563)) (q (w 0x2ad624c84d90969 0x107a544c2971511 0x9cc0fa43d187a2 0x153a139c5770ae6) (w 0x8c20a454f8b62 0x269c41145b1883a 0x2ae625083b6956f 0xa444f18a0f0461))) (q (q (w 0x175c4fa4a0f8532 0x2af62ec86789577 0x2afe2ec838f0cf1 0x190a507ca0f0bdd) (w 0xd6c4b84ac18c56 0x263446e4ac3957e 0x1efc3c784a8958b 0x2b260fc8218958f)) (q (w 0x2362565c3e3080d 0x2b361d783ad080e 0x2b3e2e885910ae5 0x15d253cc63314f1) (w 0x18ac108c5730422 0x2b4e056812e95a3 0x2b5600486cf01cd 0x19aa56bc63513f1)))) (q (q (q (w 0x2b6e30f8ad98b7e 0x28e2257c78f095d 0x133251cc6310ba2 0x133256ec4e101e6) (w 0x2b2c2644adf81ee 0x15c1db45378a6e 0x18bc25084cc80af 0x2b8607184c29597)) (q (w 0x2b8e34787570795 0x18b42c4854d0421 0x2b9631588c28423 0x17c2573c9731119) (w 0x13744c84ae98926 0x2bb627e84aa95d7 0x2bbe0da81b705ad 0x1852578c7330fad))) (q (q (w 0x5a2579c6190a9a 0x1efc373876f0a6e 0x23a44f685830f82 0x132443c83f915e6) (w 0x1a2447a862f05fe 0xdbc0c383b1075a 0xa94161416991b2 0x13241f888ec830f)) (q (w 0x14de27185070c5e 0x3640b4854111c9 0x1334079884701fa 0x10ec08585370c5e) (w 0x2bc45585070a12 0x12d2057c4e70572 0x186c085c4b1004e 0x2bc17e88c082d3)))))))) (q (q (q (q (q (q (q (w 0x2bc17c8892815f 0x14de0d88540815f 0x2632579c1a50a81 0x2ac1d5498d8a2a) (w 0x47c3f8884695eb 0x23044498361054a 0x1cec18982fd05f2 0x19bc33582530f2e)) (q (w 0x211a57bc5090c2e 0x2bdc26280e3157e 0x19bc12983130462 0x23c41d786170cd6) (w 0x1a1c4604af78a12 0x2bdc57cc8f905fa 0x2bde45580af11c2 0x209c40482870b6d))) (q (q (w 0x6740d281af108e 0x2304449887902f6 0xbf417c82ff0a82 0x2bc4708af711ca) (w 0x2bdc47240af9156 0x2be31580af09ea 0x19f257bc9b50585 0x2bf61c18afb8bb2)) (q (w 0x9e633e827902f1 0x28f257ac0d315e9 0x19bc4788aff95fa 0x2a6a580c8f90a12) (w 0xb0c18f86710b8e 0x23c425687910d4e 0x2bf41184b03875a 0x5641d5807311e2)))) (q (q (q (w 0x68c090812306ae 0x2c0c05980bf104e 0x188c46e8893054a 0x23e458085fb0c42) (w 0x48617d887880e7 0x11ca039c68300e5 0x268c1c2867d092e 0x13144ae80d9108e)) (q (w 0x482580c3af0f26 0x1dac2038b058b0a 0x23642a184771602 0x150427084f311c2) (w 0x23940d883ad075e 0x22ac05788f500e6 0x259e276896680e7 0x1e4c580c7d70c7d))) (q (q (w 0x124c26e853c960f 0x2c261e988d889bb 0x16fc474857f0ab1 0x2c2e1d883ad0b6a) (w 0x176433b863111d9 0xc4c1298231161b 0x1424478866f0cd6 0x150a588c8f9161f)) (q (w 0x13842664b13892e 0x1fc416c88e101b2 0x48c4564b1586de 0x25ec25680bf104e) (w 0xeb44238b150e6a 0x22ac15288c10a0e 0x13cc2bf88d8962b 0x674413854110f6))))) (q (q (q (q (w 0x2c561d68b15023e 0x224a58bc49311b1 0x188c46e88e9162a 0x2c442fd86210c3e) (w 0x23d447c868911ca 0x2c4603988c1015e 0x2c4258cc3af12b9 0x23d403988c10d0a)) (q (w 0x18c45414073815e 0x17741f78572815f 0x16042ae43ef8c62 0x2c463188a349507) (w 0x239258dc64f11da 0x256a58ec8c10d12 0x23e24adc49909b6 0x1d44a84b1f8d0a))) (q (q (w 0x23c41d58129001a 0x256426480ad0ade 0x1d63198add09c2 0x69409480ad12b1) (w 0x18cc2708add00ea 0x6940ce812880eb 0x1d4250856f8a82 0x2ac2b7407589c2)) (q (w 0x23e203ac4e100ea 0x2554342889312e2 0x13124a8c36f0e76 0xc4c07189510f2e) (w 0x6940ce812b108e 0x1d603a88e1075e 0x16c204858510f1 0x25461d683af008a)))) (q (q (q (w 0x150c24684870019 0x2c74460807511e2 0x4a590c0731156 0x23c42a1848d090e) (w 0x2c7403a8b210756 0x1d645580731182 0xeaa58ec5d70cf9 0x121c590c013001a)) (q (w 0x28b630f8a2c9647 0x2c1431f4b2591d2 0x2ca605f82c2964f 0x2cae472868311f1) (w 0x4a60d1819b0251 0x16144a88a870c7d 0x4a4084805d11b2 0x161420441298756))) (q (q (w 0x133a1d5c3ad075e 0x70c54149518c6e 0x9ca541c3b1075a 0x2cb631b83f10a9a) (w 0x2cbe54187bb14cd 0x2c22598c24f03b1 0x2c402284b70756 0x18940cd81290212)) (q (w 0x1314474884701b2 0x1e4c3b78a831632 0x1f643eb87df0f76 0xbd44498af5075e) (w 0x19f42e888ec8253 0x238458c8847070a 0x2c263eb879309b6 0x2cce31e854309f1)))))) (q (q (q (q (q (w 0x2c2c59ac3570ce1 0x263428b88f9104e 0x6b459984e111ca 0x102423b804f1012) (w 0xebc1ff8585080e 0x1f7c3b787bb075a 0x25ec5848ac511ba 0x17ec3374b0b8fb2)) (q (w 0x193c1c288c306ae 0x2c6447c8827108e 0x2394470898d0a2e 0x2c2c46c84f309ca) (w 0x25ec58488dd158a 0x4843eb87930fb2 0x4a609481209613 0x18944748a830241))) (q (q (w 0x4a44708499096a 0x224c57a87d90f76 0x2b12094cb0905ea 0x68c47288270a2e) (w 0x1412562c8dd0362 0xd5c33745058c6e 0x23e44138af58c3e 0x1504472898d13d6)) (q (w 0x2a0c2fc88e90c8a 0xbec4498879054a 0x2c243dd83b105ea 0x1cc0948ac511ba) (w 0x1d43ec897b1156 0x263627685408253 0x2bfc4b24ac58362 0x239434188f90c42)))) (q (q (q (w 0x2c5a585c8f1158a 0x151c17d88790b0a 0x12345914b178362 0x13cc58288d89647) (w 0x17ec4b24b05962e 0x23c457e8b03147a 0x1a0c47c89731126 0x23b451c83a89607)) (q (w 0xd5c33885c706fe 0x2c0c05f88270346 0x23e44b98893054a 0x237458288e50d06) (w 0x23c4094863f1616 0x12da03ac0751156 0xd54336412987a6 0xb621aac61f0c9e))) (q (q (w 0x172c1aa466d86ce 0x2c0e189866e86ab 0x19aa3fbc7f70f2d 0x2c0c0964b058b8a) (w 0x1aa2581c64f0c2e 0x2592585c3b10c8a 0x1d447a8b178c2e 0x2cde3278abe9667)) (q (w 0xc4c4f3812f0c56 0x23d44788b031666 0x1312581c07300ea 0x167c5604b33875e) (w 0x1aa439482c29673 0xec4152832d017e 0x185c27884b49677 0x19aa055c0b10156))))) (q (q (q (q (w 0x2ac46e8b3b0c8a 0x94c17c88930c2e 0x46c41382f906c2 0x2c62055c8c10626) (w 0xa943f887390d46 0x211c095835d1126 0x2ae46083130156 0x238405684e71595)) (q (w 0x2c0c58b82fd0156 0x1d447a80731156 0x2c657c88e48157 0x2c233ac3f30ce9) (w 0x2ae03a88f50156 0x19ea058c8f112ed 0x23b218dc31b062e 0x2c8a4bbc62b1562))) (q (q (w 0xc6c0954acb91e2 0x2b2c2a289d3034a 0x23d403984f50c56 0x190a039c0ab00ea) (w 0x2ad203ac62d0b1e 0x10426640ab8c36 0x18bc32140418992 0xf742b4412b8c2e)) (q (w 0x2c0e01f84ce95f3 0x2ac2591c1970a81 0x26544744ab18c5a 0x2b462e88ad09677) (w 0x4a259ec49313a5 0x142409641298c4a 0x33c25a45098ca6 0x2cfe24c84db0c42)))) (q (q (q (w 0x171c4b285fb1535 0x19c447886891182 0x1a0c58d88f89683 0x178c1d44b1b91ea) (w 0x18fa5a1c67d130e 0x25dc58d4b458b0a 0xc4c587812c9637 0x3c31085090cde)) (q (w 0xe3c0bc412d80e6 0x49c042819d01de 0x3c478831306b6 0x209c46e80bf1126) (w 0x2fc44986230cde 0x2374413800f0a12 0x187c474408591ca 0x2364008857f161e))) (q (q (w 0x150c2438493091a 0x2c6431f8847033a 0x1e1c4bd87930fb2 0x4b446e8085095a) (w 0x23d403983ad11e2 0x2c6c47288ab12ee 0x17841af8670810b 0x19dc2a1812f0162)) (q (w 0x224c4748b150636 0x17ec2fe86230c3e 0x2140d28073001e 0x23d41c98b1b11ca) (w 0x2c344f340b192ee 0x23c4058864f12ca 0x2c242a040b1810a 0x21e42c08b3a81df))))))) (q (q (q (q (q (q (w 0xd5c07782fb0c7e 0x25dc47a80b11182 0x239404281a51156 0x263446e40b19636) (w 0x239404281a50162 0x183c33740859636 0x3be3198aaa8163 0x4b6270800f0add)) (q (w 0x3d4096850712b1 0x1cc04288e109c2 0x2c7c042cb1b11ca 0xeaa096c97711ea) (w 0x141e2c2863f150e 0x1426022805510f2 0xb0c0678339104d 0x12b444988dd054a))) (q (q (w 0xeb408480b305ea 0x3d459988e08adf 0x2c242b74a8781b2 0x1a9c4bd8793150e) (w 0x18fc3f087d90fae 0x142409081b10b0a 0x142627985368243 0x4b4460812111b2)) (q (w 0x2c6c472808511f2 0x22ac4bb88f500e6 0x13cc59388d880e7 0x6742a140859612) (w 0x2574566884708ee 0x1f5c3ef87930ede 0x138447083af0c7e 0xb02090c8ab09e6)))) (q (q (q (w 0x19ac0dd8b0b0e52 0x187c2df831f0aca 0x15f458f82a5132a 0x15fc47488ed0a9a) (w 0x236404288c10242 0x224a042c8ab09e6 0x161443c808505ee 0x21627988d90242)) (q (w 0x4860d886851181 0xd6c574826d0bd1 0x48447c89950b7e 0x141a096c8f10926) (w 0x202409688d9009e 0x4b617b8879035e 0x2b2a136c64f15b1 0xf4c25943af8022))) (q (q (w 0x4b42a0450781aa 0x6bc2a3412d810a 0x2b3402784771012 0x23b21d5c8d90756) (w 0x211a096c12d0b0e 0x18fa2b7cb19033a 0x2144b648098b02 0x1f240908318908f)) (q (w 0x72a090c4230df6 0x11dc2a381210756 0x15742ac8acd047e 0x1f643ef87bb0ede) (w 0x211c46c857f0c7e 0xeb4002812d11d2 0x1615c80850762 0x2aa2090c0111641))))) (q (q (q (q (w 0x23c41d7412d8b7e 0x23c409041cb890e 0xeae13485ec8243 0x4a21d7c0b30211) (w 0x272431f4129893a 0x211e02281088847 0x151a4e4c57f1649 0x18455288e10ade)) (q (w 0x23a4541887911da 0x272446c8a2d0926 0xc7c32e88f911b3 0x1f6416186450c7e) (w 0x1a9c3c986a90e62 0x1e443c3878d12f6 0xec41d680b3095a 0x23b646e8893054a))) (q (q (w 0x12b43c6873111b1 0x54a46cc8dd075a 0x2fc41389c9834a 0x18fc58588d89507) (w 0x1e1c4bd87930fb2 0x1cc1d68a83095a 0x23b446e8893054a 0x23664558085000a)) (q (w 0xeb61d68af70959 0xeb405f8af3104d 0xa9404288d9063e 0x237400288931156) (w 0x1a1429b88c0800b 0x16042800511f2 0x126c1d6c6550a15 0x14f2002c00500e6)))) (q (q (q (w 0x11440908827891a 0x19f2002c085000a 0xfc42bc408588da 0x127c02041218c6e) (w 0x23662be864288db 0x150246ec0730759 0x2b343b587930ade 0x236446e849f11c2)) (q (w 0x11dc00288f51156 0x72c29e84930a7a 0x1824285456f8a7a 0x142a3b5c0730c0a) (w 0x1dac2b785fd0c02 0x123429e80730396 0x1447a84f50a7a 0x1ce19782c0800b))) (q (q (w 0x2ad20e5c4a10a09 0x2652250c61b019e 0x12142f7450586ba 0x1dae3198b368adf) (w 0x13222edc5db0bd5 0x13bc28348ab87f2 0x23d40028b2a8a0f 0x23945a088d992ee)) (q (w 0x2bfc4bb88f5000a 0x239447886891182 0x23644bb88f5000a 0x236624f84cc800b) (w 0x184c2b48b310ac5 0x32409448dd8c02 0x23862e185668253 0x9b2476c61f12f9)))))) (q (q (q (q (q (w 0x1884258426d8c3e 0x25de31a8a5491e3 0x23d24bec2870741 0xbc443c82f3165e) (w 0x224e00282eb1126 0x2304342826d11f1 0x1417988f505de 0x224e44988e991d2)) (q (w 0x21e4449858111d1 0x1417982f111ea 0x18d41c682e690f3 0x10c42438aba9127) (w 0x28b452185ea91d3 0x4c3d44a438b7e 0x24464888011001a 0x132c26683f51571))) (q (q (w 0xa2c2f54a558c6e 0x2a0e33889e70baa 0x10ba543c6310ae5 0x2a12552c44f09fa) (w 0x18c42bc4a858c6e 0x762554c5d10af3 0x159434b824d0052 0x16fc4ca866b0c1a)) (q (w 0x1a5e1ae88248053 0x1a7a0f5c54d03d5 0x273a555c0b90182 0x182433d4ab5893e) (w 0x12240084ab98c1e 0x26f456b4abb8906 0x2b3618882309597 0x2b5e337866b04a6)))) (q (q (q (w 0x2b5256cc6331445 0xb1c15282a90042 0x7aa56ac4a70586 0x23ec0e641eb8b1a) (w 0x1c4c34d86f501ca 0xdc2624ae98e2e 0x1f5c39d879305b6 0xfa257fc0e50fc2)) (q (w 0x6dc0394b0988ba 0x1a8c26140738366 0x1a8e4aa80e30e72 0x133a585c68710cd) (w 0x1a1442e4b0d81ee 0x6cc1e0855c961f 0x1a144374b158372 0x2c6e344885c9633))) (q (q (w 0x156a587cb0f10e1 0x17645654b1f8b6a 0x89c436868510e2 0xbb443782e910ba) (w 0x125c0d780989643 0xd041ad8b0e8133 0x2c84176886f10da 0x2c3e21184aa8683)) (q (w 0x21bc342897110e1 0xbb6536834105da 0x9ca1a0c5c5130d 0x2cb443442738c6e) (w 0x16142c0886110d6 0x2c02536c57d10ae 0x2bc416d4b018e66 0x2bc60db81b50c7e))))) (q (q (q (q (w 0x3400880130e95 0x6bc24b85468e97 0x44c14387ff1643 0x4b411847dd8fba) (w 0x17a416481d70baa 0x124c2a685bf0aca 0x1604430886b10d2 0x21743ee857d0b0a)) (q (w 0xbdc17a886f10ae 0x4b6311886d05f2 0xd9c0ebc0af10d5 0x1cec2fc8aef0c8a) (w 0x161431f87e10fb2 0x6e40db82f710ae 0xbb442d84f310c2 0x4b609684f510de))) (q (q (w 0x1744164c63113f1 0x219c17a8b1a85db 0x4b617c886f025a 0xf723eec36715dd) (w 0x163c43547ff88ae 0x6e40db85f89637 0x2c9e343885c964b 0x2c62595c5d110d5)) (q (w 0x4b6096887105f2 0x4b609682f510b9 0x15ba556c1e91559 0x1974160456f8bae) (w 0x2cb658d8ac08cbb 0xfda597c2db10b5 0x2a1c2ba848703da 0x18c42e88a390bde)))) (q (q (q (w 0x21a42a6868510ba 0x16142bf886b10ae 0x15f425e886d10c2 0x2c9a598c68310ce) (w 0x27645604b2785fa 0x13d44f283670c56 0x21640da8b2710ce 0x2cf24eccb1b025a)) (q (w 0x1a0c4338b2789e6 0x21bc16d80e3107a 0x20f60db81b513b2 0x1f64592864503ad) (w 0xd9c41e8b310c7e 0x75e4ec886f15de 0x1cd44d7865d1649 0x21640d981b703ae))) (q (q (w 0xbbc42e41d7825a 0x19760eb885b0d0a 0x216c32e82f310dd 0x2b6c43441d783ae) (w 0x20f632288710cbb 0x216a32ec5810cb9 0x68c17783a90fba 0xe6c05f885d103a)) (q (w 0xb04162827b063e 0x1f8438686a70226 0x21c40d9865d0c7e 0x1aa4322873303ae) (w 0x4b442c81b9036e 0x216c1cb89e48fbb 0x6d417d82f110ba 0xb041cbc12d10b2))))))))) (q (q (q (q (q (q (q (q (w 0x6dc31f87e10d4e 0x276609688590366 0x2184592c4f31321 0x13cc5124b318afe) (w 0x20f42bf886100c2 0x20f62be84ad0776 0x21ac43485bf1505 0x69459288610afe)) (q (w 0x219c41e80bf103a 0x15f417d885d0d12 0x21b43ee885713b2 0x1aa439981d710e2) (w 0x4b442c81b9036e 0x20f618f89c68fbb 0x9422c8a2d07c1 0x21ba1f0c4a502b2))) (q (q (w 0x193c32e47dd8fba 0x21a232ec2fb10ae 0x193c51681a51662 0x21724ecc68910ce) (w 0xc7c40e89d90cba 0xb14160863f017e 0x6dc3ee87290fae 0x21640eb88710366)) (q (w 0x21a232ec86f025a 0x215a3eec581145a 0x18fc18f87dd072e 0x21640d981b70582) (w 0x1f643228397825a 0x25ec39d86a70d52 0x21bc32e87910f0e 0x75c43881b9036e)))) (q (q (q (w 0x218458a88688373 0x6dc4cf82c08cbb 0x1e1e09688590366 0x1cd42c187bb1629) (w 0xd9c1088aef10d2 0x218443582ed0ba2 0x215c58d8ac109ee 0x21c40dc861705fe)) (q (w 0xbcc42d421183ae 0x21720dcc1b90422 0x2cc1a6421185fa 0x21c43108b2c869b) (w 0x6e443184f103ae 0x267e4d78a668fbb 0x28f24ecc4ed1399 0x290c5168a838bb2))) (q (q (w 0x21aa521c86d0c9e 0x75c4388b2d85da 0x422577caef06ce 0x2c425a4b3180c2) (w 0x2cb2058c62109da 0x21744c385c706fe 0x2c44338b338d12 0x264c16080b3063e)) (q (w 0x6dc5778735135e 0x218c31081b310da 0x21bc0eb88710372 0x1f7609688590fba) (w 0x2074196853710b9 0x216418f80b1019e 0x230a058c4ed025a 0x25944ab8253137a))))) (q (q (q (q (w 0x21c4310886d0c6a 0x216c0dc886303ae 0x190456841b98fba 0x163c56841d78bfe) (w 0xd9c16e885a8c83 0x256433d80d905c2 0x219431781b509be 0x2c2c30085fd0372)) (q (w 0x216403987290e66 0x1ce30b8871025a 0x2192170c5831629 0x19723eec1b909ce) (w 0x190c2be85970b3e 0x18bc39687310fba 0x197603981b910ca 0x1c344f283950225))) (q (q (w 0x218417087c10e76 0x165c2cf885b10d2 0x139c32182f30afa 0x6dc0da865d0582) (w 0x6e4432862f0366 0x216417f885700e6 0x2c6c4f94073825a 0x6e4432807310c6)) (q (w 0x2bcc43340738422 0x2074039886f0d12 0x6cc0db82c5017e 0x4b442c862110c6) (w 0x297447188088227 0x11401d885714da 0x133c08482fb05de 0x1cc43781b910ca)))) (q (q (q (w 0x2bc417d8a6c8077 0x36407b80f510b6 0x21bc0dc88650076 0x44c42e81a300e6) (w 0xb1405980bf103a 0x4b442c81b3036e 0x187c43486010bf6 0x1d2a01dc62110c6)) (q (w 0x15fc58a411390da 0x21aa108c07310de 0xb860dc886514f2 0xe5606c80f7165d) (w 0x1cc410882e110c1 0x21a42ff803b0e5a 0xee31088630c3e 0xe520e5c0ed0395))) (q (q (w 0x6e443281b7036a 0x181430784cc85c3 0xe560dc88650f0e 0x2cb2267c36705d9) (w 0x26bc1ca465d86ce 0x21640da89e50e6a 0x2cac33b41b5825a 0x6d442d863b0c9e)) (q (w 0x197401d81b910ca 0x21bc4368b32836b 0x2b4c4e4439580e6 0x2fc3298651103a) (w 0x219c05888630f0e 0xb04059831f072a 0xb8439a89af058a 0x6dc01d81b501e6)))))) (q (q (q (q (q (w 0x21640dc88650366 0x1f641cb403b825a 0x1f043dd873b0d4e 0x290c32788690422) (w 0x1cc437868910ba 0x136c43184e110ce 0x219401d84e510c2 0x174456540b18372)) (q (w 0x161c435412d8b8e 0x1f643dd821110d2 0x15f4039886f0c7e 0x218c27288610162) (w 0xec0dc886509b6 0x2c627085408077 0x21c20d9c3571365 0x1cc58c403b8076))) (q (q (w 0x18944a741b58076 0x6de25a81590966 0x11b433b85d107f1 0x1234089865515b2) (w 0x138457585451452 0x21bc34188670362 0x6d442e803b00e6 0xee0dc88650c66)) (q (w 0x1c92039c3b10e4d 0xec422041138762 0x6e61d8854a836b 0x261a108c3b10e79) (w 0x13bc09442e18c2e 0x72e27281ca8253 0x2a920cfc29f033d 0x164c556429f8b4a)))) (q (q (q (w 0xe5e0bf85b6872b 0x2a621d8c43d11d1 0x18c4551443d8c6a 0xa630c80288883) (w 0x1102290c0bd0a41 0x146c52f4437886e 0xa62cb80288883 0x10ba2a5c581125d)) (q (w 0x221a2dbc50d0a26 0x20f43f1465d8f7a 0x1f64392c7bb0fca 0x1aa2393c57f0c7e) (w 0x724162473d836a 0x1d2e01d8ae28393 0x16da3c3c7930985 0xec4ff84ad1556))) (q (q (w 0xc0c18282d68f7b 0x1f764998a80860b 0x17641298ad7148d 0x24cc4b2866b0fb6) (w 0x13a429e481d8c9e 0x138459048578926 0x216e17588be90b3 0x1e94297485d914e)) (q (w 0x134a431c71510c3 0x12a2432c633093e 0x1d2c21788678a1e 0xb6a434c03b0d3e) (w 0x30a435c0df055a 0x21b601d868f0d86 0xf94260845f0815 0x21c611a81ce90df))))) (q (q (q (q (w 0x130a471c2850901 0xf7c25c48e9960e 0x24ce2ef857887bf 0x2882340c5df0d01) (w 0x253e318857b0b5e 0x261e06f80e510d9 0x150a4e4c63309a5 0x135447849f3891a)) (q (w 0x290e3dd87ce9443 0x54c13a82511599 0x5460bb817502a2 0x5b20bac76907d1) (w 0xec088416d8076 0x94601d868e8223 0x1a4a004c03b0011 0xec34f468f8076))) (q (q (w 0x1a5601d86948d27 0x1c5a34dc03b0d35 0xec38c469f8076 0x1c4e01d87128e2f) (w 0x1aaa34cc03b0d31 0xec11246ab8076 0x1c6601d8996844b 0x285a13ec03b04f9)) (q (w 0xec53849978076 0x1d1e01d8746942f 0x2aaa52ec03b15a9 0xec5744a5f8076) (w 0x13c426d891e8077 0x29c638181e494db 0x10ba53cc2f1117d 0x9443564a8194be)))) (q (q (q (w 0x73434d86f89533 0x2a9631587da9547 0x4c00680110f71 0x1a4c21749299252) (w 0x11e41f284069557 0x2b360e182c4955b 0x151a541ca8313f1 0x562568c1b109c2)) (q (w 0x2a8a569c25504a6 0x2b5616082c3003a 0x164146806f012d 0xf9c52f81b4812f) (w 0x262e347898a851b 0x2b8e113822d06c1 0x1dd2574c09d10d9 0x2ca2577c5270a4a))) (q (q (w 0xef45554af1865a 0x287c25480bd016e 0x12ca583c3e707ca 0xf561ea80d309de) (w 0x15ea585c5f713d9 0x2c044aa4b1583ba 0x2c6e2c385749633 0xfa2594c1c30415)) (q (w 0x1f82595c7750eca 0x19e24fec80913fa 0x1a4c0ba4b2d8c62 0x16cc318867682eb) (w 0x126451045af8b5e 0x16be2d7893a8b67 0x82a455c0411155 0x2a64028493b8382))))))) (q (q (q (q (q (q (w 0x2a661b3867c9443 0x130c25580d9075d 0x2cbe0d78b24875f 0x19e2581c0431605) (w 0x6ec16342df85be 0x15644ee84069667 0x25e64bc82c093bb 0x25e259dc1c30581)) (q (w 0xf0425649798386 0x2d0615382c0967b 0x9f2433c3c110cd 0xa0c1054b478d36) (w 0x1dfc2404b49837e 0x7141e4855c8eff 0x1c4c0f186949697 0x2d3e01b8692969b))) (q (q (w 0x102a08ac3090229 0xa8c5484309809e 0x1a9c38682c1040a 0x27940fe82c09523) (w 0xd9c0ee89e496a3 0x2d56060869496a7 0xfa401780370411 0x130401a8ae896af)) (q (w 0x18fc3eb879311d2 0x7141054b5990f2 0x11842624b5b8032 0x2d7e3a584a896bb) (w 0x10bc1e584fd0951 0x9c40fb4b618ebe 0x224c1c68179007a 0x26ec49f4271832e)))) (q (q (q (w 0x29d42544b63906a 0x1b043544a75878e 0x2072111c5ab0446 0x22dc49b86230c6a) (w 0xd761ae896496cb 0x148a5b3c4ff0d51 0x1f6a5b4c71b0f3e 0x293a5b5c5d10c62)) (q (w 0x10a42914a4f8c72 0x1da43d18b5716db 0x17441c6867c96df 0x2dce45f885516e3) (w 0xfa2111c5a90445 0x2dd63b4842f10ce 0x20925bbc3c70951 0x1a5a5bcc82305d2))) (q (q (w 0x2aec239435186a2 0x150c33e811f092a 0x16bc0d089a302ee 0x82c12c81e68343) (w 0x27cc0064473840e 0x3ec33e87af0bae 0x65c138838d01f2 0x22a44658825108a)) (q (w 0x1c4207cc5af09f6 0xdc103427188c2 0x17fc16f857a8d2f 0x18e415882cd0bfa) (w 0x2dee1c282ec85bf 0xabe0e7821d055d 0x2df645b85051045 0x8245bfc21b03cd))))) (q (q (q (q (w 0x2e062398871039e 0x86c11d837d0741 0xdf643881cf043a 0x235a5c1c0a30e1d) (w 0x141646688250a0a 0x2e025c2c7770d51 0x1a3c34d86ff0df2 0x10f62d7843c970f)) (q (w 0x2e2610388710411 0x2d0a5becb7d117d 0x24dc0ca83850c46 0x6561a78833109e) (w 0xd3e00d84030e95 0x229a5a1c5bf13ed 0x2e2e447884112ee 0x20ea5c6c32d058d))) (q (q (w 0x2e3e411881b12ee 0xb1c121c2430631 0x54c08e8a889723 0x148a5c9c3570752) (w 0x1f2418c4b95885a 0x2a541a98a46972f 0x2e665898802952b 0x187c32789610cd5)) (q (w 0x11ca4b0c89f114e 0x9645cdc6ab0dfe 0x2e7e103820b173b 0xb1a5d0c683114d) (w 0x22a25d1c32b038e 0x2e9e06f8ba585d6 0x2dcc311835d171d 0x21e40ba8b6301ba)))) (q (q (q (w 0xd763c984c1006a 0x21e41ae80df02e9 0xd763c984c1006a 0x20845b1c4f315e5) (w 0xd7444e8b73940a 0x23a421485110a1e 0xf242a8863f0fae 0x25dc424435d8782)) (q (w 0x124c20a4b8f915e 0x2eae2798ba98b22 0x2eb61758a071172 0x193c4d382eb1045) (w 0xf8c1dd8bac975f 0x18fc3eb87930982 0x27344224bad8aa2 0x16444284bb1930a))) (q (q (w 0x2c94249819d082a 0x2dac4824bb389e6 0xf041dd8bb59766 0x2ee65938a4c976f) (w 0xb3c5708bb714a6 0x12b42a883e3175a 0x130447487d912f6 0x2eb631f87d70f26)) (q (w 0x193c3378abf06b5 0x21325dbc5af0c46 0xbac45a8ae11586 0x24b4492864f0c62) (w 0x18fc3eb8793175a 0x2ea44504ac38b5e 0x227450284f307c6 0x1e4c26083bb1586)))))) (q (q (q (q (q (w 0x25ec25685510fae 0x20d2561c63f0fb2 0x13cc5928ba9034a 0x2eb417588ae975b) (w 0x2eb61e083e30776 0x19541c78a971491 0x174433b867d13e6 0x241442481a50c62)) (q (w 0x29262d78bb31056 0x37c349842f08b6 0x21e45d682cf15c2 0xd41f184490776) (w 0x18fc3eb87930982 0x2dcc1e083c911d2 0x105254bc35d0aa2 0x24a42458419020e))) (q (q (w 0x22d4570884d06b2 0x17442b9861305d6 0x249422d86310b22 0x227448088311656) (w 0xd745618a1f152e 0x12ac22483bb10f2 0x1e4c260803507c6 0x12b41e088e90fae)) (q (w 0x41e31f87d912f6 0xd7650289bf1649 0x1ed20d0c3850341 0x2940ba4a9785de) (w 0x16ac21585a90d52 0x21e41e483c1020e 0xd43ec897b095a 0x18fc3eb87930982)))) (q (q (q (w 0x1c045c0410791d2 0x2b0e38887750de2 0x1c1434980df1701 0x1d2a5b9c42f0df6) (w 0xb4c5c44ba7974e 0x6d437c8bad8d52 0x22a406f86930d36 0x2dcc44884ff05d6)) (q (w 0x22445d383e50806 0x2e025b9c0350892 0x6e40da86f10e0a 0xdf411088e6974f) (w 0x2ebc14381890c9a 0x1cc21480510d52 0x1d7405283e91702 0x37c06e885d1716))) (q (q (w 0x1d1443c80350e96 0x1bec3ab87550dfa 0x11241e5875f0d62 0x1aa427f8ac286fb) (w 0x2965c380a5174e 0x6d437c84ff1759 0x1a4c34d842f0c9b 0xf9420180a501be)) (q (w 0x112443c8b7306fa 0x38c5d240a5806a 0xdf644888cb1762 0x1ac628882eb16f9) (w 0x5fc088836b02d5 0x1af429180e700fe 0x10bc38c87990d9a 0x1b3643c87110eea))))) (q (q (q (q (w 0x5fc1b5810f02d5 0x1aac34e852301ce 0x11cc37f87030ec2 0xd435886cd08ca) (w 0xa0c143820704b2 0x2ecc48446ab8416 0x162c55446b1976a 0x248c48089250d9b)) (q (w 0x1aac57086b10e8b 0x81c0ee837d12c2 0xc1e1801b0042 0x1c343a988e9014a) (w 0x11241dd87e10dce 0x1f5c3c984c107c6 0x2e9444840a58c7e 0x2aaa355c68506fb))) (q (q (w 0x1d12358c3c307ca 0x116c10381dd1492 0x1ac43a58b2b0042 0xb3c57080df069e) (w 0x29450f850f0d56 0xeec3f0870d10f2 0x25ec25584ad0892 0x130401a83e30fb2)) (q (w 0x23a431f87d70f26 0xbbc44740a5820e 0x1a4c34d864c8d57 0x37c1a783c30d62) (w 0x1aaa326c449006a 0x142444b46ab85ea 0x1aac32682f5113a 0x13043f0870d10f2)))) (q (q (q (w 0x23a431f87d70f26 0x21040d088968c9b 0x68617a889d1042 0x12ac256864d0149) (w 0x41c31f87d912f6 0x9b43428944814b 0x1d8617a88d08c9b 0x29445189310c9a)) (q (w 0xd444b840a5820e 0x1aa2473c8d7020f 0x1a244734a49860e 0x2242561c5170a2a) (w 0x2b0e5618b738d12 0x2784369800301cd 0x143422488790b6e 0x9b44d388328da7))) (q (q (w 0x1b3449f4b7d8c9e 0x178c4fc46cd9212 0x2b84420838513e2 0x19bc2fd82ef111e) (w 0x20843278b3506ae 0x1f5c3c982f5114e 0x2b0c28b85150c7e 0x2bd63278af49587)) (q (w 0x25ec2558ac30149 0x2aaa052c63f0fb2 0x2b0e05e85110a3a 0x82a53fc01914fd) (w 0xd4259ac019003a 0x2ec44b283e51586 0x2eb646588d10c46 0x150423b840d1309)))))))) (q (q (q (q (q (q (q (w 0x2d6400c88cb0a86 0x6745d688d70a3e 0x232c5d28ae1108a 0x1dbc04e84a710f2) (w 0x1e4c26080350fbe 0x2eb6474863f0fae 0x216a55bc64f156d 0x1dfc206485b8d0a)) (q (w 0x2ebc42d477f87ca 0x824049805090b7 0xdc41b581e704fa 0x117423283e502d6) (w 0x1abc37f82231586 0x262c347869b0012 0x2f409d813f026a 0x1c3404e887910b6))) (q (q (w 0xd43f086bf0dce 0x18fc3eb87930982 0x674589413f91d2 0x20c440d87fb10b7) (w 0x20624ddc9bb0ff7 0x2ebe42a892d10b6 0x1aa25d9cb131015 0x2eca2d4c5ab0b52)) (q (w 0x2ed60d28bb3964a 0x24045ddc5911551 0x1dfc5da8bbd924a 0x2ebc28d850f0b52) (w 0x77416989bb0ff6 0x7459a8207050e 0x129c43c8b590032 0x1dbc3f0870d11d2)))) (q (q (q (w 0x2b8426083e30fbe 0x18fc3eb8793027e 0x6740d787fc8eff 0x2b0c54689308ffb) (w 0x129c1368bb307ca 0xd404e82870ffa 0x1c4c0df81b49377 0x1ddc2d482050d52)) (q (w 0xda41b682d105aa 0x14440a0813b0742 0x1a6c34a86930a3e 0x4ee01a809d017a) (w 0x21345db86311249 0x1f643dd89bb0283 0x1e4c260813b15c2 0x1f5c3f087530e1a))) (q (q (w 0x2ebc43c88e90c7e 0x1dfc28f813b050e 0x21e45d6813f15c2 0x1c343a988e9014a) (w 0x1f5c3c984c10fc2 0x15344a7413f8c7e 0x54c56988cd023a 0x233c2da8193143a)) (q (w 0xd445708673108a 0x2e94412864f0c46 0x13041f180b311ae 0x26141d7435183ba) (w 0x25ec25480450806 0x1f5c3c984c10fb2 0x19ce1de842e875f 0xb1a4ddc27f0e25))))) (q (q (q (q (w 0xb1a570c1bd0656 0x82a5dac1bd046e 0xf045c34bb78472 0x166420a4bbf803e) (w 0x1f3a5e0c4f30926 0x22ea5c8c1c31722 0x13cc5034bc385de 0x2f160d8810905de)) (q (w 0x28825e3c40308e5 0x2f2e1058bc98126 0x90643c82370482 0x22fa393c3c10e4d) (w 0x9b45034bcd85de 0x24bc096873e979f 0x2d0c096c5af1066 0x2a1a5a1c3bb179e))) (q (q (w 0x2f462c385d10a9a 0x2d0c5e9c937127e 0xffc35885110a1e 0x11240dd81c30e96) (w 0x2e443a54bd587c6 0x2f541638bc70cc6 0x1a4c34787c90dfe 0x1a9c38680d910f2)) (q (w 0x12b422487bb0fc2 0xd43ec897b0956 0x18fc3eb87930982 0x25dc4274bd591d2) (w 0x2f664ca8bd7916e 0x125c24680110111 0x16bc2a18179090e 0x19f432a85d9033a)))) (q (q (q (w 0x215431a838d0cf6 0x198c5ec892d117e 0xb1416181c3063e 0x2f6606c82a901ba) (w 0x82c1538bb51739 0x70400d82c5040e 0x13045ec803517aa 0x12ac25687d70f26)) (q (w 0x1c3435387d912f6 0x2e76474863f0fc2 0x24c4177864d11a1 0x2e742d288bb0f9e) (w 0x1f643dd87e10d4e 0x2f04484464d8c7e 0x1d6c1f283ca973b 0x148c3cc879f0e22))) (q (q (w 0x1c74039475b8892 0x6e43ab4bd587ca 0x1aa45ea8bd98796 0x2f6e224875b0cbe) (w 0xf945ea871d1709 0x193632680a4970b 0x2b6c096c12d116d 0xa34354864517a6)) (q (w 0x2f4e34283e3017e 0x6944918b251205 0x9b45eec9231066 0x20ec5b1890897bf) (w 0xaf45e98bdf125a 0x3643eb80bf0386 0x2f4e34288790c7e 0x24fa096c26d0259)))))) (q (q (q (q (q (w 0x77409689371466 0x1a14153827d040a 0xc8427f8772825b 0xa3409682c10d52) (w 0x1a9c38687d7017e 0x297c1f1863f0fc2 0x1a1405c80c10d36 0x22fc31a8a90825b)) (q (w 0x60c1d0836717be 0xaec13e820b1442 0x1a6c3868753054e 0x2dba0c1c68510f2) (w 0xb041cd81750842 0x30405f812d0306 0x1f84353870d0172 0x1a1443c8a5f0c7e))) (q (q (w 0x60e12187e4825b 0x2f4c0968a6f0abe 0x18fc3ec87bb01b2 0x1f2405c80c11316) (w 0x129c43c803514be 0x109c5ca412d8d0a 0x1e8c05f8685025a 0x4b643c803514be)) (q (w 0x196c121c0730d51 0x2dbe31a82e6884f 0x2e5641183571151 0x26f2565c5af1595) (w 0x109c34649bd8b5e 0x18fc3eb82bd084f 0x1fe406080b90d36 0x1dd25e9c87914be)))) (q (q (q (w 0x1a345f0c51b0a1e 0x1fe434a83e517c7 0x2f9605c80c114be 0x2f9e45b82ef1199) (w 0x233c46289851475 0x2a440ee83810e8a 0x28ee31a870d040a 0x22e2142c2851375)) (q (w 0x81451d81dd1466 0x1145108be7050a 0xf8c15382bb08e6 0x30434786ff0d2a) (w 0x1c345e98be50172 0x109c43c863f0fc2 0x2e434d863f0fae 0x21e452f87f90182))) (q (q (w 0x22ec17788d09377 0x1f94332868c9467 0x28cc4dd81c30abe 0x1eec06c84a7025a) (w 0x297c3fc863f0fb2 0x28c2096c879006a 0x22fc49b893f0c6a 0x279c41a49bb8d0a)) (q (w 0x16fc516856b0a9a 0x26ea518c5af0c3e 0x9f410481dd1686 0xef43ba86a90c96) (w 0xffc1f28403051a 0x1f8438687d7017e 0xaf40dd83e30c7e 0x16fc2cc85669377))))) (q (q (q (q (w 0x24b45ce89369477 0x36405f89bb17be 0x2e434d869507c6 0xeec43c80350182) (w 0x1f644bd812d0952 0x5d24ddc6850c7e 0x2f1c5a1c74b0842 0x1f8438689bb173b)) (q (w 0x30401a868f0dfe 0x4b425488790172 0x26ee31f87d912f6 0x26ec498826d1289) (w 0x2dfc10249bb8d0a 0xa9c2ad827d0632 0x1a6c3f0870d0bee 0xd434786ff0f92))) (q (q (w 0x1eec0e18a5710f2 0x9840494b7f8fb2 0x1b43898a211612 0xcac190820b040a) (w 0x2dfc160839b073a 0x70c1e083c714ae 0x1c3405f86851376 0x1eec3f086bf0d4e)) (q (w 0x1a5435a8a5f0ed2 0x21e406080b9006a 0x1e4c260812d0952 0x1f644bd88e90fae) (w 0x191c346439d8c7e 0xa341de87750d52 0x12a24ddc2bd07ca 0x1f644bd8b7f9686)))) (q (q (q (w 0x130443c88e9006a 0x2f4e31f87d70f26 0x30405c86951376 0x21e401a8a5f0ff2) (w 0x1e4c260812d0952 0x1f644bd88e90fae 0x2f7e1ce8a330c7e 0x1a3c37f8bc717a5)) (q (w 0x130401a87e10e1a 0x21e447487d70f26 0x18fc3ec897b0952 0x4b405c80c117be) (w 0x23a43eb87930982 0xe041d74bd38c7e 0x2f144544bdf96de 0x270c4124bc5916a))) (q (q (w 0x2a44151838117be 0x1a9c47480d90582 0x1c3410281dd0416 0x2a4631a863f0fc2) (w 0x8c41d783811525 0x24c0bd8bdf056a 0x1b4389825704c2 0x77435a87e10d7e)) (q (w 0xc9c58483370b5e 0x28845e28a91063e 0x1c341058205008a 0x30405c86950fc2) (w 0x154405f8a330ed2 0x2f4c1e083c70386 0x1f644bd812d0952 0xe7434680b301b2))))))) (q (q (q (q (q (q (w 0x130401a8a5f0ff2 0x23a431f87d70f26 0x81a15ac64d10f2 0x1c4c14282591442) (w 0x2d021d7c8790d2a 0x2a741d78a91864e 0x2e4060868d056a 0x1fe43f086a70e1a)) (q (w 0x28cc43c803514be 0x2f4c1e081c3073a 0x1e4c260812d0952 0x25ec32688e90fae) (w 0x11ca096c63f0fb2 0x4fc4b042b59442 0xe840af8144873b 0x21c4198823d02bf))) (q (q (w 0x1be45ce817f039e 0x262c347869b0dfe 0xe74254801f15d2 0x1a141c9812d10f2) (w 0x1c343a9864d013a 0x1f644bd87e10dc2 0x1f5c3c984c1006a 0x2282549c8e90c7e)) (q (w 0x229c232816b099e 0x21e409f81351586 0xd43f086e7013a 0x18fc3eb87930982) (w 0xdc4389413591d2 0x2884104436b86d6 0x1c4c0b5807b04c2 0x5fc1d083230266)))) (q (q (q (w 0x1ee43c869506d6 0x9f4143810f1515 0x27fc1e3807b0736 0x1ad411181350952) (w 0x1a5434d800902fe 0x740df8ae91316 0x1a141c9812d10f2 0x1c343a9864d013a)) (q (w 0x25ec3f086e10dce 0x1e4c26080350fb2 0x2a4c474863f0fae 0xa1c04c8802826b) (w 0x81c102804504f6 0x17442bd81dd0ada 0x25dc2a48a8f1142 0x223c453855d0c6a))) (q (q (w 0x193409f84a7113a 0x1c343428393025a 0xf8c3ec87bb0fc2 0x18fc3eb87930982) (w 0x57a04cc1351526 0x1ec510833100ce 0x5fc04e88790416 0x1ec14382b480f7)) (q (w 0x2ba44c5868f0dfe 0x26425489ff003e 0xd4549813514ae 0x25ec3dd87930982) (w 0x1d4c38686e70dc2 0x1f843ec87d7013a 0x193443c863f11d2 0x2f04462407b825a))))) (q (q (q (q (w 0x2efa04cc8cb119a 0x1aac1be41358806 0x57e5d68890827f 0x88e32483290ccd) (w 0x231446789851751 0x2eac45043299196 0x133e1dd889d140a 0x1ee03d812d027d)) (q (w 0x5aa096c42116d9 0x5aa2b6c25f04c2 0x15b4102825d04b6 0xa2212ec6e70e1a) (w 0x193623f856d811e 0x2a2e43c8bc90411 0xf94217870503cd 0x1ac40398b668e0b))) (q (q (w 0x12ac25681c30892 0x2a4e15285a91326 0x2a764f281ff0819 0x1dcc2918369088a) (w 0x70c14686a909fe 0x2d0625387a3054a 0x2d9e10281df0e25 0xb041cd832b0642)) (q (w 0x98c1324b6d854a 0xec13e836d03be 0x1aa41de86b10c96 0x2a4c5a0828d0952) (w 0x25ec39d83e50b4e 0x16a43ef876f0fb2 0x1a4c3e6869b0fae 0x18fc3f086a715e2)))) (q (q (q (w 0x98e0de81c3054a 0x12ac25684490e95 0x10840968b5e8b4f 0x70c13181750f9b) (w 0x1c343428af116da 0x1f644bd87e10d4e 0x18fc3eb82a50b52 0x98e34987a30d2a)) (q (w 0x13fc5a0c3070ee5 0x16a443c8be296bf 0x1fe431f87d7054a 0xc1c3894b6d87ca) (w 0xb0435481df046e 0x26ec03982070416 0x2db425489ff0806 0x1f84353870d1526))) (q (q (w 0xa942d487d912f6 0x1a6c34a863f0fae 0x21e413186930ff2 0x264c0e185a69377) (w 0x2db65d888ca9527 0x1a6c3eb82a5084d 0x18fc13186930ff2 0x70c5bf81c310f2)) (q (w 0x18fc3ec897b1376 0x109e43c80df01ca 0x1a3419383af16cd 0x5d458484650482) (w 0x2fc0c784270582 0x1bb413189bb1526 0x1a4c34a87690ff2 0x39407180df10f2)))))) (q (q (q (q (w 0x1f8435f86a70e1a 0xa942d487d912f6 0x264a131c63f0fae 0x2d9a213c0c10382) (w 0xb04195832104fa 0x7fc4f249bb854a 0x11141858a9c9527 0x129c27f85230ee6)) (q (w 0x82254ec0bf0f46 0xec0ef89e504b6 0x100c1de842f0c96 0xa940de8a9d0952) (w 0x100c1054a9d87ca 0x2d7c19e84a9046e 0xa9454e82c1060e 0x19cc2544a9d817e))) (q (q (w 0x1aa454e8be10c8e 0x1d0415285a9051a 0x1e8c3e6467387ca 0x1b432647418d26) (w 0x8dc18283ae8c9b 0x1f3643c8bca846f 0x15b63e682010ad9 0x98a54ec25b0e25)) (q (w 0x18fc3f086a7084e 0x204e589881284c7 0x2d9e409826d175d 0x2d9c496826d1245) (w 0x24bc525884e96cf 0x5ec5b34b9d8b5e 0x82416a868d0742 0x12a420184010122)))) (q (w 0x8ec11e80811586 0x73c438821b043e 0x1afc386875301c6 0x18fc3ec897b0fc2) (w 0x1a5435d86930ff2 0x37c34d83e50df2 0x21b81ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(20,1139547610291798184),(28,128450951049373550557331463),(29,28317776298909169624835092882556359134184931999748),(32,1108004270019068039),(43,950370032092782724),(52,126035128835749417312296977),(57,27112800355),(58,136905574113496),(61,3407744426338601201478374013714473),(66,14027448510),(75,579414275919322380636620177541),(76,59849060059347148771754048),(81,10404368998033204142103),(82,3407744426338527382975780057587732),(83,15827531609519291531283),(85,136903627808916),(87,16779108542),(88,15101255840),(119,1139539363015073951),(124,38219199542217664878909768051053543452),(131,139100368142364),(133,1098997070630109317),(136,2150128559605231334346751075393563),(137,26643038307),(138,10404369016175280226331),(140,1270082716897075218),(144,8781695141207319584934),(148,125908377215123),(149,1139547610493419735),(150,12839492374438441771036),(154,27038940045080162977974081731447516133914268811270),(157,2531922112977648745113300342005665000802665028599182188565),(159,4295409716),(160,1139533863174537246),(163,703187724824897537175839735820),(164,837758051981418645),(168,70728064121718056527511700),(175,261356964478325298472954132894076195209237),(180,1121515068766961797),(182,389300641935207681905832873525591345864708),(185,7010478906672380297358),(186,23576710133423741717233668),(190,107599010100150316762169380),(193,69293392384426545891881739316531470377),(195,1387141674270367764),(202,68915892976466023831289884),(207,106115489849489),(208,58336205252013120681132060),(211,7121262956098378498064),(217,139101979811997),(218,27381235811),(219,534854480019712092008292262036),(220,26106167395),(228,11363649242107861958661),(229,127008023060627),(230,10773348923201055662084),(231,10773348927599370608644),(235,16712114407),(242,1324083581899038726),(243,1324087980348203014),(245,1040457421293019305),(247,9076843046387410460847),(264,26374602851),(269,417928955076855597201855013843868981308674842819143374415909823356932),(273,14020088505352482938909),(274,1806001728584532012),(277,8781695134059420057773),(279,26296424243129542303277076),(283,231996578839532597832327086958608307919112416952107012),(288,221518342828355277054510710555201892733420410266238980),(289,1860208755640926258),(290,128452353101016640017170444),(293,130857454665901),(296,1751936540138848260),(302,8782540878320835592220431207358490),(305,20106683044556417167030081610349617175),(306,130870278536229392593764366),(310,2072805),(312,117571947095157761389420610),(313,574474002033395896488501248134),(316,855780147206545558),(318,14905446628855839596585),(322,14610298719827592028177),(326,2028486098790218399601680219283477),(335,15053034108739421585474),(343,8194816467083355486296141260275716),(346,3300910478727455690700095697940460556028788740),(347,9335097462319832473764),(356,139104194715838),(367,589329281471681186223212494996),(368,139104932954300),(370,105014636109975),(374,16980435134),(386,1396149423549374502),(388,99135754491495030974652433),(391,126035017979635242799349786),(396,1639378441399271468),(397,16510312603),(398,75564874335441879278280861),(404,7305793464275506364480),(416,139104597156028),(417,1053948428361777309),(419,7084401004151520624668),(422,118761550553109),(423,247610980067397176060280905734),(424,266422068178194208854432764651137773827414862755700741),(426,139103590424749),(428,120410617405597),(429,1139539361270243502),(430,564568666632746987078619234356),(437,14610298723676822274079),(443,1432179870104207390),(445,106115690315806),(446,105557411676212),(447,128655814025388),(458,1108012515215138985),(459,26296534901074886576562205),(462,17539893079367672266628047528660651731232819150889),(469,1071986467646464175),(470,14698561690),(471,3300654586387531125167019565098061517612433412),(472,1135034664748851407),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(479,122407650373614628820762655),(485,11953940561512800755716),(486,11953940565911115702276),(487,972894631259349140),(488,70125667467949770584162437),(490,14295834757),(494,954875284611965060),(495,604183655802242451499356684420),(496,626473225010992263165352509525),(500,1468216364308684806),(501,1468220762757849094),(502,972895731106570441),(503,1044962122311262409),(507,963883583378350214),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(529,22885113960),(531,11363577185613537157125),(535,15053020595190753755202),(537,112709740839044),(538,1139531116745236680),(539,127007351972033),(540,113809252466820),(542,16980041909),(543,120406322233476),(544,1878069770868924493),(547,37480722203630075017445425),(552,15101264079),(566,1108005919353659527),(569,732949363141852782238491541510),(573,9298185943824139755625),(592,136903627808925),(593,137453651599507),(599,1932094823381630996),(601,118761551593620),(605,1139540462594072724),(613,118761685827734),(615,68916077439387767130333236),(616,126456656355462),(622,15101255881),(642,7084364944013454213148),(643,125908377215157),(644,15101141185),(656,250091696365714678103039680517),(667,15101264065),(677,1035953266741813289),(679,15436906723),(691,1062977070777794724),(694,1024599754348577035660568129026248279632649577787727660237836303515652),(695,127557242003632),(700,1071984270166769830),(723,6896266878941755315403101130768388),(724,27716837426),(726,139104127295679),(727,235),(728,8560262142083443769477),(729,1139534415213011140),(731,123314344747336099095494722),(733,1639370194458083372),(734,16980025517),(742,1135037413527748780),(743,972894631594852533),(749,1062977069301235887),(764,229256362475570),(782,136905640345652),(800,16711999714),(806,138237650393957466589269791549364583468348849769278822131506937860),(814,1035937876733272169),(822,1396220891536703510),(824,16980476092),(825,51354817150140019961987374037043982470852534358352092209127666888966407373624364882870276),(826,1040450275608510671),(830,1949886),(831,1035927980457254935),(832,1126035162276544687),(839,1769950938648330244),(840,3481897),(841,1842008532686258180),(842,1787965337157812228),(843,89464347894028006462652423),(844,1751958533056086060),(845,1823994134176776196),(846,3318039),(847,1819512527466643500),(848,229254349103172),(849,3468379733113528819743),(850,3514653),(851,3547445),(852,227057339220018),(853,12952453172),(856,144294679154210597108698960016868626284550),(859,3285261),(862,3350799),(863,3547409),(864,14757656497436332810258),(866,3252501),(868,3318037),(870,9298190446327074095176),(872,139104663568468),(873,1182075624587667325345406371240480246419611654),(874,3186971),(877,3350811),(878,26296534923593984560586772),(879,4295393320),(880,3547421),(882,3514655),(883,3547423),(887,3350817),(889,3219749),(890,3252517),(891,3285285),(893,3350821),(894,3186983),(896,3252519),(898,144294679154188313281223648958407906746374),(900,10957658747848140128288),(901,3210048751039303434262),(902,3547433),(903,124826092160020613624643610),(904,14352044320389790793794),(905,1783483730447679532),(906,14499618272979467206722),(907,1842030525603495980),(908,262470492037476332793191841836),(909,14794766178158820032578),(910,14942340130748496445506),(914,126039851215756279643807785),(915,76469022657601429519638569),(917,2287643992258964013076),(920,3481957),(921,3383607),(925,3547447),(926,1860210954664181810),(927,9335115479464235212950),(928,3791295480421495988646034531894230045681565700),(929,3350845),(930,8265033149014275260488),(931,32038895686789422668677150),(932,3350847),(933,247610980104290664207699984388),(935,1121530463204991192),(937,3547457),(938,3187015),(940,3252549),(941,1382790498649770401601173323471359296974061572),(942,3318085),(944,12147580992),(946,3252551),(947,3285319),(949,139102650753183),(951,3514697),(952,1801508028924248122),(953,1837536825943212090),(954,14610298737421724516418),(955,1819522427433730106),(956,3318097),(957,3318109),(958,80273342496875),(959,16534586608963767646715853260134045717521653530645),(961,756685010740740136),(963,227055460081686),(964,2810167),(965,12581242475300793319484),(967,3514709),(969,3383639),(970,89464348029142593159110694),(973,1026900988382969956),(976,900800198816596040),(980,954843394345042004),(982,3514721),(983,864771401797632064),(984,1134987379439861884),(985,963850593599782998),(986,819735405523927094),(987,126453636186244),(988,1008886589873487968),(989,3416421),(990,462801633332184016474497205829285567700998),(997,810728206269186100),(998,221518342828355277054247029325322801823343426721071108),(999,881506399244266231986032812052),(1000,136905708339413),(1001,139102718173332),(1002,1040457420756091049),(1005,16980558062),(1006,1026940575633997924),(1009,107598382910851808959569961),(1010,126034354072493372836585513),(1011,1134992872366907445),(1012,1026930674324283433),(1013,8449581680390435315848),(1014,1117012568181407864),(1015,3416445),(1016,11437373174605322534943),(1017,8412616103304641421340),(1019,1544768760739938326),(1021,702614320441425936),(1022,123705862897680),(1023,1067469673342738564),(1028,206716307021865),(1033,1026944420836835344),(1038,1139545962031382628),(1043,15101264077),(1044,1071984270032773325),(1054,16979435581),(1059,972865490509791241),(1067,15101239497),(1068,15101255825),(1069,15100797073),(1070,138546787041332),(1071,1139548161054711981),(1072,14462679751585358790686),(1073,262472306053458110236139733022),(1074,120410953269398),(1075,12544348975607361216585),(1076,3791296842547965798876687812898302277837701124),(1077,1396163716931960851),(1078,19949194611137382822494212),(1079,103375259109585343207776264),(1080,10773348927599706152964),(1084,67),(1085,4464580486932766040093),(1097,824256599485046934),(1098,129757875667113),(1109,74357424381469331744735432),(1110,9335160492370966266014),(1121,16980558014),(1129,981897982156210240),(1132,1108005919353659542),(1133,8412584580857035210768),(1134,70126147096801536703266948),(1135,1396149973036482579),(1136,1044961020786090148),(1137,831924723608170158329017245737),(1139,864790642579472412),(1140,544992735825420310),(1141,16980304062),(1142,1139538264443338948),(1143,139104597016763),(1144,1139529467276443844),(1145,138551350992993),(1147,1116972980930379896),(1149,11437229051169969717255),(1150,119303454752840),(1158,137455463833759),(1160,981901280825409620),(1166,981902380337037398),(1172,1008926177124515936),(1177,1044962120431952038),(1181,89464347812967061796225029),(1185,869298093987987615),(1187,869298644079460476),(1189,1098995421160185877),(1190,1949907),(1191,8523413684433733386406),(1192,8523368657784919343254),(1193,1396149973036736534),(1194,11437373172956055117855),(1195,16980476117),(1196,118761685926038),(1197,14430150815),(1198,1540278906014588959),(1199,8053588008),(1200,98964368818228),(1201,12147228712),(1202,16980541628),(1203,123709354033333),(1204,16710631464),(1205,106113677393950),(1206,15101264073),(1207,977373484559269928),(1208,16980082869),(1209,16980123829),(1210,11437373174605322436639),(1211,16980041887),(1212,11474329710398611537961),(1213,3416405),(1214,96716463925156081215733777),(1215,73753182891143743537709225),(1216,105557411676200),(1217,4295409704),(1218,977386678698704960),(1219,215421516141055859897210675204),(1220,869283249371987996),(1221,19949268407121976427069444),(1222,15101239456),(1223,16980287693),(1224,123709555286176),(1225,1387138925356941332),(1226,16980418748),(1227,32038895664264827462058000),(1228,131407344517292),(1229,129757942775983),(1230,139104999710901),(1231,20737630312),(1232,3088693),(1233,1013416029701980302),(1234,139104597016749),(1235,139104999612573),(1236,1139529467276443796),(1237,3624304680),(1238,85765531172892),(1239,3416373),(1240,7181090856),(1241,16980222140),(1242,2793781),(1243,3136252766445698842644),(1244,31435797993682745161973780),(1245,549962107977742960760864975076935606804516),(1246,12819292332),(1247,810736450055700532),(1248,963858837386477632),(1249,88521222914112),(1250,88521222914078),(1251,16980082797),(1252,118211594469526),(1253,11732683208822041722910),(1254,15101264031),(1255,139102919475354),(1256,16980287676),(1257,123709555343519),(1258,1071984268623323333),(1259,1139538263033618601),(1260,15101239455),(1261,136903425425460),(1262,267426484283635819374929559620),(1263,1387141674270367780),(1264,2150183033198643116711202311913476),(1265,16845750444),(1266,1396149973036736550),(1267,1139539361270186141),(1268,76473634987712128990462130),(1269,1531277205324603421),(1270,107598124629397786098835497),(1271,8412616123095850721344),(1272,869298093987979421),(1273,15101173920),(1274,76171108339870595209101516),(1275,1139540463466348708),(1276,139104731644094),(1277,1071984268556165296),(1278,36573843420999817516859428),(1279,1531279404817883209),(1280,9002984003701568995476),(1281,7010605009111549714582),(1282,8412616116498780954676),(1283,8412616117598292582454),(1284,8634116660276118233255),(1285,89464237222577360865640456),(1286,37480722203628425615786028),(1287,74357719610448650104463505),(1288,8523260544995784310824),(1289,135255903658143),(1290,1121531563521933513),(1291,37480722140567033904218156),(1292,7084252354570109820981),(1293,130857454641328),(1294,107598382910851807147368453),(1295,1531292598487195668),(1296,21763099804354644795244548),(1297,1108005919353659590),(1298,8560302678878136598664),(1299,1013428677173125280),(1300,123709555335328),(1301,819750800968704151),(1302,139105000005820),(1303,1639378441399271473),(1304,76473782494094228561625116),(1305,7181172790),(1306,16779231463),(1307,99135754491495030840434705),(1308,128658364178609),(1309,1139536613296603300),(1310,1139539361538744494),(1311,1531292598487392285),(1312,9076870068535266418886),(1313,1032535084037082625523725967380),(1314,1134993975636664350),(1315,16510337196),(1316,1860040526267899954),(1317,128658364006559),(1318,9297978755151536250903),(1319,16980435127),(1320,1108014162871943327),(1321,9298185943824139460677),(1322,1040450275608019076),(1323,1603340298196131876),(1324,1396146124343336982),(1325,11437229051170506792998),(1326,51177164312283063796289460847652298758),(1327,15089819494550180372486),(1328,76473560971027511392895124),(1329,9334921795542864658580),(1330,99512983486518),(1331,27918278760),(1332,127558852673712),(1333,76473191982101192137539732),(1334,119311306784854),(1335,13134550210374026240036),(1336,1819479540909793286),(1337,99514124689472),(1338,107606942200102012205047885),(1339,1892542),(1340,138549807513654),(1341,107599010100150315084259364),(1342,881451090740431394915691765796),(1343,10920940888539839766533),(1344,2150158272886700134584118252052486),(1345,9335160515461180276925),(1346,1040449725718405270),(1347,1071984270166999238),(1348,128655813984433),(1349,221518342828355277054247029325927264733150741308424196),(1350,1603340298196131908),(1351,16980558031),(1352,1387177408666705956),(1353,93694038664126020339408905),(1354,1107991623957209245),(1355,869275001425002550),(1356,1949759),(1357,135255635271852),(1358,14610298722576975142956),(1359,99135754586070623149162501),(1360,16980082861),(1361,247607956756593339174915981316),(1362,16980582638),(1363,1117012568382709880),(1364,127558852591782),(1365,262470492037476332790507159556),(1366,99135754568063921825587268),(1367,70730573144651400432124101),(1368,2040039),(1369,1108016365787996358),(1370,139102919516314),(1371,1139510773430009884),(1372,1728702),(1373,8634089656273023344775),(1374,137455463809199),(1375,137455463686303),(1376,136905574121688),(1377,2150165700526935801809428260470790),(1378,15101239489),(1379,196269000269892),(1380,4706088535477877643381044008779910),(1381,139104194322604),(1382,11363649242107862130708),(1383,1108012517094400198),(1384,123709488234689),(1385,1067448230181314708),(1386,51177306242105847302383458256748167174),(1387,9335178535359999369390),(1388,120411020517574),(1389,16980590821),(1390,1108009217821393055),(1391,1108004270019068087),(1392,11363487112520941248532),(1393,864795044384989340),(1394,16980582590),(1395,869294245160124456),(1396,19949194611138482535448580),(1397,123709488177312),(1398,1531276106215890964),(1399,119687567288493311217205314),(1400,11363577191111095369757),(1401,15101264029),(1402,139103590424733),(1403,1535760461839351828),(1404,4949482416688578056024804088381572),(1405,1556655),(1406,1581231),(1407,1697904891965882375),(1408,20871848040),(1409,9076770979996205637767),(1410,139105000128717),(1411,462804790350073675779050220645598882185245),(1412,1468218013576126470),(1413,107598124516805045628854313),(1414,9076770979996205891767),(1415,544992735691186196),(1416,2048231),(1417,15100805265),(1418,9076870067985174806567),(1419,16980582588),(1420,36573843357957120254713887),(1421,9076870067985376362662),(1422,1695934),(1423,13135149190774271000612),(1424,15101264017),(1425,123709554942109),(1426,15101141152),(1427,15101141151),(1428,89464348029142593159110664),(1429,262470492037476336092599304198),(1430,137454927274174),(1431,15101141137),(1432,7969898756287098962068),(1433,1387199398966370324),(1434,10920940892388331790341),(1435,139104731127967),(1436,136905573990601),(1437,11363649245956354228265),(1438,1531279404348022804),(1439,139102651064477),(1440,1837536825943212093),(1441,247609771141577561431106174980),(1442,206716306792489),(1443,2150098845719447346883892655210500),(1444,89464348029149190027550728),(1445,107598235323386772274356229),(1446,17613609726801645310645872814238875652),(1447,15089756444154457636868),(1448,6288309566936781686715703032684585),(1449,1396220899052937269),(1450,119989023840511190087385094),(1451,807226369961993509482862608425),(1452,299612925046751734498288902148),(1453,89464348029139843910115333),(1454,1540283305202147350),(1455,1837536825943236669),(1456,555397317154975466006884425784626829082628),(1457,15101141149),(1458,1026920229165105206),(1460,2515281263158786803703400460992540),(1461,2072807),(1462,864743909845631006),(1463,855784546461073558),(1464,15503646879),(1465,864790092622602292),(1466,555397317540356105570126317824867087958022),(1467,1531279404817883213),(1468,815237298756435996),(1469,139103724642463),(1470,139100368437276),(1471,56494218289625949324281914711255072772),(1472,402943177485957362418561845933866406166532),(1473,562193327914918579519153949902667639914519),(1474,4605272681164865872171008152303979761995563058),(1475,402911604426740729419753208120649535504388),(1476,6004316231099598000573751083728900),(1477,810716106271916062),(1478,11363487112520337170452),(1479,1139520661719793694),(1480,60487095108641116949374121985440030740),(1481,626468389160148859258366304404),(1482,9334903781686459678748),(1483,1837536825003573292),(1484,1013408882942705680),(1485,402911936814849507022478202278365855023110),(1486,125355869110302),(1487,49183586036968933962695849827700375558),(1488,1135006070264832052),(1489,11363649248705133256724),(1490,105565263495222),(1491,49183545462258597834759038478185447428),(1495,1134975282260983824),(1497,123705796132880),(1498,11363433067126389547028),(1499,89464532510089730620424200),(1500,76170628575878396286525463),(1501,127007083511974),(1502,1008915179322998856),(1504,1031448023216472260),(1505,12952887350),(1507,49187399129978954575861002414317666310),(1510,138551418126390),(1511,9334953321283770163254),(1512,15504023750),(1514,2150183035919168982243682177048642),(1515,1139536056761630750),(1516,3689794712891294261252),(1517,309052973786958668513041360132630424808235081111142404),(1518,1026875697064902684),(1520,119688268305299409180672066),(1523,125351036977206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c25485a91585 0x87e10582050806 0xb4c0a281190d51 0x100c1de820700d6) (w 0xa1c1cf839d0952 0x1b8407183930736 0x1cc34a86d70d6a 0xf9410d821f0d36)) (q (w 0x130413180a516b2 0x1c343ec897b0f26 0x1f5c06f80e50fc2 0x21e403d88e90c7e) (w 0x39434987f90d1a 0x21e403d88e901be 0x1ac141868c80d7 0x1f84386821b043e))) (q (q (w 0x2945ac87d912f6 0x39434987f904c6 0xf9447480df10f2 0x18fc3eb87930982) (w 0x191c583406b80f6 0x2e2416985a90d52 0x1ac28f84a90806 0x25ec3f0870d00e6)) (q (w 0x98c0528b590fb2 0x21e406f869b0df2 0x1e4c26088e901ca 0x1ae03d863f0fae) (w 0xf044ff8a8d1585 0x37c43c83e500d6 0x1f643dd897b01ca 0x130413180a516b2)))) (q (q (q (w 0x23a431f87d70f26 0x4ec346406b80f6 0x5d4210874b0952 0x39406f86930ff2) (w 0x25ec3c984c116b2 0x1f843a9870d0fb2 0x21e4474863f0fae 0x87e143868c8437)) (q (w 0x98c11ec3930739 0x18fc3eb87930982 0x2432141c07b11d2 0x2104450839b8c62) (w 0x1914141815f05ea 0x1cc3a586a90952 0x2e240ba82d30842 0x38c10d821f1442))) (q (q (w 0x1f644bd87e10e1a 0x1e4c2608263014a 0x1a4c3fc863f0fae 0x21e406f869b0df2) (w 0x1ac03d88e901ca 0x86c28f8b7e8437 0x2945ac87d912f6 0x1f5c3c984c104c6)) (q (w 0x39443c80df0c7e 0x86e035807b11d2 0x1c4a141c87902e9 0xaac16882d304ca) (w 0x6245d98bbc85a3 0xb5c1d081dd02f6 0xf8c3b9830b060e 0x37c43c80e50d26))))) (q (q (q (q (w 0xe821cec4c10852 0xb540c487130646 0x82c1028a2103be 0xb441ce86a90aaa) (w 0x1194231842b0d2a 0x1cec035821b0506 0x4ec25480df01ca 0x2d643f087530e1a)) (q (w 0x1e4c2608263014a 0x25ec43c88e90fae 0x4ee03d863f0fb2 0x288416a81890741) (w 0x6fc1988b49040a 0x39406f88790276 0x2d643f0870d0ea6 0x1e4c2608263014a))) (q (q (w 0x1ec474863f0fae 0x24b209dc21b00d6 0x1a321cec89d12e6 0x39434987f90276) (w 0x1ec47480df10f2 0x2ef43fe8bb28277 0x9f415582d703ba 0x38c1cc81750856)) (q (w 0x13041f187e10e76 0x1a6c31f87d70f26 0x1fe409d821f00d6 0x37c43c80e50d26) (w 0x1aa209dc07b11d2 0xe6616b821f8616 0xe7e15581fd0aaa 0x1aee46582f51139)))) (q (q (q (w 0x1a4c3fc813b0d19 0x23a406f887901ca 0xbd4267413b80f6 0x1e4c26083e30652) (w 0x12a41dd85510fae 0x1f644bd8b590a3e 0x25ac5d944cf8c7e 0x4ec34284ce8d1b)) (q (w 0x98c052806b0436 0x18fc3eb87930982 0x228a035c07b11d2 0x8f4254413b94e6) (w 0x98c052806b003e 0x23a43eb87930982 0x1ec31f87d912f6 0x1aec4b585428437))) (q (q (w 0x12a4071821b02be 0x98c052806b003e 0x23a43eb87930982 0x1ec31f87d912f6) (w 0x192447187168437 0x10bc38a86a90f02 0x86c5f0850f0226 0xf942068477088a)) (q (w 0x2cd43ef876f10f2 0x1f644bd801f0952 0x81c16985a903be 0x743f0870d0032) (w 0x130413180a500d6 0x18fc3eb88e90f26 0x216c420421b80f6 0x1dfc4018745047b)))))) (q (q (q (q (q (w 0x1e4c26083e3050e 0x57a267c63f0fae 0x86c267815f8342 0x2cd405e80e301b2) (w 0x1c3400c820703ba 0x7c254801d0fc2 0x130413180a500d6 0x25ec47487d70f26)) (q (w 0x68603d863f0fb2 0x1c3c2408287067d 0x1f1c28087430ef2 0xc6450b84470f92) (w 0x1b6c5c1421b8472 0x219c5ba86650e32 0x12a41f2840d0436 0x8f444e421b8472))) (q (q (w 0x57c143877f1006 0x287453785f30436 0xb4c2d481a11696 0x81c25481df05aa) (w 0x7c00e8b35017a 0x98c052806b0032 0x1eec3c9876f0982 0x38c072870d12f6)) (q (w 0x1f643eb87df01b2 0x1ec31f88e90fc2 0x8845c2406b90f2 0xef435887050552) (w 0x1ac203dc8791466 0x1ec15280df0b52 0x1ee1de803510f2 0x57e46b826d1199)))) (q (q (q (w 0x68646b8a311199 0xbbc45b8a31117d 0x95c0ef81a18342 0x1aa4322864b0e26) (w 0x27414682bd0d2a 0x1ec216850d0956 0x82410581bb037a 0x21e41dd83c30806)) (q (w 0x25ec4f587e10e1a 0x23a426080350fb2 0x1a2431f87d70f26 0x24c457a894480f7) (w 0x16dc10dc83711a2 0x1ec25484ad14be 0x25ec4f588790d12 0xf9447480350fb2))) (q (q (w 0x18fc3eb87930982 0x2e1452482c280f7 0x8f65ea86b10552 0x16a446882a51785) (w 0x297c11e84ac84c7 0xf9428685130b6e 0x191412b81a0888f 0xaf40c286a90512)) (q (w 0x11cc4c581bb037a 0x27434787210dfe 0x192c14241a190f2 0xa9407186a9031a) (w 0x1a5429d86eb0342 0x10041de86b10d1e 0x30414683bb0806 0x111c25584a9013a))))) (q (q (q (q (w 0x21e403d868904c6 0x1eb43f086a70e1a 0x1f644bd89eb0fbe 0x1e4c47484c1006a) (w 0x1ee341863f0fae 0x6863a5834f1275 0x1d0c19e83070485 0xb143af875d037a)) (q (w 0xc15483cb0586 0x22ec1c08b6e84c7 0x77412c8b9b11a2 0xb1410382a3054e) (w 0x6840e08427176a 0x1a24131874b069e 0x1c3406c8879094e 0x25ec4f587e10d4e))) (q (q (w 0x1e4c26080350fb2 0x1ec474863f0fae 0x9740f342638a26 0xa9c15e8117040a) (w 0xc2c0b5425d8e1a 0x9743548773061a 0x1b5c4c585390dce 0x27434786ff0d2a)) (q (w 0x2eec497425d90f2 0x2b6c366433d9206 0xc2c4f281dd067a 0xa9435486450ee6) (w 0x1cec232807304ba 0xd404e869b07c6 0x97643c87930982 0xa9c15e82850569)))) (q (q (q (w 0x21e434786ff0d2a 0x5ac0c28288856b 0xc34185821d0442 0x262c15a86a90ee6) (w 0x1a6c03986950e46 0x2d420b5c879013a 0x1aa43b98b5f0616 0x974039816b054a)) (q (w 0x1a2410d85b708ca 0x2740608a5f0d36 0x21e42868263095a 0x1a9c373870d0e76) (w 0x1f644bd89eb0fc2 0x1f5c3c984c1006a 0x1ce03d88e90c7e 0x20aa0b5ca3b1189))) (q (q (w 0x86e51d8a2d06ae 0x97647982ef1499 0x20cc4278b931199 0x3045a142638b5e) (w 0x1cc25584a9013a 0xd43ec897b10f2 0x18fc3eb87930982 0x1a0c035807b11d2)) (q (w 0x1a24035407380d6 0x258417a835080f7 0x1f5c3c987d90f76 0x1f84386801d040e) (w 0x2945ac80190c7e 0x145c28a807b00e6 0x110c29d407b80d6 0x4d44c5874b0302))))))) (q (q (q (q (q (q (w 0xd400f809d10f2 0x25844ce815e856b 0xcf617a88a6861b 0x1aa4322830d11e6) (w 0x100c0da8b8905a6 0x1a6c37c86930d12 0xad401a8879013a 0x1e4c260801f16b2)) (q (w 0x1f644bd84a90fae 0x1f8438687df0f5a 0x29403d88e90c7e 0x2d0a15ac06b00e6) (w 0x1a0c15a435190f2 0x130400f803506a2 0x2744bd87930952 0x18fc47487d90fae))) (q (q (w 0x1ec03980a500d6 0x1ee5bc882080e7 0xaa434987c91721 0x144c28a82b58792) (w 0x21e425584ad058a 0x60c3f143518386 0x297c3e48513094e 0x23a401a835110f2)) (q (w 0x25ec3eb87930982 0x1f643dd87e10d4e 0x2c2429d41838c7e 0x11cc51081850803) (w 0x1da40e1870d1316 0x21e401a868f0dfe 0x2240058076830b 0x8c408e8173029e)))) (q (q (q (w 0x27c40d98297051e 0x2eec4288835070a 0x2dec42440898b5e 0xc14142414f920a) (w 0x2240a7417393fa 0x294c5dd893e8113 0xc040b981dd0112 0x14ec0bd818d011a)) (q (w 0x5d4584831f08b6 0xb3c15280e30582 0xae42a8863d030a 0x1f7c3d6873b01b2) (w 0x1da405983e313d6 0x21e434a86ed14be 0xd4406080b90d12 0x1e4c26088e9006a))) (q (q (w 0x295c3f086a70fae 0x12a44ff81c30f76 0x1f644bd806b0306 0x1ac34180730c7e) (w 0x1c3c344833e8113 0x79c07182d50146 0x1f2436a86fd0e86 0xd45178a170f86)) (q (w 0x17dc2f9823904b2 0x2d6c5a58a1d040e 0x145c5ac8019003a 0x1cc035850d0a26) (w 0x1c344748089014a 0x13043ec87bb0fc2 0x23631f87d70f26 0x1da44c581810801))))) (q (q (q (q (w 0x28e43c80350d26 0x16bc4488a6b11ad 0x22845bd8840829f 0x250a0c1ca6302e7) (w 0x60c453825d128e 0x1c4c13d8257029e 0x38c15182ab05a2 0x27bc5dd88ce829f)) (q (w 0x5ce17a81728307 0x5cc49f8bbb1211 0x8240b9c1dd0306 0x53c3548773073e) (w 0x15440dd81bf0aaa 0x1f84386873b0fae 0x81a0a7c0e30c7e 0x62c510814f02e6))) (q (q (w 0x118c232853b02f6 0xfa458484290856 0x1da41f180b30aa2 0x21e401a86950d26) (w 0x2d6405180e30d12 0x25ec4ff84a90792 0x1eb43c984c1011a 0x1f8438687d90fbe)) (q (w 0x18fc3eb80a5013a 0x23a403580730112 0x148a035c06b0d06 0x1a4c3cf81c1171a) (w 0x374070842f0e36 0x9b44988bd70a5a 0x242423b830880e7 0x2c4c59285431032)))) (q (q (q (w 0x20640b2897c8113 0x6bc0ce8a450fce 0x24b4044817b034a 0x1ce43c84bf00e6) (w 0xe84046c2a704f9 0xd9c1968af102fe 0x18d43cf88c30a46 0x2f5c45b871d0e36)) (q (w 0x8f2051c26d1262 0x53e48480a587ce 0x251449689371782 0x13141f184610146) (w 0x1a9c3a9887900e6 0x1dbc3eb87930fc2 0x12ac2248aed0fbe 0x1f644bd84ad0776))) (q (q (w 0x9b45eb40738c7e 0x2dbc01e81f682cb 0x19f430885d90ba2 0x206201ec6350cf6) (w 0xac04186d30612 0x211a015c855128a 0xf2c1ff840b09f2 0xac3d880170196)) (q (w 0x1d640bb81790236 0x20ec3ba838d0326 0x5944a288bf10aa 0x12f425280d9097e) (w 0x14a4298844910f2 0xb1200bc5330a4e 0x40e081a1011a 0x1c7405289e10006)))))) (q (q (q (q (q (w 0x5c2628165128a 0x1cc294852713d6 0x1a9c38688790c7a 0x1dbc3eb87930fc2) (w 0x12ac2248aed0fbe 0x18fc3ec897b095a 0xc7c59989f6802f 0x204a015c5bf132a)) (q (w 0x20cc20681a5009e 0x1114136892317ba 0x594294852d0146 0x2fc43c84a709fa) (w 0x17844f3867080e7 0x6943ed85430bb2 0x248c45b88330c6a 0xf9c358408d8b5e))) (q (q (w 0xc444cc40a3877a 0x9343038a470fb6 0x187c2cc8a3b0ac6 0x16bc3278a2d0b7e) (w 0x17b42ec8a308197 0x102c13d81bb08ee 0xcc0168209040e 0x193c43c84bf1316)) (q (w 0x9b404641738b7e 0x24e20c1c0bf011b 0x13141f180a317a2 0x21e40658b8f02e6) (w 0x14a42928bd70776 0x1e4c03984a90306 0x1ce05c80c1017e 0x10bc26280e114bd)))) (q (q (q (w 0x14ac05c83bd0146 0xf40bc41738a5a 0x28da01ec0f1071a 0x2c4c2a1881908ee) (w 0x242401e885502e6 0x20ec4a281a5164a 0x1a2449640f1817e 0x21e403988bf01e2)) (q (w 0x1f84353870d0ea6 0x1f5c3c987d912f6 0x5c31f87df0ede 0x1dec096401780d6) (w 0x283419687c70a4e 0x2b841638a6f0632 0x70c25587cf15da 0x22d44bb884c80e7))) (q (q (w 0x60e0ce881a82f3 0x2e3c0bc8b2516c6 0x616017869682f3 0x10bc52f80e1098a) (w 0x5e40c6c52d0a56 0x70c43c83c1078e 0x70c52b8725017e 0x293c42841a18f76)) (q (w 0x2dac45c41b39086 0x14a40d9897703ef 0x1f8438687d90342 0x68631f87d70f26) (w 0x131411cc02d040d 0x2a1c2ba83e303ba 0x174405785910c1a 0x294c5778695127e))))) (q (q (q (q (w 0x1e4c3f0870d078e 0x1eec52b85510fae 0x8f6496863f0fb2 0x1f94537832b1419) (w 0xe3411e84a90fc6 0x14a4293852510aa 0x22fc31a80f1125a 0x1dbc3eb87930342)) (q (w 0x2e406081c30fbe 0x1f644bd87bb00e6 0x1ac31f87e10d4e 0xcc11c407390f2) (w 0x5a0c2c185098a 0xac5f3401780e6 0x2c940a7808880e7 0x251446b892d0362))) (q (q (w 0x1ce1dd887900e6 0x22fc42a819b0079 0x1cc294816511ae 0x12ac2568aed0892) (w 0x22fc078892c80e7 0x23605f8879011a 0x20ec42a81a30079 0x14a40b288d7117e)) (q (w 0x1e4c03980bf011a 0xb1453782b480e7 0x2360e184ab095a 0x24b401e852910a9) (w 0x22fc41d80f10346 0x23405f81a111ae 0x1cc3c981c3030a 0x1c343ef876f002e)))) (q (q (q (w 0x25ec3dd806b0fae 0x18fc3f086a70fb2 0xaa4349401790f2 0xb141e4829f007b) (w 0x70c25584ad0f9e 0x14b44c584c480e7 0xf241548461011b 0x21e425682c500e6)) (q (w 0x37c12840738386 0x148c3ad8799098a 0x37c05340f18892 0x1a6c3b88242829f) (w 0xc9409b814f0012 0x2bfc3eb84270fbe 0x12ac15282c315da 0x1f8435387d912f6))) (q (q (w 0x37c26241a18c7e 0x2bbc4f08695014a 0x11240d080f10a4e 0x25ec25584ad15da) (w 0x1a9c21387930fb2 0x2bfc3eb85a90fc2 0x102a052c63f054a 0x117c3a083691526)) (q (w 0x1eac297877308c2 0x26ec0da86a90a06 0x25ec386873b0fe2 0x16a43ef876f0fb2) (w 0x1a6c52f80bf0fae 0x2bfc05280b90d2a 0x1a9c2138879054a 0x1312078c63f0fc2)))))))) (q (q (q (q (q (q (q (w 0x14b40b981a182ea 0x90a11cc0b901c6 0x1dca11ec2a50a06 0x27940da86a90616) (w 0x2d043544243854a 0x90c0ff81b50582 0x118422f87410816 0x90e3d582a50a5e)) (q (w 0x1a6c52f80bf047a 0xa942d482390172 0x5d2126c8790f26 0x90c07184c50ce6) (w 0x1a5452f80bf0f26 0x12a427e812d0172 0x1c3439d80f1049a 0x1f7c3b787d912f6))) (q (q (w 0x297c3d180bf0fae 0x1a9c213806b014a 0x18fc1528aff0fc2 0x2332078c879002e) (w 0xe14131416b82d6 0x5ac10d884f11b6 0x29341cd893e8437 0x7f4048821b11ae)) (q (w 0xb044f281bb03fe 0x884183830b0102 0x6d435486450ee6 0x5d426282a5059e) (w 0xef4221844d0d12 0x2bbc2db84a90776 0x3c429485270a4a 0x297c34786950d72)))) (q (q (q (w 0x29405980bf0172 0x1afc39d806b10f2 0x109c3c987d912f6 0x1f5c2d487e10d4e) (w 0x5c31f82a515fe 0x1f34100864c8123 0x1acc23f824100da 0x20443c82510e3e)) (q (w 0x1a3c35c81c303be 0x1ba40c783c1078e 0x1e52040c87904a2 0x202052c1c3046e) (w 0x16a41e080a50f0a 0x1b42b64081854a 0x20422f84690482 0x8e40c780a503be))) (q (q (w 0x16a43c983c1078e 0x297c05f81c3054a 0x94438f86e90d66 0x148a040c8790172) (w 0x12a2052ca6f09fa 0x2fc0e180a50102 0x20643c8a5f0f46 0x149c57785b716ed)) (q (w 0x1a6c34a89bb0102 0x264c16080b914be 0x16a457f80910386 0x21e400b82a5084e) (w 0x1c3439d87d700d6 0x25ec3f086bf0d4e 0x5e31f87d90f76 0x28cc358808d085d))))) (q (q (q (q (w 0x21e4154874b0d26 0x1e9406e852e8103 0x23621787150d26 0x24610181ff04c9) (w 0x244052c40b17b1 0x6d43a4871706ee 0x117c23484670a5a 0x2f6c35484c5011a)) (q (w 0xb0c0de83270cbe 0x1dbc04085a9058a 0x1a1428a8a3f0fbe 0x12b457684ab0a36) (w 0x1f643eb879312f6 0x21e431f87e10d4e 0x82413f84808103 0x12c3c081e10816))) (q (q (w 0x278438a871907ce 0x22d417788ca811b 0xa143fd89c31766 0x102c10483cb0eb2) (w 0x14b4262802d0066 0x28cc046846108be 0x6140de8879054e 0x117c01680a48123)) (q (w 0x2f6c04686a9098a 0x16a416183270cbe 0x2040c281bd0122 0x145451f87df0ede) (w 0x2bb4255851b0d0a 0x1f5c3c9897b095a 0x1f8438686a70fb2 0x2e7a040c8790c7e)))) (q (q (q (w 0xb1c15383371466 0x40e0801b058a 0x1c3425686850102 0x1f644bd87e10d4e) (w 0x2f1c26240818c7e 0x112c0c6874b1316 0x17d425386670b4a 0x61434786ff0576)) (q (w 0x21e405c80c1057a 0x2f844c58b5c811b 0x3040c28695031a 0x24628d88790172) (w 0x12a404886851465 0x1f8438682bd011a 0x25ec3eb87930fde 0x236040863f0fb2))) (q (q (w 0x28c14685030d51 0x21e40b9898b098a 0x16a405c80c10f26 0x3c64e18b24814b) (w 0x78641288cb118a 0x18c42a685d11635 0x7f417788b883fb 0xe0433d420183ba)) (q (w 0x69c592421b8c6a 0xa1410d88b5115e 0x58c0f082011516 0x192414184c502ba) (w 0x1a5415f86670c8a 0x24a0d3cbe710f2 0x144262826102ba 0xebc23983e9040a)))))) (q (q (q (q (q (w 0xb0419383370d3e 0x1ab434d852f034e 0x21e434786ff04a2 0x110c225844d0d06) (w 0x2941e58421084a 0x1d7c3b487ab0d0a 0x1a9c386887914be 0x1e4c3f787e10d7e)) (q (w 0x3043ec897b147e 0x1f5c04685a90172 0x14604084a70c7e 0x161c33d837b01f1) (w 0x159c2fd85fd0c06 0x199c2a485b50ad6 0x29629585030d52 0x278438a817310c1))) (q (q (w 0x18c445c40f98182 0xdec10d867b034f 0x6e4354864503c2 0xb420583cb0eae) (w 0x118422f852d098a 0x16a4060887901f2 0x3c445740f98f26 0x78410d8823116a)) (q (w 0xef422586670c8a 0x1fbc5f380a501f2 0x25ec51f87df0ede 0x1a140dd83bb0fb2) (w 0x1c343c98185057e 0x23425380510fc2 0x5c040863f0fae 0x14600b868300d6)))) (q (q (q (w 0x14b4052c0e70989 0x2421786cf08c2 0x2e4060887914be 0xf9c025840881cf) (w 0x96c0c8816681e3 0x192438c811704fe 0xc410481130d52 0x384262802f006e)) (q (w 0x10bc37786db0f26 0x1e9429785a910f2 0x1c3443c8be10e2a 0x1f5c2d487e10dce) (w 0x146c27e85150c7e 0x23c34689248063 0x19f4036818f0ba2 0x44c1bd86b50dda))) (q (q (w 0x3e632d86a903c2 0x80645a821b1195 0x14b4262802d01f1 0xc4230845f08d2) (w 0x6f407380f10d0a 0x145427e851b0122 0x2342d480510952 0x1ac04080c10172)) (q (w 0x1e4c3f086bf0e1a 0x28fc3ef876f0fae 0x18fc3ec897b002e 0x27fc21481a08063) (w 0x63404880e71316 0x61403980c10172 0xc40e1844114ae 0x1a9c386806b10f2))))) (q (q (q (q (w 0x1f643dd897b0fc2 0x5c31f87d70f26 0x37c34981b48063 0x197c5ed86a9098a) (w 0x12b457682c30a2a 0x25ec51f87930956 0x1f8435384270fb2 0xa9457f87d70b52)) (q (w 0x96c54540518c7e 0x1b401d81df13ca 0x94435982a5037a 0x197c160407390f2) (w 0x6d4354864900e6 0x14b42038685031e 0x2f84230845f08d2 0x1cec28a84a70a36))) (q (q (w 0x1f7c3b786bf0e1a 0x16a43ec897b147e 0x1ba434a8a5f0fae 0x2bfc02880b904a2) (w 0x1a9c2138879054a 0x8f2039c63f0fc2 0x1a9c21380b90d36 0xa9457f80510fc2)) (q (w 0x14ba040c63f0fae 0x67a046c7ab0d06 0x20d433f88150686 0xd9c2d7867b0c62) (w 0x7fc01d826504ae 0x21e416081bd0406 0xa9416786a70e76 0x81201dc46708d2)))) (q (q (q (w 0x1a7c0ef89e504b6 0x192401d82bf066e 0x6d418086a90c8a 0xf2c262840b009e) (w 0x234210846108be 0x1cc25482390102 0x2e452f869b0ebe 0x1ac43c863d00a2)) (q (w 0x1e4c386873b0572 0x5c51f87df0ede 0x109c16787d912f6 0x1f5c2d487e10d4e) (w 0xc431f82a515fe 0x1e5412d89e48077 0xcdc34d869f03be 0x264c16080b9064e))) (q (q (w 0x16a457f803b0386 0x5c01882a5084e 0x1f5c39d870d0d4e 0x5e43c863f0fc2) (w 0xc626284031701 0x227201dc6f9055d 0x14645a88cb05d2 0x1ce45182eb1175)) (q (w 0x20608680dd014d 0x2e241e5875d0df1 0x131401680330816 0x236000846108be) (w 0x12c5c480330989 0x1c744f086f907ce 0x1312048c001011a 0x3c4070887116ae))))))) (q (q (q (q (q (q (w 0x2dc05e8ac3030a 0x1c545b486f90ec6 0x2aaa053c4a70e3a 0x3e6295852d0122) (w 0x63642e826d16c9 0x27437c87030061 0xefc04889e10063 0x14ac296801f01f2)) (q (w 0x6360c68960833f 0x21e44c581350989 0x1c740188135803e 0x21e400f83bd0122) (w 0xc600f887913c2 0x68640d8b271055 0x22ba101c60d0ac5 0x2dc5614237964a))) (q (q (w 0x8f617a8ba48473 0x2caa0c6c0170319 0x1fc426282ad0d62 0x202120c0e30a5a) (w 0x2063b780f9055a 0x90e49c81fd1261 0x25d40ee81e30482 0x1f5c3c987e10e76)) (q (w 0x12ac256844915da 0x93631f87d912f6 0x2043b183c307d1 0x4ec0488b690e2a) (w 0x38c29684c5049a 0x1f5c3c987e10e1a 0x112457687df0ede 0x1f644bd84ab095a)))) (q (q (q (w 0x177c3ed40818c7e 0xd6c126c6310277 0x94c56d8b9c84b3 0x188c327866f0cd6) (w 0x9762c3856284a7 0x233a130c0df11bd 0x188c4b9896504b2 0x6c10342598b5e)) (q (w 0x6e43586930042 0x21e4040825312c1 0x218c230808884c7 0x6744a287df0ede) (w 0x98c044c92d10aa 0x12b457684490102 0x1f644bd88790956 0x7f445040818c7e))) (q (q (w 0x28c0ba4263913e 0x8e45be4175803e 0x98c12181750952 0x25d413081dd03c6) (w 0x1f8439d887906de 0x38c26287d912f6 0x90e31f87d70f26 0x208444b80b70145)) (q (w 0x19bc29b835709e6 0xd5c41042659146 0x12a4053866f0a3a 0x224430f864f04ca) (w 0x21e444e88a3113e 0x9841b98b8484cb 0x14b407c89e10142 0x1e4c07184c50a56))))) (q (q (q (q (w 0xbd404c427f803e 0x1cec43c827f077a 0x38c262826507c6 0x1f5c3c987df0ede) (w 0x1f8438687d912f6 0x14b429582430c7e 0x141204cc3bb0102 0x12a405389730a3a)) (q (w 0x90c13287610132 0x25ec3f0870d10f2 0x2043ef876f0fb2 0x38c262852b0a5a) (w 0x26631f87d70f26 0x25d40ee81fd127d 0x90e17a88d6814f 0x2644538937014e))) (q (q (w 0x26631f87e10e76 0x78c053c02f1711 0x78c05384c484cb 0x29e379868f01ca) (w 0xc0213fc5cb03b1 0x63431e82cf0726 0x9943aa83e88507 0x2d841e586fb0eae)) (q (w 0x422147c425085a 0x213427c88110332 0x63404c82528333 0x94e141806b002e) (w 0x2e24141c1dd03f9 0xf9c20182510de2 0x29c3d2852f051e 0x1f644bd87e10e1a)))) (q (q (q (w 0x24dc31f87d70f26 0xa7c141886a853f 0x24dc31f87e10e76 0x161c2b44283927e) (w 0xb4c13e82050376 0x6d42a686a90556 0x24dc3138945127e 0x14bc281829f914e)) (q (w 0x29c349869b0f4a 0xa0c262809d01ca 0x1e4c3f0870d10f2 0x94c04c863f0fae) (w 0x634040801f0776 0x19da141c06b002e 0x18c42e8829f0c8a 0x27449f86930d36))) (q (q (w 0x1084230808d098a 0x21e41dd801f0506 0x1f5c3c987e10e1a 0x20431f87df0ede) (w 0x1ac00b818d04a6 0x2c9451b89088103 0x13f40448445175e 0x21540ce80810952)) (q (w 0x25ec43c8253125a 0x18fc3ef876f0fb2 0x1ac00b818d0132 0x94e2a6825c8103) (w 0x8c212ec5af06fd 0x16bc39f42318b5e 0xa7e2d789e68507 0x27d2157c5af0685)))))) (q (q (q (q (q (w 0x16bc52542b58b5e 0xaf62d78a3c8577 0x294215fc5af06b5 0x16bc00642d18b5e) (w 0x462d78010801b 0x3ba009c5af0025 0x16bc54d40ef8b5e 0xba62d78aae85ab)) (q (w 0x283a182c5af1511 0x16bc51c43098b5e 0xcfe2d78ad68617 0x5421a1c5af1575) (w 0x16bc04b41518b5e 0xd462d78a08812f 0x265a1adc5af1505 0x1bd452c8285046a))) (q (q (w 0x6141328b570556 0x1d8c0ba80a315fe 0x1f84386873b014e 0x99600f87d70f26) (w 0x1964040864f0619 0x1aa2186c1fb002e 0x29840b543778556 0xa8c16982050376)) (q (w 0x2c9444b416b8c46 0xdfe3b088a286f7 0x1aa21c6c2ab0731 0xe343b9828502d6) (w 0x1a4c32c8b891442 0x21e412886f10d2a 0x2884144820a82d7 0xc1c0e781450316)))) (q (q (q (w 0x1aa43b98119043a 0x19640b581df05a6 0x1bc400486d90d26 0xef4226887904a2) (w 0x5d40da842f098a 0x1b8439d886d0d26 0xc3429285270a52 0x129c1dd80b300d6)) (q (w 0x1e4c00f80a70e42 0x18fc3f0870d0fae 0x21e400b8659031a 0x994262400983f6) (w 0x21e400b800901ca 0x63431f87d70f26 0xc3429285270cb2 0x263b081fb00d6))) (q (q (w 0x21044488b7b1141 0x4664e586a8814f 0x1d8c3b482110e92 0x2f5410f8b84828b) (w 0x77c0a283e9077a 0x21ac13084c50b52 0x2400380df0142 0x1cec43c8017014e)) (q (w 0x18fc3eb87930fc2 0x149c2948659031a 0x7ec035830d0a4a 0x239c13681948013) (w 0x29fc06141458cb2 0x514053416b90d6 0x2425481458a2e 0x18fc3ec897b002e))))) (q (q (q (q (w 0x7ec035830d0a52 0x240a284aa8013 0x18fc3ec897b002e 0x7ec035830d0a52) (w 0x5165b589388013 0x2618686890011 0x77c050811904c1 0x1d2400f801b0d26)) (q (w 0x62e12188a68233 0x7ec00480170d06 0x16ec11186c0832b 0x1b243e486a90186) (w 0x1bec37b82350372 0x2e2410486f10df2 0xf9c02584c50066 0x73e3c98185000e))) (q (q (w 0x1d740dc803b0d51 0x7c0e783cb0eae 0xee3c98185000e 0xec2d585030061) (w 0x63400b806b011a 0x1fbc3f0870d03f6 0x1dbc3eb87930fb2 0xee253863f0fbe)) (q (w 0x13143548403174d 0x5c09a809d0142 0x1e4c3f0870d03f6 0x4d600f863f0fae) (w 0x2843ab81b90d51 0x140c09a88690796 0x21e400b806b0062 0x1f8438681fb031a)))) (q (q (q (w 0x1f5c3c987d912f6 0x7c31f87df0ede 0x2744c540318076 0xc45ae813590f2) (w 0x1cc3c9806b0076 0x5c31f87d7003e 0xb45c4403183f6 0x2d5c019c4c50066)) (q (w 0x131201dc18510e2 0xec09a81b987d2 0x1e943d386f30ece 0x108421283bd0a5e) (w 0x7ec00b806b0062 0x1f5c3c987e10e1a 0x59a018c01f0c7e 0xdea099c1330272))) (q (q (w 0xca417a889d137e 0x73e07084c507c6 0x88c51082850125 0x58c5748b870d2a) (w 0x24e43c809d02ba 0x80410d8bc1115d 0x84419486a90c8a 0xfa4050876317ce)) (q (w 0x24c26283e302ea 0xef4225844d039e 0x14b4295819f0886 0x129c00f80730062) (w 0x63403588790776 0x1fbc3f086bf0e1a 0x1dbc3eb87930fb2 0x5c0ca863f0fbe))))))))) (q (q (q (q (q (q (q (w 0x1184019403183f6 0x1b0c36387110dee 0x1c00080c300e6 0x218a000c79310f2) (w 0x21e409a84c508c2 0x118405240338f26 0x1bfc38187150d3a 0xc00c801d08e6)) (q (w 0x43c988790066 0x26fc5cc400386fe 0x13c11e889d0067 0x2ba45c084c51656) (w 0x1ce43c8a330f26 0x1cc00c801d08e5 0x28cc5f086f50e02 0x146c00080030a5a))) (q (q (w 0xc4254851f09fa 0x1f643eb870d12f6 0x5c0c6863f0fc2 0x6540fd806b10f2) (w 0x13141f3828e8003 0x5c03580e50122 0x1f8438681fb10f2 0x1f5c3c987d912f6)) (q (w 0xe31f87df0ede 0x17442c384970611 0x211446788070c62 0x66417a8019919a) (w 0xc631e84a5097a 0x2284039c38514ed 0x6401880939082 0x2e24022804f0332)))) (q (q (q (w 0x12f425280d905a6 0x1f8438680170c7a 0xc60fd83ff0c7e 0xcec333823f176d) (w 0xd3c5c481df0d3e 0x1aa41558031098a 0x6d421786f10a06 0x1a4c128869b0e96)) (q (w 0x1f643f7806b0006 0x1f8438687d70f26 0x7ec43c80170c7e 0x6417a80928063) (w 0x21bc022804f0332 0x1d2c06c801987fe 0xc4230808d098a 0x18f425e84a5016e))) (q (q (w 0x7ec0358879002e 0x1f8438681950166 0x1f7c3b787d70f26 0x7c25380010c7e) (w 0xc0c2dd86668063 0x1d243e28379043a 0x140c35481b50226 0x21ac13081df10c6)) (q (w 0x1184001886d0142 0x1ac0188987098a 0x6540fd8879002e 0x1f643f787e10e76) (w 0x431f87d70f26 0x5c1bf801f094e 0x7ec00b818b03f6 0xec08c40038012))))) (q (q (q (q (w 0x1eac37982110ece 0x1e4c29787a50f4e 0x108421283bd003e 0x21e400b806b0006) (w 0x1cec3eb819503f6 0x431f87e10e1a 0xc60fe88ce8007 0xbd4131403b919a)) (q (w 0xee0ee803b011b 0x1cec43c80f910d6 0x1f7c3b787e10e1a 0x7ec0358017003e) (w 0x18fc3eb87930006 0xbd419440938002 0xf8c1bf8093077a 0x1e4c00180e3098a))) (q (q (w 0xeec000863f0fae 0x24e0fd8017032a 0x24c43581dd04c5 0x14ac262837f04ca) (w 0x1ac00180e30a5a 0x1cec0fd8879002e 0x18fc3eb87930fc2 0x146c0c540038002)) (q (w 0x1ac27e887910c6 0x65400481fb002e 0x1f644bd80030952 0x10442bb40938c7e) (w 0x18c42c5853f0212 0x23144c2819d0a9a 0x23344658845119e 0x261c53f81dd011a)))) (q (q (q (w 0x2cc43c80170a3e 0x12a43f0870d032a 0xc20387d912f6 0x3643ef876f08be) (w 0x1ac0498461098a 0x18fc3eb879303f6 0x24c21080890002 0x13f40ca800910f2)) (q (w 0x1f644bd80030952 0x2360fd806b0c7e 0x5aa049c64906ed 0x147c5f086c50076) (w 0x5c046852d0132 0x1c3439d819510f2 0x25ec00184a90fc2 0x1ac000863f0fb2))) (q (q (w 0x7ec00b837f03f6 0x68c0d888308003 0x7ec00b813e8007 0x7ec00b837c8077) (w 0x12f42528018811b 0x3343ef876f0c7a 0x5c4488a1f104a 0x218c23084c501b2)) (q (w 0x145428d8aed11a2 0x43ec897b0956 0x1ac43c800911ae 0x18fc3eb879303f6) (w 0x23144c28a268033 0x54408f88d30032 0x116c23084c501b2 0x234443c884510c6)))))) (q (q (q (q (q (w 0x1ac57687d70f26 0x224406688cb0a36 0x287c41289c3002e 0x1f644bd84ab0a2a) (w 0x2446b80010c7e 0x774018401983f6 0x64296842f0036 0x146c048873b119a)) (q (w 0x234400488d70956 0x2bb43ef876f095a 0x1e4c00087d912f6 0x18fc3f0870d0fae) (w 0x21e40358017011a 0x5c355401983f6 0x98200dc01903f6 0xc6156814f02c2))) (q (q (w 0x1f2a046c2f50031 0x47c08d8091801a 0x268c0bb848f0106 0x131402780d91006) (w 0x116c230886f070a 0x1ac43c88631082 0x1f7c3b787d70f26 0x5c451889d0c7e)) (q (w 0xc407c408383f6 0x13cc44b83c30106 0x26fc41085430a82 0x146c046889d1146) (w 0x12ac2568aed143e 0x1c344bd87930ede 0x1f643eb87df0e76 0x1a0c00d863f0fc2)))) (q (q (q (w 0x7ec0358879002e 0x5c19e80190002 0x600c800903f6 0x23cc04040198d0a) (w 0x41c981fb0032 0x96c5ab40018012 0x1f40708133098a 0x218c38c87650d2a)) (q (w 0x8f41ae40098eea 0x18fc3ec897b0952 0x42a8868300a2 0xd7200cc1fb002e) (w 0x59a00dc1e105ea 0xb7a018c19100fe 0x22a446783470ba2 0x2a64018405185ea))) (q (q (w 0xcc02882570bb2 0x150c4e1807a8063 0x1bbc0188a3708ee 0x2dd459588630d7a) (w 0x27c26283e308c2 0x13f443c8007013a 0x1f84373851b00d6 0x1dbc3eb879312f6)) (q (w 0x157c0dd80b30fbe 0x1f643dd84a70cc2 0x145428f86bb0c7e 0x7ec00b80010032) (w 0xb4047868c8063 0x14b4036818f098a 0x784230845f08d2 0x3c438886b70dda))))) (q (q (q (q (w 0x21b436186c70d8a 0x157c0df80310186 0x21e42538661143a 0x1afc28d806b09fa) (w 0x1e4c3ec87bb0fc2 0x18fc3ef876f0fae 0x6428a851f0d76 0xb60fd80170002)) (q (w 0xf0400dc01b0d75 0x1f644bd802d095a 0x6428a851f0c7e 0x40fd80170aa2) (w 0x6453288a28033 0x6634281fb002e 0xde42a983030ccd 0x14ac28187490232))) (q (q (w 0x9840ef8b2b16ea 0x1f5c43c800710d6 0x1fbc3f0870d0e76 0x12a44ff84ab0882) (w 0x6440487d912f6 0x7ec03584610002 0x6fc54e8208805b 0x61401782ab05ba)) (q (w 0x21b43628aff03c6 0x261c262802d0186 0x5c25584a90792 0x1c3439d81fb10f2) (w 0x1e4c3ec897b0fc2 0x400c88090fae 0x1c641b98862805b 0xc40df8a7a8063)))) (q (q (q (w 0x77c2308b2b0782 0x37c4358261098a 0x1f8439d8879000e 0x1e4c3ec84410f76) (w 0x400c88090fae 0x7ec03584fd0a2a 0x154428a801a80a3 0xf0401681fb002e)) (q (w 0x1eec0be401b8002 0x20243ec801b005a 0x9c4361406d8002 0x744c380c3098a) (w 0x14400d84ad00da 0x5c035802d09fa 0x11044bd81fb10f2 0x20243eb87930fb2))) (q (q (w 0x27f200dc0010032 0x761d7871303be 0x1f5c2a985b90126 0x1a5440487e10e1a) (w 0x1c3400e402d90f2 0x21e434a88090fc2 0x17cc19d8666803b 0xb4111855b003a)) (q (w 0x1eec3f0870d030a 0x1f5c3c987d90fde 0x28d4467401d9012 0xb3417a85fb0bfa) (w 0xb615186bb06ba 0x140c33386a9063e 0x2cc2a880170eea 0x2bbc3f785570376))))))) (q (q (q (q (q (q (w 0x21e434a806b0882 0x2f400e87d70aaa 0x27fc2548a1f016e 0x147c40487d912f6) (w 0x6400081fb0036 0xbd405788ce80a3 0xb5c1b386bb06ba 0x154433385f50c8a)) (q (w 0xb5a036c1df0a3e 0x4f4545825b005a 0x11a4036831f0272 0x1c4c0ef805108be) (w 0x21e400b869515de 0x1c3439d855100d6 0x2cc22087e10d7e 0x155404981bf0376))) (q (q (w 0x2f400e85570fae 0x7ec4ff8a1f016e 0x6c28f897b0952 0x6440487d90fde) (w 0x14ac3a3402d8002 0x8243418a590012 0x17d4230802f0cce 0x2bfc0f184c505ba)) (q (w 0x155c049802d01ca 0x2f400e81bf0aaa 0x287c4ff84a9016e 0x21e4035801b0a3e) (w 0x1b9c386873b03f6 0x11043f7897b0fc2 0x20243eb87930fb2 0x5c1bf80010032)))) (q (q (q (w 0x6e200cc68503f6 0x1a7a00dc00701be 0xb740df8b5704b6 0x78c0c284c50556) (w 0x6c34a80e515fe 0x1494577871d0eca 0x1f84386873b0a4e 0x6e40487d70f26)) (q (w 0xbd400ec0a7114d 0x146295802d96da 0x37c26284611656 0x1dd2003c879000e) (w 0x21e4016852d0a56 0x144018402d878e 0x6fc2308b5704b6 0x78c0c284c505ba))) (q (q (w 0xb43b2869501ca 0xf2400d80070e1a 0x27fc25483c710f2 0x1f5c3c987d912f6) (w 0x440487e10e76 0x1ac00b80190076 0xe74465400783f6 0x7417a88e68037)) (q (w 0x6400b85290a2e 0x1e0fd806b000e 0xca00ec2390959 0x11dc44b8a05146e) (w 0xbd429b854309e6 0x1f7c3b785510362 0x1c00d80011012 0x1e0fd80170032))))) (q (q (q (q (w 0x1c448825911ad 0x1e0fd8019002e 0x5c42e401b8d12 0x1ed2016c1fb0032) (w 0x25b2018c00d0026 0xbac0fb403389e6 0xc8c004403b805a 0xa1c05b83a10662)) (q (w 0x6bc0d288031042 0xd9c249854502f6 0x14b429584f31186 0x223c5c588970c6a) (w 0x5c016803b113a 0x1d4c00c806b10f2 0x1e4c3f086e70e1a 0x27fc255801b0fae))) (q (q (w 0x25ec25483c70792 0x7ec003863f0fb2 0x10f445a40098002 0x8dc1e084068077) (w 0x210c230845f033a 0x22b2028c87910c6 0xd24028815b034e 0xe4c55b89650a3a)) (q (w 0xec175862309fa 0x1f7c3b78001005a 0x6c00480070c7e 0x2282004c1fb00d6) (w 0x18d43ed802d8ba2 0x5c00488a7111e 0x25d2004c1fb0032 0x21e44318b2b03c6)))) (q (q (q (w 0x2400d87e10e76 0x25ec25483c713fe 0x4003863f0fb2 0xee0fd806b08c2) (w 0x34028c0130f61 0x274c24484830686 0xec27d852b10aa 0x27fc48484f300d6)) (q (w 0x431f87d912f6 0x6c00c892d03f6 0x1b45dc84c480db 0x25ec00089ff1212) (w 0x18fc3eb87930fb2 0x644968009059e 0x8943d3406d8036 0xb64297836d06d2))) (q (q (w 0x12b42fb89870fe2 0xf1c53a81c5037e 0x21e400b8b6914de 0x1f8439d80190002) (w 0x18fc3ec87bb12f6 0x13f4004801b000e 0x22203dc1fb00d6 0x1a5203ec4210a5a)) (q (w 0x9840f185f71696 0x1dd41b789750fe2 0x1f403d851d0112 0x21e4035806d09fa) (w 0x1f8439d80190002 0x1c31f87d90f76 0x1b6004801b03f6 0x38c42685bd0575)))))) (q (q (q (q (q (w 0x1e4c01d8925098a 0x18fc03680090fae 0x6c0fd8017113a 0x18c42ee87da80fb) (w 0x1f4295814080ff 0x6c0358017113a 0x1eda03ec1fb00da 0x20600680130022)) (q (w 0x2dac041cb251209 0x2dac4284089833a 0x44ff806d0112 0x18fc3ec897b00fa) (w 0x14ac01d84c48003 0x1e4c035800101c6 0x240fd863f0fae 0x2b0c12084ac8003))) (q (q (w 0x1ec13081e30a3a 0x21e4296836f12ea 0x1f644bd87e10e76 0x1c31f87d70f26) (w 0x1ac00084fd0012 0x50444e400183f6 0x19f41c782be8077 0x25940ce85430bc2)) (q (w 0x1ae32786230cd6 0x1ac42886311159 0xe4c31189650692 0x400d803b059e) (w 0x5c003800900da 0x2dac450400183f6 0x5c0368001000f 0x5144a2400183f6)))) (q (q (q (w 0x2a02000c0190002 0xa9457f400995fe 0x1f642208008802f 0xbec4464009854a) (w 0x21f200cc0010d06 0x25ec4ff801b964a 0xbec31f88830fb2 0x6600c896b0002)) (q (w 0xee230845f080d 0x27fa035c00112c5 0x224405f81e10846 0x644798b0f00d6) (w 0x1b600b8a5e8033 0x297c177801710e9 0x25ec22084ab085e 0x2234439863f0fb2))) (q (q (w 0x1ac17d88790002 0x1ee00c852b0a5a 0x1f603085a11449 0x21e44c180090c7d) (w 0x1ac4488b0f0002 0x14b4295807b11ae 0x170c12e40098032 0x4c00880908033)) (q (w 0x178c2f2856280f7 0x181c2ec82af1286 0xe1454a867d0bf6 0x5cc00d88828113) (w 0x21e4044883f0a52 0x2fc40f81a30776 0x12ac254806b10e6 0x1f643eb897b0f26))))) (q (q (q (q (w 0x6e00088850c7e 0x2382035c2fb0012 0x233a046c59b03a2 0x7840b988450576) (w 0xeec04686df017e 0x1f5c4bd87930952 0x443b88c10fb2 0x1ac00488f3119a)) (q (w 0x18d44de8a468013 0x26004863e80d7 0x23e21084250a5d 0x221a004c009161d) (w 0xe14048c8c30c62 0xbec2948001107e 0x4c3c140938012 0x142443e4099801a))) (q (q (w 0x18fc3ec897b13fe 0x24c17d80011106 0x2760cd89888127 0x6e04982fb0035) (w 0xafc049c38f15f5 0x233406588c4813f 0xeec21783c7077a 0x25ec25584a914be)) (q (w 0x260c31f87d9002e 0x429385250dbe 0x28600d88c10012 0x29630582b31159) (w 0x19c42fd85e10fb5 0x29e2a1864f0cde 0x17ec46984550cd5 0x2ae4461808506b2)))) (w 0x5bc64f071e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,106113677393948),(2,1491011),(3,16980017204),(4,5111466833650099579308785602830400),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1697904891965906951),(12,130307497402559),(13,3914804667034651024295897776955456),(14,6896281736640558048611161746939910),(20,1139547610291798184),(21,11364333886018043682836),(22,16040493108),(24,8043708269823003770934),(25,1843401),(28,128450951049373550557331463),(29,12101532538946816909380),(30,15089733919010300411908),(32,1108004270019068039),(40,76170370343991457789018236),(43,950370032092782724),(52,126035128835749417312296977),(53,1499308),(54,1012748896604056054748563283989),(57,15503728799),(58,136905574113496),(61,981897982156111924),(62,1013428676904648873),(63,16980435151),(64,126458468614348),(65,126458937999432),(66,14027448510),(68,8449491597399550058653),(70,125907236135081),(71,1576312652513779742),(72,139100972974120),(73,1433759),(75,58337533764411983830040709),(76,8043708269822064246824),(78,106113676853276),(79,139100905971871),(80,2454434036765831028139102189559872),(81,2150158273491421285300415744196626),(82,9334917292493194551454),(83,139103321948320),(85,136903627808916),(87,16779108542),(88,15101255840),(91,76472269694435452286902336),(115,465523892145839736004465362548655567052806),(119,139102650802335),(120,99135754523020228232028167),(131,139100368142364),(133,1098997070630109317),(136,2150128559605231334346751075393563),(138,10404369016175280226331),(144,8781695141207319584934),(148,125908377215123),(149,1139547610493419735),(150,12839492374438441771036),(157,139104731586735),(160,1139533863174537246),(163,703187724824897537175839735820),(164,837758051981418645),(167,129660504134863273490284563),(168,5903674262249807200404),(175,105561438584896),(178,139094932242462),(180,1121515068766961797),(182,389300641935207681905832873525591345864708),(185,465523892145832307759323987083322233970709),(188,9334484886447303409692),(193,1013398437313626140),(195,1387141674270367764),(208,1013395682897412124),(217,139098824556574),(219,534854480019712092008292262036),(228,11363649242107861958661),(229,127008023060627),(230,10773348923201055662084),(235,16712114407),(242,1324083581899038726),(243,1324087980348203014),(245,1040457421293019305),(247,9076843046387410460847),(254,15504023718),(257,9261364533069216522436),(277,8781695134059420057773),(279,26296424243129542303277076),(280,12483674284),(284,262471398990104467994314973190),(290,128452353101016640017170444),(293,130857454665901),(294,16980435119),(296,1751936540138848260),(297,1099008066954502340),(302,12953575596),(304,1396163717401862163),(310,2072805),(313,574474002033395896488501248134),(316,855780147206545558),(318,14905446628855839596585),(319,76473302878739515617616004),(321,1139540460379021462),(326,2028486098790218399601680219283477),(335,139100905914525),(343,106115557081245),(346,9298230997419579539660),(347,9335097462319832473764),(349,15503556767),(350,139101174472878),(351,139100905971886),(356,139104194715838),(360,135251608567967),(362,16510361772),(368,139104932954300),(370,105014636109975),(372,8412697195593711812805),(374,16980435134),(386,12953534641),(389,15503728817),(391,126035017979635242799349786),(396,1639378441399271468),(397,16510312603),(398,75564874335441879278280861),(415,1139548161054335150),(416,139104597156028),(422,118761550553109),(424,1040433780048076967),(426,139103590424749),(429,1139545958608519357),(437,14610298723676822274079),(454,15238406774648604123174),(458,1108012515215138985),(459,26296534901074886576562205),(469,1071986467646464175),(470,14698561690),(472,1135034664748851407),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(479,122407650373614628820762655),(486,11953940565911115702276),(487,972894631259349140),(488,70125667467949770584162437),(490,14295834757),(494,954875284611965060),(495,604183655802242451499356684420),(496,626473225010992263165352509525),(501,1468220762757849094),(502,972895731106570441),(503,1044962122311262409),(507,963883583378350214),(508,1035941177416278150),(509,1035945575462789254),(510,1035945575865442438),(529,22885113960),(535,15053020595190753755202),(537,112709740839044),(538,1139531116745236680),(539,127007351972033),(540,113809252466820),(543,120406322233476),(547,2531937079850764266706521152412932921881665967237366194182),(552,15101264079),(566,1108005919353659527),(573,9298185943824139755625),(592,136903627808925),(593,137453651599507),(599,1932094823381630996),(601,118761551593620),(605,1139540462594072724),(613,118761685827734),(616,126456656355462),(622,15101255881),(643,125908377215157),(644,15101141185),(656,250091696365714678103039680517),(667,15101264065),(677,1035953266741813289),(679,15436906723),(691,1062977070777794724),(695,127557242003632),(700,1071984270166769830),(723,6896266878941755315403101130768388),(724,27716837426),(726,139104127295679),(728,8560262142083443769477),(729,1139534415213011140),(731,123314344747336099095494722),(734,16980025517),(742,1135037413527748780),(743,972894631594852533),(749,1062977069301235887),(764,229256362475570),(782,136905640345652),(800,16711999714),(814,1035937876733272169),(822,1396220891536703510),(824,16980476092),(826,1040450275608510671),(830,1949886),(831,1035927980457254935),(832,1126035162276544687),(839,1769950938648330244),(840,3481897),(841,1842008532686258180),(842,1787965337157812228),(844,1751958533056086060),(845,1823994134176776196),(847,1819512527466643500),(848,229254349103172),(849,3468379733113528819743),(850,3514653),(851,3547445),(852,227057339220018),(856,144294679154210597108698960016868626284550),(863,3547409),(872,139104663568468),(877,3350811),(878,26296534923593984560586772),(879,4295393320),(882,3514655),(900,10957658747848140128288),(901,3210048751039303434262),(902,3547433),(908,262470492037476332793191841836),(915,76469022657601429519638569),(917,2287643992258964013076),(920,3481957),(921,3383607),(925,3547447),(926,1860210954664181810),(935,1121530463204991192),(937,3547457),(949,139102650753183),(951,3514697),(953,1837536825943212090),(954,14610298737421724516418),(955,1819522427433730106),(958,80273342496875),(963,227055460081686),(964,2810167),(965,12581242475300793319484),(967,3514709),(969,3383639),(970,89464348029142593159110694),(973,1026900988382969956),(976,900800198816596040),(980,954843394345042004),(983,864771401797632064),(984,1134987379439861884),(985,963850593599782998),(986,819735405523927094),(987,126453636186244),(988,1008886589873487968),(989,3416421),(990,462801633332184016474497205829285567700998),(999,881506399244266231986032812052),(1000,136905708339413),(1001,139102718173332),(1002,1040457420756091049),(1005,16980558062),(1006,1026940575633997924),(1009,107598382910851808959569961),(1010,126034354072493372836585513),(1011,1134992872366907445),(1012,1026930674324283433),(1013,8449581680390435315848),(1014,1117012568181407864),(1016,11437373174605322534943),(1017,8412616103304641421340),(1019,1544768760739938326),(1023,1067469673342738564),(1028,206716307021865),(1038,1139545962031382628),(1043,15101264077),(1044,1071984270032773325),(1054,16979435581),(1067,15101239497),(1068,15101255825),(1071,1139548161054711981),(1073,262472306053458110236139733022),(1074,120410953269398),(1075,12544348975607361216585),(1084,67),(1085,4464580486932766040093),(1097,824256599485046934),(1098,129757875667113),(1109,74357424381469331744735432),(1110,9335160492370966266014),(1121,16980558014),(1129,981897982156210240),(1132,1108005919353659542),(1134,70126147096801536703266948),(1140,544992735825420310),(1141,16980304062),(1142,1139538264443338948),(1143,139104597016763),(1144,1139529467276443844),(1145,138551350992993),(1147,1116972980930379896),(1149,11437229051169969717255),(1150,119303454752840),(1160,981901280825409620),(1166,981902380337037398),(1172,1008926177124515936),(1177,1044962120431952038),(1185,869298093987987615),(1189,1098995421160185877),(1190,1949907),(1191,8523413684433733386406),(1192,8523368657784919343254),(1193,1396149973036736534),(1194,11437373172956055117855),(1195,16980476117),(1196,118761685926038),(1197,14430150815),(1198,1540278906014588959),(1199,8053588008),(1200,98964368818228),(1201,12147228712),(1202,16980541628),(1203,123709354033333),(1204,16710631464),(1206,15101264073),(1207,977373484559269928),(1208,16980082869),(1209,16980123829),(1210,11437373174605322436639),(1211,16980041887),(1212,11474329710398611537961),(1213,3416405),(1215,73753182891143743537709225),(1216,105557411676200),(1217,4295409704),(1222,15101239456),(1223,16980287693),(1224,123709555286176),(1225,1387138925356941332),(1226,16980418748),(1227,32038895664264827462058000),(1229,129757942775983),(1231,20737630312),(1232,3088693),(1234,139104597016749),(1235,139104999612573),(1236,1139529467276443796),(1237,3624304680),(1238,85765531172892),(1239,3416373),(1240,7181090856),(1241,16980222140),(1242,2793781),(1243,3136252766445698842644),(1244,31435797993682745161973780),(1246,12819292332),(1247,810736450055700532),(1248,963858837386477632),(1249,88521222914112),(1250,88521222914078),(1251,16980082797),(1252,118211594469526),(1254,15101264031),(1255,139102919475354),(1256,16980287676),(1257,123709555343519),(1258,1071984268623323333),(1259,1139538263033618601),(1260,15101239455),(1261,136903425425460),(1262,267426484283635819374929559620),(1263,1387141674270367780),(1264,2150183033198643116711202311913476),(1265,16845750444),(1266,1396149973036736550),(1268,76473634987712128990462130),(1269,1531277205324603421),(1270,107598124629397786098835497),(1271,8412616123095850721344),(1272,869298093987979421),(1273,15101173920),(1276,139104731644094),(1277,1071984268556165296),(1279,1531279404817883209),(1280,9002984003701568995476),(1281,7010605009111549714582),(1282,8412616116498780954676),(1283,8412616117598292582454),(1285,89464237222577360865640456),(1288,8523260544995784310824),(1289,135255903658143),(1290,1121531563521933513),(1292,7084252354570109820981),(1293,130857454641328),(1297,1108005919353659590),(1299,1013428677173125280),(1300,123709555335328),(1301,819750800968704151),(1302,139105000005820),(1307,99135754491495030840434705),(1311,1531292598487392285),(1312,9076870068535266418886),(1313,1032535084037082625523725967380),(1315,16510337196),(1318,9297978755151536250903),(1321,9298185943824139460677),(1322,1040450275608019076),(1325,11437229051170506792998),(1326,51177164312283063796289460847652298758),(1327,15089819494550180372486),(1331,27918278760),(1332,127558852673712),(1334,119311306784854),(1336,1819479540909793286),(1339,1892542),(1340,138549807513654),(1342,881451090740431394915691765796),(1344,2150158272886700134584118252052486),(1346,1040449725718405270),(1347,1071984270166999238),(1351,16980558031),(1352,1387177408666705956),(1354,1107991623957209245),(1355,869275001425002550),(1359,99135754586070623149162501),(1360,16980082861),(1361,247607956756593339174915981316),(1362,16980582638),(1363,1117012568382709880),(1364,127558852591782),(1366,99135754568063921825587268),(1368,2040039),(1369,1108016365787996358),(1370,139102919516314),(1374,137455463809199),(1375,137455463686303),(1376,136905574121688),(1378,15101239489),(1379,196269000269892),(1380,4706088535477877643381044008779910),(1381,139104194322604),(1382,11363649242107862130708),(1383,1108012517094400198),(1384,123709488234689),(1385,1067448230181314708),(1386,51177306242105847302383458256748167174),(1388,120411020517574),(1389,16980590821),(1390,1108009217821393055),(1391,1108004270019068087),(1393,864795044384989340),(1394,16980582590),(1395,869294245160124456),(1397,123709488177312),(1400,11363577191111095369757),(1401,15101264029),(1403,1535760461839351828),(1404,4949482416688578056024804088381572),(1405,1556655),(1406,1581231),(1408,20871848040),(1409,9076770979996205637767),(1410,139105000128717),(1413,107598124516805045628854313),(1414,9076770979996205891767),(1415,544992735691186196),(1416,2048231),(1417,15100805265),(1418,9076870067985174806567),(1419,16980582588),(1420,36573843357957120254713887),(1422,1695934),(1423,13135149190774271000612),(1424,15101264017),(1425,123709554942109),(1426,15101141152),(1427,15101141151),(1428,89464348029142593159110664),(1430,137454927274174),(1431,15101141137),(1432,7969898756287098962068),(1435,139104731127967),(1436,136905573990601),(1437,11363649245956354228265),(1438,1531279404348022804),(1439,139102651064477),(1442,206716306792489),(1443,2150098845719447346883892655210500),(1446,17613609726801645310645872814238875652),(1447,15089756444154457636868),(1449,1396220899052937269),(1450,119989023840511190087385094),(1455,1837536825943236669),(1457,15101141149),(1460,2515281263158786803703400460992540),(1461,2072807),(1464,15503646879),(1465,864790092622602292),(1482,9334903781686459678748),(1483,1837536825003573292),(1488,1135006070264832052),(1489,11363649248705133256724),(1501,127007083511974),(1510,138551418126390),(1511,9334953321283770163254),(1512,15504023750),(1517,309052973786958668513041360132630424808235081111142404),(1520,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc4568631119d 0x150c053834b053e 0x12ac05f88251386 0xbc431f87d912f6) (w 0x21dc05088cb0dbe 0x2600080090036 0x2d3c262401b8d12 0xdbc071897504c2)) (q (w 0x142050c863085e 0x2232028c00d0022 0x24000868505ee 0x2f62798b30816f) (w 0xb6416d836d03c9 0xe241b140c3897e 0x36408f815302ee 0x1ac422d84c500a2))) (q (q (w 0x1fc442a83930142 0x8c2065c8a7054a 0x3e61c780cd8712 0x13ec02885d70cfa) (w 0x294c484808d0196 0x215404789f3164a 0x20ec3d587f1034a 0x2e40368017054a)) (q (w 0x22fc453892d017e 0xeec00f8685111a 0x1e4c25584a90166 0x1f643eb873b12f6) (w 0x1405b863f0fc2 0x23e00d80090002 0x223205bc6850011 0x23c16780b714f2)))) (q (q (q (w 0x16fc2b3408f8002 0xf9c26240b78b36 0x14b429580a08197 0x44e019887c8143) (w 0x1f208cc3511265 0x44d5407d89e6 0x4d61c782788267 0xbdc09ccb6b110d)) (q (w 0x1a0209ec08f0002 0x2f3a09fc631071e 0x6940a2c54109e6 0x223c45a80bf1046) (w 0x1f644bd84ab0952 0x6c047813d0c7e 0x22745b18a0482bb 0x220c5b1887c82c3))) (q (q (w 0x59e5b5892482c7 0x30c26280d9017a 0x8840f2838c8187 0x1c0c35485030eee) (w 0x30c053890082d7 0x5ac2aa82c1063e 0x196400089ff02c6 0x1f5c3c986a7011e)) (q (w 0x5c34d87030166 0x2e400284a9003e 0x27143ec897b0956 0x1cec0ae82a50fe2) (w 0x6c004863f0fc2 0xa7c09f892e8187 0x30c491884f014e 0x58415287f1138a))))) (q (q (q (q (w 0x25ec25487e10e76 0x2409e863f0fb2 0x57400d808f0c9e 0x2844e688408187) (w 0x281444f84f3078e 0x27fc0d0413f913a 0x2fc3f888331062 0x14061813f054a)) (q (w 0x1f5c3c987e10e76 0x25ec25584a9003e 0x2409e863f0fb2 0x20c200dc15d0036) (w 0x6a00fc9c50306 0x19c200dc08f04da 0xa7c55040c3853e 0x6944d6413f937a))) (q (q (w 0x574178888282bb 0x20c20b0c0bf059e 0x59209fc38b027e 0x20a0b1c17913fe) (w 0x4fc0b181730ba2 0x12ac25480bf02c2 0x1f643eb897b0f26 0x1f6c461802d0c7e)) (q (w 0x21e431a82cf0002 0x23c09e801b0d12 0xa7c05340098012 0xb604f89708037) (w 0x1b7a041c5350011 0x27e342808f8002 0xbdc446802d107d 0x29e04f8001005b)))) (q (q (q (w 0x232a09ecae710ed 0xf24442413f8d0a 0x28411c84ad04da 0x25d4262851d006e) (w 0x1cec4bd8793103e 0x1f843ec87d7134e 0x223409e863f0c9e 0x38c29680090002)) (q (w 0x29c04f813305ee 0x2112050c083000a 0xbac05040a78d0a 0x4f658888a08143) (w 0x28404f8007114d 0x19ec1c5801a800f 0xbec441409f8c9e 0x4fc00485150002))) (q (q (w 0x8c2050c0090a2a 0x8640b0c28b0526 0x4540a741638b42 0x12b4010869504c2) (w 0x5c152806d058a 0x1f84353873b0fbe 0x45636d87d912f6 0x27604e81931089)) (q (w 0x24b20b2c2fb1049 0x20e04180a102ce 0x11243d58a5f0959 0x28627e88630a5e) (w 0x4b43d181150f39 0x25ec00b84fd0142 0xbec46541158fb2 0x59e37881cc825b)))))) (q (q (q (q (q (w 0x5ae0d881a51049 0x5720b9c0011305 0x1a140b9415d8002 0x101c01780a082eb) (w 0x1f644bd803b081a 0x22e2050c7df0ede 0x5d445f801b049a 0x32a0bcc08302ba)) (q (w 0xf0c01e40cb81c2 0x32c07384ad0586 0xf643c852d085e 0xbc431a809f1119) (w 0x574000817902ea 0x2c4441a409f8106 0x1a14065c83b0c9e 0x260204fc173013e))) (q (q (w 0x38604181b10002 0x441f803d0225 0x25ec3f086a7065a 0x18fc3eb87930fb2) (w 0x6740d9885481cf 0xa0417888048227 0x2e8c38c83710742 0x44c296803d13c2)) (q (w 0xb1c153802101ce 0x1a9c4bd879315e2 0x1f843ec87d70ea6 0x384196887b0c7e) (w 0x13f40bd819d035e 0x1c05f88790106 0x2404f851d0a3e 0x21d44bb883e807b)))) (q (q (q (w 0x25dc07340e1911a 0x39e000888d10ea 0x39c1788145117d 0x147401e817310f6) (w 0x2427e809f0a3e 0x221201ec083000e 0x2841dd83c10112 0xdd45384089907e)) (q (w 0x38c4aa83bf05b6 0x13cc23b887d0112 0x207c43b85410a86 0xa9400b85310002) (w 0x146c31f87e10e76 0xf4167800502d6 0x2260418009000e 0x59a04fc2fb1189))) (q (q (w 0x29744c98251066e 0x28425383c10786 0x117c31f87e10d4e 0x13f4167800510c6) (w 0x37c592809f0a36 0x44318461098a 0x1e4c00b853109fa 0x5ac28d863f0fae)) (q (w 0x1c01e82cf000a 0x22604480830012 0x10bc331806d0585 0x1415284fd0a5a) (w 0x18fc3f086a7059e 0x1a14044406d8a36 0x1c01e800900da 0x1a3c37f81e480db))))) (q (q (q (q (w 0x112425680c10172 0x25545b482db06ea 0x1b408a852d01c6 0x14c400484fd0002) (w 0x1415280170106 0x25ec3f0873b059e 0x1c01e863f0fb2 0x1aa42aa81cc80db)) (q (w 0x1a4c12887730de2 0xc9409b8335029e 0x264c16184ad0042 0x25ec03680bf0a3e) (w 0x1f643eb87df0d4e 0x5c15280050fc2 0x1c01e82cf0c7e 0x1e00484fd0002))) (q (q (w 0xa0a004c3c1088d 0x280c182403d8b8e 0x27ac40f83570752 0x1a0c446896310e6) (w 0x21dc41f819b070a 0x1f6406c80e312f6 0x5cc000863f11d2 0x15c41fe406d800e)) (q (w 0x2d7c35440838086 0x1ef2044c6930aaa 0x2622383e50012 0x2c12050c2fb00d9) (w 0x47c0a840e78c9e 0x1064242848b11a6 0x2da089c0610b42 0x13e44f78109042a)))) (q (q (q (w 0x20941f1809d0226 0x27ac26080b30776 0x25ec3c984ab0952 0x1b7c31f87d90fae) (w 0x23a406c80e3108a 0x18f425e84a511e6 0x1c0b985310002 0x2205bc0a100da)) (q (w 0x72404440098a2a 0x22625682c50586 0xd2c14f8119119d 0x44c20983e113ae) (w 0x168404480b30212 0x24462806102be 0x1304422809d07c6 0x1e4c06c80e301be))) (q (q (w 0x1f5c47486a712f6 0x5c15287e10fb2 0x193c08388910c7e 0x145428b88d7104a) (w 0x5cc03680a1016e 0x242004c879000e 0xbb201ec03d137a 0x22036cbbb16a6)) (q (w 0x46c0a840098d12 0x4cc071802c8123 0x23c342800111d2 0x27fc4b0402d800e) (w 0x67405980bd112e 0x38c4bd88410956 0x18fc47487d901b2 0xb4439889d0266))))))) (q (q (q (q (q (q (w 0x2404786850002 0x16842f7409d800e 0x28c00e40a18926 0x208200ec51107ca) (w 0x13cc44b801d0036 0x1e4c2a081350982 0x1f643eb819d12f6 0x37c072863f1082)) (q (w 0x23a406c813301c6 0x274016889d114e 0x1c04788790d0a 0x842d3402d8012) (w 0x1aa42aa8bda811f 0x1304010865f0a1e 0xb0c51f84ab095a 0x4b4441409d9326))) (q (q (w 0xbc445a40b78002 0x23a083c0011106 0x12b425582c50112 0x41e0048106811f) (w 0x44e19581c70581 0x1f8439d806d1249 0x1b649683e30c7e 0x85c1098aa91249)) (q (w 0x2cc03684f90212 0x220c31e84bd094a 0x2bc400f83e30002 0x18fc3f086a7054a) (w 0x13fc349873c80db 0x22404780a30042 0x1b425584ad1326 0x41c15280e301be)))) (q (q (q (w 0x1e4c26080350d0a 0x1f5c06c86a712f6 0x18fc47487e10fb2 0x2400388e5016e) (w 0x7ac49f406d805a 0x4d400d408f94a6 0x8c41248158816f 0x5dc157811d0752)) (q (w 0x20fc40f8385026a 0x191c2fc410790ee 0x12a44ff80a3051a 0x2f404f83e517c2) (w 0x38c3c984c1020e 0x1f643eb869501b2 0xa9431f801711d2 0x21e4003800102e6))) (q (q (w 0x5ac06080b90166 0x108c036802d017e 0x233c126801a813f 0x5940b582fb11ae) (w 0x23a406c80e3020e 0x2fc0b5809f1306 0xb400380010166 0x1e4c04e401b80da)) (q (w 0x1f643eb86a712f6 0x5cc152863f0fc2 0x21e40168009000e 0x224551409d8036) (w 0x12ac25680210476 0x1a9c4bd89930586 0x1f843ec87d701be 0xa9431f801711d2))))) (q (q (q (q (w 0x400d809d02e6 0x5e43c802d000e 0x223400dc03d103d 0x7a414f403d90ea) (w 0x16342a689650aee 0xcfa04ec6310c3e 0x17441ca8a870bfe 0x22e431882ed0b26)) (q (w 0xbc41f188bf0c9e 0x1a1406c8001007a 0x2dc40f403d817e 0x17aa04fc88d107e) (w 0x2b4c2c985d10526 0x24fc318813505a2 0x2f606c82cf149a 0x8c40a9831705d9))) (q (q (w 0xda44f24107853e 0x41a08ac1e50d3e 0x45412b829f1542 0x214404e884f0226) (w 0x1cec05e82a5016e 0x1a6c1f187e10d4e 0xd4060868f0dfe 0x1a1404f80b910f2)) (q (w 0x7c05980d90002 0x1e4c260803d01c6 0x23a4036863f0fae 0xb405f8007002e) (w 0x1a1405f80cb0012 0x252004c02d002e 0x1174232869f0502 0x1abc3ba8ba300a6)))) (q (q (q (w 0x1a3c34d86950b4e 0x7415382c70042 0x374578832d0a22 0x21e4070881f1002) (w 0x12b42558449006a 0xac03e87f2807b 0xeec3f086a71076 0x18fc3ec897b095a)) (q (w 0x1f4405402b834a 0x1a7c1b583a10502 0x1a6c34a85a71746 0xb1c52e80a30042) (w 0xcb428882a9054e 0x6bc01e802b15e2 0x21e4000817b034a 0x1f8435f86a70ea6))) (q (q (w 0xeec2558685006a 0x18fc3ec897b095a 0x14e00880988057 0x444680d90035) (w 0x5c00388e90d0a 0x125427984168037 0x7401e887d00be 0x37400d813102fe)) (q (w 0x21e4000887501c2 0xf8c3f086bf0d4e 0xeec2558685006a 0x243ec897b095a) (w 0x18fc3eb87930982 0x1b400b800711d2 0x44018401b805a 0xbc4457401d85e2)))))) (q (q (q (q (q (w 0x23c45f4031964a 0x281c04e88b8807b 0xffc01e82f11046 0xf625683e30062) (w 0x144415480a30061 0xac00d803d15e2 0x1a143f086a710f2 0x23a43eb87930982)) (q (w 0x12b4255806d000e 0x18fc3ec897b0012 0x2a8a00dc02d002e 0xb0c04480210656) (w 0x6c15280df1326 0x1a1400484ab095a 0x25ec3c984c1006a 0x1f843ec87d70d4e))) (q (q (w 0x21e400b863f11d2 0x1e0038001005a 0x150a004c0eb0121 0x187c1014017890e) (w 0x6e56d859b0b7e 0x228c00082f71111 0x16a43eb4021800e 0x1e2a015c2a50c7e)) (q (w 0xb651f851f0672 0x1c010802b1361 0x74415b40018002 0x862ea8574800f) (w 0x1572015c24b13c5 0x9c3ff4031958e 0x1fb2013c5690aca 0x6a45894035823e)))) (q (q (q (w 0x17e13b833e807b 0xa7a036c5c705c1 0x1e3c4ff407d966e 0x23e588893c8113) (w 0x2462fd86070ad1 0xa944f589b515e1 0x2661b786a2812b 0xe24501409d8a52)) (q (w 0x47c24387ec813f 0x1a1c4a440a38a86 0x2f615287f0816f 0x32e4ae87890fe1) (w 0x5da06ec7f70985 0x193c0474035806a 0x193c000808e81c3 0x19c42e3823081d7))) (q (q (w 0x177c1c789f8820f 0x9b449a41138c62 0x46617988b8822b 0xcfa08dc29f0cdd) (w 0x2afc08d411d871e 0x4b60fd89688237 0x19ea098c00b07b9 0x26da02fc67700be)) (q (w 0x27aa099c1c30782 0x1c2a09ac72f0f1e 0x285209bc1e307ce 0x28da0a2c62d0b2a) (w 0xe8c1ad414f88fa 0x233a0afc96502bb 0x2c5c14f862b0276 0x233a0b2c0bf104a))))) (q (q (q (q (w 0x18520a2c617028a 0x4d44124167862a 0x2c5c18f829f0586 0x162432184f51196) (w 0xa9409d8133119a 0x18ac30b82f31152 0x5940a288c5119e 0x4b609682fd10ee)) (q (w 0x4d617e82f91121 0x17dc4dc412d825a 0x4ce0e183c10266 0xa7c1af85d91595) (w 0xb1c41e87ce8277 0x19ac2d682ec828b 0x171c4de41658c9e 0x174c2f7416b85da))) (q (q (w 0x28e051885282e7 0x2592075c12d01d5 0x97416485df057a 0x20e20bac61f06aa) (w 0x9fc2b4417796c6 0x17aa0bcc61f0ac6 0xc2c2e882ed0b5a 0x24f4075817d8afa)) (q (w 0x1604491412d825a 0xc144cd41839106 0x16fc5168345057a 0x616327857d0a96) (w 0x5f40c282fb110d 0x221a075c12d01d6 0x70c49a412d830a 0x3400887a082fb)))) (q (q (q (w 0x160c09941858026 0x3ac5b588ce8317 0x8c41a8802081d7 0x12140b9418d8c62) (w 0x194c0f7810682e7 0x332083c66f0c1a 0xb8417681130b8e 0x163c2c88906819b)) (q (w 0x171c12385ea831f 0x17f4091850a8323 0x13dc56041958c02 0x24120ccc617120a) (w 0x24f45b581990b3e 0x46c427419996d6 0x18ac04a809d1066 0x185c0c588b70c9e))) (q (q (w 0xa9445d411b81d6 0x2ab407882c10f7a 0x1efc3b686a70f1e 0xf042af87e50f82) (w 0x67e00285830386 0x27414f8b37109d 0xb020d0c8b71066 0x16dc35380310bee)) (q (w 0x3c43de86930f22 0x1f942d2876d155a 0x160c0e183c1033e 0xc605c80c1000a) (w 0xc7c018862b0341 0x2c5c08d80bf01d6 0x16d41f189dc8063 0x17ac554811b88ee)))))))) (q (q (q (q (q (q (q (w 0x8c4134826f0bde 0xbb42a481910622 0x22842c786410ba2 0x227c5028583162e) (w 0x6641ff82f30062 0x1fe432c868a8063 0x1f943b680f114be 0x141e08b17063e)) (q (w 0x160c099803105e6 0x18ac40e41338332 0x1d3a099c1330c2e 0x22840c8c58f09ea) (w 0x185c0188133113a 0x33441f40298052 0xbcc43a80eb013a 0x25440f862d00fa))) (q (q (w 0x21d4075809d107e 0x221a018c88705e6 0x185c01888830322 0x1ef2014c02910e6) (w 0x1dbc3c78aad01e2 0x157a018c3c10b06 0xb0418f8583138e 0xf043df89ed0bee)) (q (w 0x250447a80310e5e 0x5c3f640318386 0x17fc0f782310246 0x19c408381530b8e) (w 0x1f631c813b1366 0x25633885e70a85 0x62c05f813b1071 0x694059807d012a)))) (q (q (q (w 0x2fc41c80311256 0x44c429407d8316 0xa7c3f287350fe2 0x20e41e08583063e) (w 0xa94075818b017e 0x1cec3f880a2812b 0x54c2da87e30f82 0xa9404a89b30ce2)) (q (w 0xf042c1807d117a 0xc449581a50166 0x3ac0c580bf1072 0x22944458115127a) (w 0xd82014c1990052 0x6f416040318622 0x256072813680fb 0x29204ec63903dd))) (q (q (w 0x64c0a840a38562 0x3361c28a94814b 0x2204bc1ad012d 0xbe40144009818e) (w 0x205a014c0e105fe 0x7f2063c2871642 0x9a42f740f184de 0x2fc41a4107867e)) (q (w 0x4ce3f4887c8227 0x221209bc54b110d 0x4ce3f481330afe 0xa40008b6b026d) (w 0x8ac0c6413784da 0x1a24492415182c2 0x54e5b5802901d6 0x24120c6c2f1026d))))) (q (q (q (q (w 0xa4000857f164e 0x6460a98b6b125e 0x2d8c4d78af11069 0xdbc15289550e6a) (w 0x15fc45c890510a2 0x24bc01480eb0002 0x22840a98191031a 0x8c2014c26d16d6)) (q (w 0x3ae31182bf11de 0x54e497857f1209 0xa601482f7026d 0x44009800d0771) (w 0x26bc3dd8144826f 0x26bc52141458386 0x193c42f8956831b 0x16040c641918c42))) (q (q (w 0x6661348230831b 0x1a7a0cfc33f05d9 0x82a0d0c325066a 0x4c1d941a7850e) (w 0x6a61ed83d70022 0xba400983b70971 0x4a0d9c011001a 0x4ec4d941b58946)) (q (w 0x39607288fa8277 0x18840a2894b0fc9 0x1f941a682c68373 0x2d405d869a837b) (w 0xa9459d41a18342 0x7364bc8954838f 0xcfc46141cf926a 0x72605d81c883c3)))) (q (q (q (w 0x18d44b2838106b5 0x7ae08084b483cb 0xaf20f7c7870e51 0x4b447441f795f6) (w 0x19fc428852905f6 0x7dc4b2412d859e 0x233c09683850c42 0x18840f288b8825b)) (q (w 0x193c0f041e5825a 0x786461838b0c6a 0x79445486350c42 0x3843448b6b025a) (w 0x79617788bc825b 0x57a0fbc58111d1 0x9720afc62b0c42 0x1b6315815d00da))) (q (q (w 0x59a0afc15f0259 0x3400888ad076e 0x230c32786210026 0x59c2eb8aa482cf) (w 0x167c2cb84350a9e 0x13c43e8807505e6 0x4b44c7862b0c42 0x8a41c8415f82be)) (q (w 0xcfc5724167844e 0x18ac59b864f0c42 0x472096c15f025a 0x1a9c59d411d8c9e) (w 0x6c32881a882bf 0x2c1ef401b95b6 0x80e22b84b28403 0x25941d3898d1249)))))) (q (q (q (q (q (w 0x4b431081650c42 0x12e41dd87e282cb 0x19bc338860f0b6a 0x2c7c3354209863e) (w 0x6e459d860f0bee 0x8240e187bb0c42 0x1eec31081450166 0x18fc3f087d90d4e)) (q (w 0x26f446141458b02 0x1fc442641b98c6a 0x1ca41768733023a 0x22d415282c1124a) (w 0x232c31081910372 0x4b418f889d0386 0x220c31089230cde 0x2792104c12d0c9e))) (q (q (w 0x9b410442119602 0x4044d4416582ca 0x10d2104c4ed131a 0x85642b821389da) (w 0x5163ee814500a5 0x18c433e85a3020d 0x114454785d709d2 0x514083c4870c42)) (q (w 0x255c33485c5042a 0x85403d414582ca 0x514327898f020e 0x18844b280e102ca) (w 0x2b6c307820881c3 0x502070c16501c2 0x1eec2ac85f70fe2 0x18fc3f087d90e76)))) (q (q (q (w 0x188406a84b90776 0x176456588b51256 0x25344ab85b50b7a 0x232c4b882bf0bb2) (w 0x24ac491818312e6 0x41e13680e1025a 0x38406a84ed0fa5 0xf142ae40e1820e)) (q (w 0x2c72083c583038a 0xbec0704141870a 0x4741768924828b 0x1f8439d87f1109a) (w 0x47615286210c7e 0xc440ed826f02c5 0xbb403083d5067e 0x248c2bf89251202))) (q (q (w 0x1884327866f0322 0x22740dc88b5023a 0x51417b81911196 0x476096892b01c2) (w 0x1c0b085db0461 0x166c2df860d0ca6 0x2141888160800f 0x28b42eb85e90bd6)) (q (w 0x16fc2cd801b000e 0x6e070811d000f 0x188425d85c50365 0x193c0cf411d886a) (w 0x26bc3ec863f02a6 0x2b8c08e80b3030e 0x26340d289d1063e 0x58e42b862109da))))) (q (q (q (q (w 0xd8424d83130759 0x263c4b2819100f6 0x58c310898d034a 0x10d44c7801c82c7) (w 0x760b1885709da 0x47627680d50239 0x2820b1c49b12cd 0x3ac145811d0bb2)) (q (w 0x114200ec01d0b7a 0x8041fd40a189da 0x9d40188475029a 0x18c433e8017067e) (w 0x2a3c2eb81910c12 0x10c4310864f12ca 0x28400e411d890e 0x263c10987ec803b))) (q (q (w 0x514070801b003a 0x47200ec01b10ae 0x13b429e411d897a 0x51408e801c829b) (w 0x215c07082f70036 0x1e07080070036 0x6e27681b10a8d 0x188427880751249)) (q (w 0x1f4a00ec12d000e 0x74275898d0202 0x2c444874007800e 0x1e32780070052) (w 0x73200ec63503c1 0x16f407540e1854a 0x3861b780e081d7 0x69a08ec15f0fc1)))) (q (q (q (w 0x16440b9412d809e 0x57e1488230828b 0x5961c2819b0751 0x5ce1e984ef0961) (w 0xb9a0c1c0d311b9 0x122c00640fb81f6 0x7cc07d4191890a 0x2b340d08b3a81f7)) (q (w 0x15cc11582308337 0x183432a8657013a 0xe042e8830b165a 0x1d60eb8074813b) (w 0x13220cfc5d31481 0x16c41d941a78c02 0x6e60ef8b4c8367 0x60e25981830961))) (q (q (w 0x15d42b9804303e9 0x1814305831c839b 0x2fc57b8a3e83af 0x7041e189b683b7) (w 0xc4c0a5812683c3 0x10d2056c171015a 0x3c1fc414b8926 0xc4c05681270996)) (q (w 0x5c602083f8815b 0x2b433785fb1155 0x273424f8ab51622 0x194421d8541034a) (w 0x246a0f9c96d015b 0xa432881f31622 0x52c003890a83e7 0x124c05681f30a7a))))))) (q (q (q (q (q (q (w 0xa444d40ad8a7a 0x18ec586414b9132 0x2474014891083e7 0x82631987da8403) (w 0x69a109c48d00f5 0xfcc54341a78bf6 0x8c10c42158bba 0x229210bc1d50ad2)) (q (w 0x10c0fe4135826a 0xcdc03e404397a2 0xed41db84c880fb 0x13c384820a8437) (w 0x2c0c0d9420b850e 0x18dc0e584e5082a 0x1c44d41b387e2 0x87e34287ae8397))) (q (q (w 0xfe2110c0b916a9 0x13b4259422388d6 0x195c0a88a86844b 0x17442c9860d0caa) (w 0x1c4a441519622 0x76e19c81da846f 0x264a0cfc3f3033d 0xc9c0dc4239933e)) (q (w 0x260c980088477 0x8920c9c4430799 0x17d40164225819e 0x138c2cf812a805b) (w 0x17042cd85f08257 0x18642cb8ac0847b 0x3f423584ca847f 0x2282120c5410a7a)))) (q (q (q (w 0x17f409e42438b1e 0x4f627a82431582 0x19ba121c007114d 0x256c59f81670062) (w 0x229c327861d05e6 0x229c57288a700da 0xc4121889a8063 0x193c30e833e8063)) (q (w 0xe2c4564243914e 0x18ac121822d0ed6 0x1b445380310296 0xc64538ae5114e) (w 0x2af2036c4870425 0xaac0dc414b8706 0x4d61c981348427 0x272116c66d0751))) (q (q (w 0x195433c409d8c72 0x2a426642438706 0x18dc3128499096a 0x67e31b819e8153) (w 0x6a60d485c104a5 0x2b64124c46d07f1 0x226c0008898849b 0x2b7a129c4e109da)) (q (w 0xfda12bc4e50c76 0x15a12ccbd10086 0x137444e405780ba 0xc445286890396) (w 0x574550405d8cb2 0x224412dc63305aa 0x82202ec1cb00ba 0x161c0cf42618bae))))) (q (q (q (q (w 0x2b4036853c833f 0x196401888a504a6 0x19c40ae8b7284a7 0x98a132c5c504c7) (w 0x273c18d82310b8e 0x23ac19f86010c66 0x193c0e582090bb2 0x98e32c8031114a)) (q (w 0x18cc131826500f5 0x196401888a50396 0x225c2bf8253113a 0xc4452889f00ba) (w 0xbc1f5405d8cb2 0x2e82017c407081a 0x17203dc4bd0396 0x18cc16a405d84c2))) (q (q (w 0x72c0ae89a48397 0xfd44a842638c66 0x9c631980cc84cb 0x188402fc64f00bd) (w 0x9e618b819884ef 0xf7213fca6d0969 0x582012c02508b2 0x5862f786770cae)) (q (w 0x66618882470331 0x214a123c49f13d1 0x195c4a742839126 0x3ee31c80fa850b) (w 0xb043f38a1911ad 0x244c014891e8513 0x2c4413489e2851b 0x8a404b428f94d2)))) (q (q (q (w 0x5ce3128172812f 0x1a82142c60d0509 0x18940c142918782 0x78606081e08307) (w 0x2f4214fc49314d1 0x4c008800d076a 0xaae32a8b108553 0x2232016c02d03b5)) (q (w 0xad2158c9370b02 0x99c2ba42b393aa 0x99e318860d13c6 0x614154857f0fb9) (w 0xaac1258487091a 0x19ea154c57d0ba2 0x8640fc84d105c6 0x2c00680230caa))) (q (q (w 0x17c4243848d07ba 0xa4c2e1808d03a2 0x89c154865d02a6 0xcc035808d8afa) (w 0x278a154c4a50002 0x2c4433e813301e2 0x2be2078c5d102a2 0x17a42f785c1041a)) (q (w 0xf741078568841b 0x17ec303820d091a 0x7e44f1800b0cee 0x83633e84a504de) (w 0x83e05981a502b1 0x1cac52680e3014d 0xc5c1b18127041e 0x6ec0e988a1075a)))))) (q (q (q (q (q (w 0x1dc32a86770122 0x123424b801107ba 0x19742be8029090e 0xaa407888b902a6) (w 0x3e412e8367129a 0x4019808d0cfa 0x49e005800f094a 0xb644aa80a71499)) (q (w 0x29e14487290e66 0x22841528543034a 0xf742b481bb03a6 0x5842e085fb0c0e) (w 0xa400581270bd2 0x22e40a9865d0afa 0x9741b382a901e2 0xcc046867d01f2))) (q (q (w 0x21a093c4a50002 0x11d42f78275053a 0xa40534087890e 0x228421f81b5054a) (w 0x19740dd81d303aa 0xcc04088b902a6 0x9e41d640a78002 0x29c2b483dd042e)) (q (w 0x195433b85fb0c0e 0xfec41480870102 0x97407c820d024e 0x12f433e894d06ce) (w 0x3c40a9865d0afa 0xcc15484a5011a 0x1b7442a40878002 0x2fc01487e70d0a)))) (q (q (q (w 0x29c0ed88d6814f 0x29e1528029106a 0x9c2b4802502ad 0xc5c0ca83ad0c26) (w 0x184c1d640258622 0x228431382cd004e 0x54c2be8025014e 0x175c04082a91172)) (q (w 0xc5c07c825d01e2 0x176411883150622 0xcc252808d010e 0x6940aa40258002) (w 0x2284053803d00ee 0xc4401281d303aa 0x197412e80f9062e 0x8c415488b902a6))) (q (q (w 0x23407880870bb2 0x960008033094a 0x48c2a181b1014d 0x158c2f083ad024a) (w 0x74c0ea88a107ba 0x22e40a9865d0afa 0x2042ec82310552 0x17ec07880870bae)) (q (w 0x9452386090c0e 0x401984a5011a 0x178c0058ac8804f 0x2442b283dd0046) (w 0x291c2fd8607004e 0x1974154857d004a 0x129404680f102a6 0x21c2ec80330002))))) (q (q (q (q (w 0x67405388a08047 0x22e42a182f7034a 0x123411e829b0552 0x3c432e802302a6) (w 0xcc00084a5011a 0x24242c2888c8047 0xedc0f987b4804b 0x8c4644027876a)) (q (w 0x81201ec8d5118e 0xbe444b407794b6 0x246003891a810f 0x29e20581930811) (w 0x138448a80231241 0x123402840f189da 0x48e0b881a681f3 0x24fa092c5831651))) (q (q (w 0x91203ac4f500ea 0x8c4a4412780ce 0xbec479415380ea 0x55e4a48153125a) (w 0xa6c44a80190fa9 0x7d412180508033 0x1744318809d086e 0x10c0fe83ef11e6)) (q (w 0xac4012893f0a9a 0x2524000857d02ae 0x24fc5588153125a 0x277c0d08992804b) (w 0x3d407687b0813b 0x2524078854082a7 0x14f2078c19d05f2 0x13b406a84b308a6)))) (q (q (q (w 0x58613482a082af 0x17b42f785610b99 0x25340b384b702c2 0x13b42eb8b210cfa) (w 0x14431480d5090e 0xbdc175816302ae 0x3c649682f501e2 0xbe446b86891291)) (q (w 0x23ca0b0c2f502af 0x584078417185ea 0x5860b8892c81e3 0x151451482ab01f1) (w 0x9449084e1127e 0x3e6078891502c2 0x25643078b11127d 0x3e417c894882c3))) (q (q (w 0x940b0892081f3 0x3e20b0c0f1122a 0x2484270816101fa 0x24540ab892d004a) (w 0x27fa078c2f501e2 0x92c14740f98a36 0x1744155867d00da 0x81a036c57d1142)) (q (w 0x41c0e28549162a 0xf6425941078b06 0x57e14c815e82af 0x48a0b0c5fd0ced) (w 0x1a1c01841238c02 0x4d4448813d113a 0x13454f40318c7a 0x1341f18106826b))))))))) (q (q (q (q (q (q (q (q (w 0x187c131404d826a 0xc403d88a4820f 0x41c02e407b913a 0x1a243418891114e) (w 0x226c44e8031114a 0x164c534405d80f6 0x263402e407b8536 0x8c058889a820f)) (q (w 0xc445281071132 0x94c45340b180ba 0xc4452806d0d0a 0x2c2018c89100ba) (w 0x14c40188393137e 0x114c259403180ba 0x1cec386807680bb 0x6642f6406d83be))) (q (q (w 0x247424685c50ce2 0xbb415585d100fe 0xbd401840779236 0x2c61e087e300ff) (w 0x2cc165818d0061 0x1eec058890b0972 0x17f43078a6711fe 0x115c12e8b2d0752)) (q (w 0x4cc44085b50b92 0xc2c21b807b0bda 0x246c24689190ba2 0x1dc49086851192) (w 0x2474155891a8163 0x246a058c0b1002e 0x161c0e6410794ee 0x4ce31885d10a9a)))) (q (q (q (w 0x7ec08383831236 0xbec4404107859e 0xbbc4594107820e 0x1a1446480b1020e) (w 0x2a8203bc0771242 0x2c61c1825d057a 0x41e05882ed1235 0x1a2434188c91242)) (q (w 0x270203bc077122e 0xe4c08389210d06 0x2dac48d407780ee 0x1dc46486851242) (w 0x41e26a854080ef 0x84a09ac0f504c9 0x9448a413d855a 0x8c41641719242))) (q (q (w 0x8c4884193905e 0x13a41e74195923a 0x246c011890e8343 0x6d60038916834f) (w 0x6f203ac0751259 0x1cba0dec1c3135e 0x14544ff40898112 0x1cba0e6c72f0f1e)) (q (w 0xce405f82c7095e 0x15e20e9c51f0386 0xc20eac5d307e6 0x55c00641df85f2) (w 0x61e197818682af 0x14ac29683e71501 0x1404c80cb0dba 0xb7204cc2a5059e))))) (q (q (q (q (w 0xb3c00282d9027a 0x4f62ee867c8197 0x1cd428d83bd0d41 0x66a04cc0bd0132) (w 0x1cec353806d01ca 0x70c15282cf000a 0x1419b823a8337 0x81616081f3859e)) (q (w 0x8360a782910ed9 0x7ce05c80c103e5 0x32a107c00d076d 0x1a1c44642138e66) (w 0x83e008820e842f 0x1cec353820505b5 0x18bc5114205854a 0xbf4341888a8477))) (q (q (w 0x8f409c888c847b 0x90e18289f0847b 0x14dc252823d12dd 0x2b62122c23d1106) (w 0x14c155846d0446 0x6c45688a29091a 0x8c440863309c2 0xbf4445824510fe)) (q (w 0x220c284823d1106 0x16440904223847a 0x13bc1e981828243 0x8f62c8829e8307) (w 0x1502122cab1110d 0x209c029425381fa 0x1a1444680ad04c2 0x21da029c2451116)))) (q (q (q (w 0x138402982238446 0x98e342822280a7 0x223400380531101 0x14e122888b04c6) (w 0x14c44186890445 0x17641d586788447 0x21dc09c8216848b 0x220c111888b05fa)) (q (w 0x10ec126405380a6 0x6a631281a88273 0xc206ac0d50061 0x3440184217859a) (w 0x88e311803081a3 0xc2126c2f70061 0xae4180426385d6 0x76615c81d884cb))) (q (q (w 0xc2134c5cf0061 0x3bc01842758b7a 0x9e6283803081df 0x5e2051c0a30061) (w 0x3ac01841798572 0x58e0b1803081d7 0x60a018c0f10061 0x1dc48f40f18572)) (q (w 0x15d450d81368307 0x2fc19c822e826f 0x126426b83ec845f 0xa3e00380b68513) (w 0x19da14cc19713e5 0x9214ec6330caa 0x209c46940258052 0x18342bd84c707e6)))))) (q (q (q (q (q (w 0x544588867d05ca 0x20e2014c5d10556 0xd4c0ac41518326 0x1eec53e829082b3) (w 0xf040e941938782 0xa7e558891a83a7 0xbf448f42a9923e 0x27e40cc85ea855b)) (q (w 0x232403b82ac8333 0x15c27787ea855b 0x166407842b18252 0x1154235820e81e3) (w 0x18942ce897f0836 0x126c30984ef07a6 0x3c4158812900ae 0x1da02bc17304f2))) (q (q (w 0x126c10740f1800e 0x17ec0914129893a 0x5ce315805e8247 0x18bc26f82490475) (w 0x17a11dcab10876 0x14a124c6330446 0x2ac4040427985f6 0x1c15442b18fda)) (q (w 0x8c45940f181e2 0x102215ac8b51162 0xa6c0294037806e 0x3b407a88f68537) (w 0x160c1e0820c81db 0x15602a8052841b 0x14a15bc6830f71 0x11bc04542b985fe)))) (q (q (q (w 0x89c14a80970136 0x249202cc059035a 0x70c49183e317a2 0xd9c53b89248117) (w 0x1d5c05381ff0422 0x22c26280df04a2 0xb3c00281c10386 0x1dbc3eb87930b0a)) (q (w 0x1f8439d80e50fbe 0x27ea045c2a5168a 0x2f442e882590616 0x2c6442640978b0e) (w 0xc2c1d489f106ce 0xc7c41889c3124a 0x1b44ef88cb013a 0x249c16780050d0a))) (q (q (w 0x1a9c39d80e50b0a 0x22c1528b450fc2 0x24a2000c5850002 0x160cf85871436) (w 0x213400180db0459 0x20c436189f1018a 0x2a440c983390d32 0xa9456681c3124e)) (q (w 0x27e2001c1c7063e 0x22e2e886330162 0x134036807d0005 0x1c3435387bb0ede) (w 0x1f843ec87df0e76 0x24ac2c282a5168a 0x17b2001c1c31562 0x2c42026c5c900ba))))) (q (q (q (q (w 0x29e10a807d8c1a 0x1ec2c984551252 0x174414e830b112a 0x134c515857a80f7) (w 0x25341c183810c1a 0x17441f98a771622 0xc03f40b18c62 0xbbc0298631116a)) (q (w 0x14491808b125a 0x24a421b89010616 0x174414e807b0162 0x15fc58c807e8007) (w 0x21341b38ab11256 0x22d40018917070a 0xaac49440058702 0x240421b830b028a))) (q (q (w 0x640994005800a 0xe0c1c080051246 0x29a40428928800b 0x19e432a830b1436) (w 0x162e88631000a 0xbbc45a800100fd 0x24040da892d00a6 0xc48b80050b22)) (q (w 0x142c98ab11256 0xe39380528003 0x2032002c25d0751 0x6640788170046) (w 0x166c476407b8312 0x22e2c88272810b 0x1ecc27280030f41 0x202058c79b000e)))) (q (q (q (w 0xb3c00181850116 0x1ecc1dc80b1004e 0x10fc21c83b5000e 0x8e2001c79b0866) (w 0x136c01384b70166 0x70c00187a90c42 0xecc1db80070f66 0xbec029879b0b02)) (q (w 0xbf447b87b10007 0x15f411c408180fe 0x16fc2b581790376 0x28040598081010a) (w 0x1c3d984db004e 0xee403f82fd11ee 0x9e3d886210766 0x1ec2040c68911ed))) (q (q (w 0x13644784085800e 0x16cc3dc83b70102 0x1ec41d980270f5e 0x14a013c0850f66) (w 0x265400140818b42 0x1a243d7863302ba 0x1ec421f80270402 0x86a001c4390866)) (q (w 0x804042c63309c2 0x9c21c8433087e 0xac43d880030f72 0xe21c8433087e) (w 0x55a045c013041d 0x10c40d440b181ae 0x35e2748a26818b 0x5ca06dc6330271))))))) (q (q (q (q (q (q (w 0x138429b40df8c2e 0x2e005805881cb 0x9202cc22f0049 0xa4c02940998132) (w 0x4e62cd80528267 0x14a0abc59300a5 0x18402941738516 0x16e02d805280c3)) (q (w 0x14a0bcc2f100a5 0x7b4029418583d2 0x6a60e880528327 0x14a0e0c24d00a5) (w 0x7ec0fa40538432 0x7660fd81d883a3 0x9920f4c1fb0541 0xc12441ed83f6))) (q (q (w 0x10cc21c843f0402 0x1a0c001c0270f62 0x158c12781d8804f 0x1fc10f41d98ad2) (w 0x7ee3188ace83eb 0xc34282790f5d 0xadc07287b283ff 0x15c3d042018006)) (q (w 0x83e2c085850f36 0x8060018201043d 0x1eda10ac21f0005 0xecc31281d90b0e) (w 0x2a5a0ecc1ff0772 0x1df431f87e10336 0x1e6c10081ff041e 0x89400a821503b2)))) (q (q (q (w 0x9bc0e840158766 0xc00a82b683b3 0x7fe0258b46802b 0xe001801503e9) (w 0x9c3dc80850329 0xc219843f0872 0x23dc55887b68007 0x6a402940038006)) (q (w 0x7440ab40158266 0x174430685730af6 0xbf446740279622 0x5cc11840859562) (w 0x5ac33841338266 0x282c0ff879482d7 0xc7c0b541958b06 0x6e445e832f1292))) (q (q (w 0xcac3838195127a 0x3044a080b90642 0xdc103416b8316 0xde3b687070096) (w 0xa9c2db80890581 0x1034204827d08ba 0x160c0e183c1024a 0x2e4060869b14be)) (q (w 0x108418c404b8316 0x73439887e307d6 0x87415382c10e5a 0x2262c181c30782) (w 0x16d42bd85d50185 0x25244f687e30a92 0xf0439681cd0e62 0x5bc14140c38b06))))) (q (q (q (q (w 0x79c15180f704be 0x71c16088bd01d2 0x45c49e86370186 0xaa4214803b08ca) (w 0x1db437180bf1072 0x1a3c37f86cb0dae 0x2240ca81dd07c6 0x8843e28a5f0ed2)) (q (w 0xf040e18583006e 0x2e4060870702d6 0xbc43c89410316 0x62c52f8769080a) (w 0x70c2c180370096 0x1c1c3b6816b0782 0xb02017c8791282 0x1e3435387311616))) (q (q (w 0x11e42db84a90f22 0xdc52f802f080e 0x250443c876d02d6 0x62c2c181c30782) (w 0x184040841c805f 0xee26f8240806f 0x12e34280011195 0x2492044c3db1401)) (q (w 0x1bc00540c39562 0x131423084c28017 0x4fc000892480df 0x30c49581b5125a) (w 0x19c2074c4bd0003 0x24b208bc5c50332 0x12e492804b16d6 0x1e541038047132d)))) (q (q (q (w 0xc9404e80b50372 0x70c566806d066a 0x1a9c0e4870d038e 0x18cc0ae4047854a) (w 0x27611180e680db 0x234a073c63304ed 0x17440ab829d022e 0x233c08bc2610c66)) (q (w 0x2fc28b8b0e827f 0x3ac41288c702bb 0xa742ec84a304ee 0x23342c086330c9e) (w 0x16040ae40eb84da 0x71c4d0880882bb 0x26cc09d831f172a 0x274463815d104a))) (q (q (w 0x4fc07588d3131e 0xc1368261119a 0x4fe03689b281d7 0x233a075c25b01d5) (w 0x1f5c31f854b04f2 0x23ac1b389530e66 0x1c03b868901b2 0x5be036867082d7)) (q (w 0x18041a0806d119d 0x18cc46c84cd001a 0x1c9c497406d84c2 0x136c272890f120a) (w 0x180402f406d80da 0x98431983f909a6 0x340c883d0832b 0x654272808111b2)))))) (q (q (q (q (q (w 0x984319806d00b6 0x1dc075826d02d6 0x1b60258689000e 0x1dc036825b1151) (w 0x1b60258689000e 0x95c07b83f910c9 0x260a07bc261093e 0x231c412815d059e)) (q (w 0x3409d898f119a 0x3409f826101ee 0x9b4130806d01ee 0x1a24003807701d6) (w 0x72c051406d8096 0x9d404e800d048e 0x153c03680ef0446 0x3ac13682610c66))) (q (q (w 0x12c344800700ee 0x2844099813680db 0x4ec412815d02ae 0xbb42e882cf070e) (w 0x3de4c788c7013a 0x45c18f811d1011 0x3dc45482a51366 0x174414e8261119a)) (q (w 0x17140b78633013a 0x174414e800d01ef 0x9b413080eb00da 0x12c344800700ee) (w 0xa7407b801080db 0x1da075c2610ba2 0x233a07bc00704b6 0x1b407b826d01d6)))) (q (q (q (w 0x12c344800700ee 0x3ae341893e80db 0x45e2f680f78ba2 0x53c3b787df1011) (w 0x24dc23d8a5302ae 0x3ac2e880430bd6 0x122c24889091032 0x134a08bc683022e)) (q (w 0x44235894d01ea 0x3dc319829d0bda 0x1b42528171022e 0x2cb207ac04b0d06) (w 0x442e4825d13c6 0x23cc07585d1053a 0x3de34184a502e2 0x95409783a502a9))) (q (q (w 0x19dc33e81cb0cae 0x18cc007843b0bae 0xfd4142400f84e2 0x3ac113814b03e2) (w 0x18cc07a800f01ee 0x1b447984a502e2 0x24fa007c04b0d06 0x1a0c479800f0616)) (q (w 0xaba007c06d0096 0x1b4479800f15fa 0x75409b400f8096 0x17440ab8193053a) (w 0x5c4319829b127e 0x57401840eb894a 0x10c49f40f5926e 0x3c41d80eb01ea))))) (q (q (q (q (w 0x12c03688f30d06 0x3ae13c88f2801f 0x3d61c08a4d03ed 0x24dc156852914ee) (w 0x2c0a07bc15b0086 0x15ea08bc49909b6 0x3dc1fa811700fa 0x71a03ec6310ba2)) (q (w 0x3de03f8165063e 0x22fc40487e10d4e 0xe14596861101f6 0xc2c49b807d10aa) (w 0x24fc48a85d10086 0x1a0c344800f01d6 0x3e025806d11e6 0x51421b82ab00a1))) (q (q (w 0x3d41d4407d8616 0x215418f81a30a52 0x66c07b8b3b1076 0x1a9c03f8945054a) (w 0x2d1449b87e1179a 0x1f448480970b0a 0x1a24156893f0616 0x12c341806d11e6)) (q (w 0x10dc14e805080fb 0x2424144893f0ba2 0x11c49b40eb922a 0x3405880c51076) (w 0x136c0a987e10cea 0x251447c807f0c7e 0x1332023c5850932 0x22fc023849909b6)))) (q (q (q (w 0x24fc2e8829d05de 0x1f4319891501d6 0x1b447986830d12 0x113c5cb40478096) (w 0x1eec14886930abe 0x1f6406080b903c6 0x70c404818b0422 0x24dc529847b1212)) (q (w 0x8cc0e881fd0242 0x29dc1b3825d0706 0x22fc03f88f90ba2 0x24fc252817105de) (w 0x1b44798683008e 0x23cc13c800f0096 0x82007c04b00da 0x48a010c157030a))) (q (q (w 0x2c4426e805f09c2 0x3c327863304c2 0x17ba023c00700ee 0x15e42a485eb0236) (w 0x6142ea802102e6 0x138429e402182ae 0x4d406480028097 0x1b62fd816080bf)) (q (w 0x233c0238685127d 0x68408080d680fb 0x30613581e88163 0x161c0cf882900a1) (w 0x15cc11589e2818b 0x17440ab80210266 0x8632b860d0c62 0x20ec02881a513e5)))))))) (q (q (q (q (q (q (w 0x245405f84e108a2 0xc448a818b02e2 0x2c44529847b0042 0x5c42e880c5126e) (w 0x1f41558909122a 0x86023800f0d0a 0xfdc235826f0055 0x10c5e881fd018a)) (q (w 0x19f458882ab0b0e 0x12340a6402b8ba2 0x841558051018b 0x11c007807d0d0a) (w 0x1f8c4a5818c80a3 0x20640af85ed0b6a 0x1b44a681c3025a 0x24dc58886570ba2))) (q (q (w 0x1eec3f0870d090e 0xec40ab863f0fb2 0x1f401080510056 0x1a140238909001e) (w 0x11ec02386850062 0x1f4023800f0056 0x13b459040218d0a 0x92c13386768057)) (q (w 0x842498591047a 0x1f431885d1001e 0x11e2c388288043 0x1234010804b0079) (w 0xaac469800f0c7a 0x134a025c07d0042 0x253402583f30052 0x18f42e8800f007a)))) (q (q (q (w 0xa6010807d0c62 0xa415580c511a5 0x86010800f00fa 0x1744534824b04cd) (w 0x3c0508020807b 0x4400140218052 0x27ca006c00d0026 0x2c6442540118356)) (q (w 0x14c403b82b50046 0x3940074013801e 0x8e00781a70042 0x3c0118ac50041) (w 0xa6243800c8047 0x2722025ca770045 0x18c4013857b007e 0x2c4430685d1129a))) (q (q (w 0x12342e485ec804f 0x9c1f9800d007f 0xe0c04682970026 0x12c1b3825d070a) (w 0x174400782ab0042 0x4e010807f0046 0x4f4006848d0035 0xe9400b401b8556)) (q (w 0x97414b803f001a 0xaac2e880130036 0xbbc010800f0046 0x6c40078b250042) (w 0xa007c021001e 0x32009c05500b6 0x1384579401b904e 0xa74053800c8043))))) (q (q (q (q (w 0x18c455940238ba2 0x9c099822a804f 0x17443188a130576 0x762013c2ab02ae) (w 0x6a01fc1fd0086 0x10e3198a8f015a 0x174415580470019 0x12e3128088808f)) (q (w 0x115c2fe8245055d 0x68c25984b5036e 0x146067805d019e 0x82202ac49900bd) (w 0x252449e805b8ba2 0x24fa02fc68700bb 0x1de558868701be 0x137411d407d80be))) (q (q (w 0x6e26f803b0036 0x3201dc07d0186 0x2260cb80170532 0x123400682ab01b5) (w 0x23629e84510926 0xec49580a189c2 0x145446b403b80fa 0x286a03ec8c71196)) (q (w 0x8e2e880230616 0x29e1ea80ed1509 0x29c0db814b055d 0x9fc2fd85fd127a) (w 0x126453680cf0346 0x145428c89131072 0x235425e892b00ba 0xec46a80e50076)))) (q (q (q (w 0x3240208002814f 0x231c24c80ab02d2 0x139c31788250a2e 0x29c17e803b1196) (w 0x128406f807c8083 0xec05382fd0082 0x56200dc0a70036 0x2a4001403b80e2)) (q (w 0x12d408580548007 0x12e069804a8083 0x12f453684990081 0x24d2020c9130da2) (w 0x10405f81750316 0x10646a89071072 0x29b409a804b0005 0x6e2001c499097a))) (q (q (w 0x80a025c06700ca 0x124404d85ed0206 0x12c5054055835a 0x15440b404b809e) (w 0x18c086810f0096 0x23d44a081470286 0x1cbc352872d0d22 0x12e0c08339038e)) (q (w 0x17f4057804d04b9 0x3402580b3096a 0x256c33a829d10a6 0xc49a85d10616) (w 0x6c25e849914da 0xe4a4892b1072 0x74c49a85870045 0x1044a480031226)))))) (q (q (q (q (q (w 0x20e445e893d12be 0x235417788d5120e 0x24d2001c8d501ca 0x17c0014041808e) (w 0x6ca001c0a11256 0x2eec56c8613154e 0x16441f8804b83f6 0xe00184e5127a)) (q (w 0x18cc0d1803b05a9 0x84001403b820a 0x257c02d80b6809b 0xa02ac93d1256) (w 0xa44017405b84e2 0x241c02a801b097a 0x244c08a802f9256 0x16c46a8003167e))) (q (q (w 0x24ac02d88d5016e 0x14414e87ec80b7 0x136c31b85d10cea 0x2354001893d0932) (w 0x114076810880a3 0xec0028a0b0016 0x2cc40b831f03e6 0x8340e689df0e0e)) (q (w 0x24d40e182910316 0x79418580230b0e 0x250400d80511226 0x252400181a3127a) (w 0x15402d88d504b6 0x2da002c9071256 0x144958003167e 0x1a1c13689488007)))) (q (q (q (w 0x244c01789350017 0x134002892b0006 0xfc4272804a8007 0xe49e80030b22) (w 0x41a002c687127d 0x186c24c84e703d6 0x8e55888ce8037 0x2492017c0770109)) (q (w 0x20d200dcab10036 0x10c010807503a6 0x2414492890f125e 0xae4558823f0036) (w 0x256200dc02f09ce 0x144928aeb01fa 0x4ac59c86010046 0x2ac427382fd0036))) (q (q (w 0x8dc48f40038006 0x4401a40058006 0x6e039893c8023 0x25c49a81ef1675) (w 0xc48f82a5127a 0x22f400d88530a52 0x8e001891f05de 0x73a017c01b10a5)) (q (w 0x19540578367007e 0xc2c21b856f0fda 0x22f4152893d031e 0xffc001891f05de) (w 0x257c011801b10a6 0x38c017401b91aa 0x247c00d82ef117a 0x33200dc8d50006))))) (q (q (q (w 0x214c1c2824303ae 0xc2c49e40238a52 0xd9c06e402f9286 0x38c49e830b0752) (w 0xa94011802f10a6 0x20e40d182ef117a 0xc48f80050672 0x1600d831f11aa)) (q (w 0x6e25286d10039 0xc48f828f0009 0x144ec892a800b 0x1240ee8038803b) (w 0x2b5402983e700f2 0xc3a011c5510272 0x1a438c81110c92 0x14ac2968023126a))) (q (q (w 0x6bc40b816d0502 0x24ac4a088f50212 0x38c1b782a5000a 0x1ce4372827b0e6e) (w 0x61c05d80b50166 0x26bc4ef82350376 0x1c4a480bd0e6a 0x22f44af8397065a)) (w 0x11c003123e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15034138720),(1,14429388853),(2,136347495702581),(3,2072663),(4,10671595667),(5,1117018609723121729),(6,14631420108),(7,121),(8,41210631921582847552719897488069410936),(9,9799016488),(10,8560320669634796781608),(11,15101190304),(12,9150598488138068394000),(13,139102516600952),(14,1117009816247533621),(15,88517128732700),(16,15101255837),(17,337596000833227119468531058870805879578653),(18,8322211925),(19,15503450152),(20,123709689569484),(21,15101239441),(22,563009332753899549),(24,16912449588),(25,1843401),(27,972891882211819560),(30,138004280434896),(32,9150625515782743720036),(35,127008962781390),(41,8560081975006121230376),(43,15369674953),(44,26297272802364132197392413),(46,136353871265912),(48,13490004008),(53,1499308),(54,2007278),(55,188022327468054),(58,138555176222816),(61,614086269459063245078933020701),(63,1581108),(64,15638011944),(65,1076477972511776935),(66,2039872),(67,136902620020788),(68,123709689159837),(69,119860929085644),(70,15101264087),(71,16779247736),(72,16980426966),(73,1433759),(74,3210062261838185570311),(75,1040457422366900417),(76,2150150845246279905318837460312095),(78,16980222004),(79,842261101920100502),(81,1139516270854783028),(82,716158662750683284),(88,123709353992393),(94,11437373174605322559519),(96,7084346956006177234985),(99,74961702823783672702181417),(101,767554863178799545422083964932),(104,10000310324),(106,14295408692),(112,250090184470570409514183761951),(115,16980304085),(116,15033172055),(118,1117010915222388856),(119,139102650622004),(120,2072790),(124,12544348975606958497865),(137,1035913681906868245),(140,16711991350),(146,89464237222577361335427080),(147,1052281676603528315020660416529),(148,117112150016204),(152,954875284611965063),(156,15638241320),(160,13893116063),(164,837758051981418645),(168,9150598488138068492316),(175,12483698833),(177,123709756710964),(179,864796144030818462),(184,138552828133500),(187,1117016416135872540),(188,1499176),(190,9150611947249232846885),(193,16644751446),(195,11363757335096324431892),(197,3726625148993387438100),(212,125905692565544),(222,1032507282617047744532183425065),(224,426024),(233,37782658488106155097006109),(237,562996686222671901),(239,2039860),(240,3136275284443835736069),(246,1116998272918396969),(258,71947000835518941093781409164471451652),(260,16980492503),(261,2109551357672841624852033526038545),(265,1022570511271587882051303555076),(267,9002857882567748780084),(272,14647097636781151133702),(273,16980549684),(280,12483674284),(287,16711983320),(291,76473634987712128990503090),(297,15101264023),(304,16980304079),(305,1499188),(308,972894631594852404),(326,1139547059529613432),(327,1116958684795822145),(332,123708816744605),(335,16711860310),(340,14362280022),(341,1892571),(345,9298230997419579539653),(348,2039848),(459,26296534901074886576562205),(470,14698561690),(472,1135034664748851407),(552,15101264079),(622,15101255881),(656,250091696365714678103039680517),(679,15436906723),(691,1062977070777794724),(742,1135037413527748780),(830,1949886),(921,3383607),(937,3547457),(954,14610298737421724516418),(967,3514709),(1001,139102718173332),(1014,1117012568181407864),(1068,15101255825),(1075,12544348975607361216585),(1132,1108005919353659542),(1150,119303454752840),(1190,1949907),(1199,8053588008),(1224,123709555286176),(1239,3416373),(1242,2793781),(1257,123709555343519),(1260,15101239455),(1261,136903425425460),(1263,1387141674270367780),(1273,15101173920),(1322,1040450275608019076),(1334,119311306784854),(1368,2040039),(1378,15101239489),(1390,1108009217821393055),(1401,15101264029),(1416,2048231),(1422,1695934),(1425,123709554942109),(1427,15101141151),(1431,15101141137),(1438,1531279404348022804),(1457,15101141149),(1464,15503646879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x127425a85fd011d 0x1449584ed0026 0x1cd44d781870166 0x214c0038949017a) (w 0x247c45e895f003a 0x94c011402f8006 0x241c00e8853005e 0x76002892b09da)) (q (w 0x74011caf31071 0x76002892b09da 0x170c0fc81310acd 0x5609c80150352) (w 0x940c389b51679 0x22408f80a4805f 0x5449a802f0166 0x9c00f809f0462))) (q (q (w 0x26442982990126 0x14495832f1282 0x257c48381db1072 0x244c01288bd054a) (w 0x3fc001891f003a 0x540048012802b 0x214c15281db1072 0x9419789410132)) (q (w 0x7448988bd12be 0x2c8c4838003123e 0x2640ed88531072 0x744898025065e) (w 0x24ac48f8941120e 0x257c1528003000a 0x24ac5938009917a 0x11c40414013800a)))) (q (q (q (w 0x9ec0dd82b300a6 0xcb41cb89df000e 0x5dc05e8735135e 0x124c20f803700ae) (w 0x24279808100c2 0x4c42980051256 0xc48f88bd12be 0x20e40d28990800f)) (q (w 0xdbc003891300b2 0x24279801310a6 0xc48f88bd12be 0x1e0bc80051256) (w 0xc48f80c7072d 0x276442984ed000e 0x144958ac511aa 0x1449584ed0046))) (q (q (w 0x5040084009917a 0x3e43ba4011870a 0x1e443cb886700de 0x62c05c8221040a) (w 0x24f404b89350386 0x784012894111ea 0x22f41528907012a 0xc48f80091226)) (q (w 0x444294013800e 0x69400980d901c6 0x22f415281db1072 0x247c0048913004a) (w 0x26002892b0006 0x7b2008c2ab1279 0xbbc004c0070012 0x4940de87068027))))) (q (q (q (q (w 0x12d40a48540802b 0x8a43f68129075a 0x189429e806b091a 0x244ec8015126a) (w 0x241c0278839065a 0x4c46a8007050e 0x56002892b08a2 0x10200dc01b0519)) (q (w 0x1c00a84510b06 0x24ac276893d120e 0x5f41054015800a 0xd9c01e857d0b0e) (w 0x1c2438b1d1622 0x214c0bf832d120e 0x24ac004893d16e2 0x20e400988d5000a))) (q (q (w 0x74c00a89128027 0x1c0098047126a 0x20e448380051256 0xc004801b1292) (w 0x161c2f44013927a 0x74c01689350b6a 0x205c24b802b1226 0x252449e85d10026)) (q (w 0x1c00188390036 0x2448380051256 0x27cc00887ec800f 0x1c0d28009802e) (w 0x24ac01980051256 0x24449f4005800a 0x1e0028ab10006 0x1a008c4eb0a81)))) (q (q (q (w 0xae400240078d0e 0x5604280048027 0x6740084007800e 0x24bc07088508023) (w 0xc15480051562 0x1d41978011002f 0x400280f1002a 0x22e2008c0130006)) (q (w 0x4417980051562 0x1c00084eb047e 0x2ac448780050006 0x1a1c00a4011800a) (w 0x2ac411f892e8037 0x400284f5000a 0x44a00ec003000e 0x15440c580171646))) (q (q (w 0x1455884f5003a 0xcbc00380010026 0xaa40088025002a 0x2ac408c40018006) (w 0x3a2000c0050002 0xaa400880250036 0x5c45c40078006 0x2ac44828b2705e6)) (q (w 0x5419782b90002 0xc1548011004a 0x1400384f5047e 0x12340144001801e) (w 0x121c01e8b108007 0x40ef4005808e 0x40738030800f 0x4407880308023)))))) (q (q (q (q (q (w 0x3c46a40118002 0x5600081c08027 0x5e007807f11a9 0x400b800f0015) (w 0x5e00089da8017 0xa7a005c0070015 0x3c489401b804a 0x7e0008216803b)) (q (w 0x88a011c00101a1 0x413440258002 0xa600080ee804f 0x28a016c00104c5) (w 0x4043402f8002 0xc600080308067 0x35201ac00102c5 0x403f40378002))) (q (q (w 0x6000809c8073 0x2ac401dc00f1255 0x12005c00b124a 0x2c003893d0b0e) (w 0xcc4834005801e 0x5c400d828c8017 0xe400388d48037 0x3b452a4033801e)) (q (w 0x340178246807b 0x18cc01282610002 0x1a1c01d40018052 0x5e00b801c804b) (w 0x5c00880250025 0x11d2008c0070072 0x173420785ed0182 0xec44a68167004e)))) (q (q (q (w 0xac5938b1d0bae 0x2c400684930072 0x1f4c0028015006a 0x3c005802d006e) (w 0x5c008853111fa 0xaa4536808c8017 0x714109400d801e 0xe84105874d037e)) (q (w 0x38c1b788390666 0x5ec0d28583050e 0x22f44a4881710a6 0xc2a18941126a) (w 0x1c01589d90fa6 0x5401b803509da 0x5c006800f000a 0xcc01680110016))) (q (q (w 0x153a006c4a50017 0xc400082090ba2 0x24ac46a891f0d0e 0x23541478005001e) (w 0x1374000c00f1256 0x4e007805c8023 0x8c0b38365003d 0x19f403686110cae)) (q (w 0x24f42e88b11007a 0x56c1b7820b0376 0x22f432c89350b06 0x624008890709c2) (w 0x20e41998859102e 0x4c00788d50042 0x4600280150002 0x274c46c848d0115))))) (q (q (q (w 0x4442980f315ba 0x18cc00784e108a2 0x49a008c02d0002 0x1ccc06585b9037e) (w 0x14841d0874d0ea2 0x5428f8333050e 0x2cbc00c40138016 0xdbc071817f0026)) (q (w 0x2c9c5b1885302a2 0x60c00d89351282 0x340078907117a 0x22009c0050016) (w 0xe82004c1a5001e 0x17b413d815f00f6 0x195c1b386670b6a 0x1fd4001867d0c8a))) (q (w 0xaac2e88b110ea6 0x12a449e87910f1e 0xf0400d83330a3e 0x2c006800f126a) (w 0x240a84003800a 0x446a80130006 0xb4006800f0022 0x39000e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h41 h44 h51 h58 h59 h64 h76 h81 h92 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3900,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1819,(R u121 Z2933 121)⟩,⟨⟨(R Z326 u5 5),Z4024,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1190,(R Z2035 u56 56),(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4105,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u92 Z1442 92),(R u37 Z2285 37),Z3501⟩,⟨Z781,(R u127 Z1586 127),Z2662,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u37 Z1873 37),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z414 1),(R Z4043 u51 51),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1229,(R u121 Z2106 121),Z3328⟩,⟨⟨Z651,Z4131,Z651,Z651⟩,Z1501,Z2349,Z3546⟩,⟨Z813,(R Z1627 u28 28),(R u120 Z2692 120),Z3747⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1084 21),(R u101 (R Z1904 u69 69) 101),(R u92 Z3093 92)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3408⟩,⟨⟨Z690,Z4156,Z690,Z690⟩,Z1527,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3601⟩,⟨Z897,Z1726,(R u120 Z2791 120),Z3783⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3993,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R u64 Z3172 64)⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,(R u92 Z1373 92),(R u76 Z2256 76),Z3458⟩,⟨Z740,Z1547,Z2579,Z3642⟩,⟨Z942,Z1763,(R u120 Z2888 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1014 u28 28),(R Z1842 u44 44),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4028,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1206 u56 56),Z2048,(R u64 Z3283 64)⟩,⟨⟨(R u76 Z613 76),Z4112,(R u76 Z613 76),(R u76 Z613 76)⟩,(R u21 Z1461 21),(R u101 Z2322 101),Z3510⟩,⟨Z791,(R u127 Z1595 127),Z2675,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u37 Z1879 37),(R u121 Z2982 121)⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3341⟩,⟨⟨(R Z666 u69 69),Z4136,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1510,Z2389,Z3563⟩,⟨Z818,(R Z1656 u128 128),(R u37 (R u21 Z2719 21) 37),Z3756⟩⟩,⟨⟨⟨Z148,Z3969,Z148,Z148⟩,(R u85 Z1105 85),(R u37 Z1910 37),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z489 76),Z4069,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 Z1325 92),(R Z2217 u111 111),Z3418⟩,⟨⟨Z698,Z4165,Z698,Z698⟩,Z1533,Z2488,Z3612⟩,⟨Z903,Z1732,(R u120 Z2795 120),Z3817⟩⟩,⟨⟨⟨Z262,Z4001,Z262,Z262⟩,(R u85 Z1157 85),(R u37 Z1973 37),Z3193⟩,⟨⟨(R Z536 u12 12),Z4087,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u92 Z1421 92),Z2260,Z3469⟩,⟨Z747,Z1554,Z2591,Z3651⟩,⟨Z969,(R Z1788 u51 51),(R (R u120 Z2906 120) u128 128),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1020 92),Z1851,(R u121 Z2941 121)⟩,⟨⟨Z376,Z4035,Z376,Z376⟩,(R u120 Z1218 120),(R u120 Z2053 120),Z3318⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,(R u85 Z1475 85),Z2336,Z3519⟩,⟨(R Z803 u12 12),Z1600,(R u120 Z2679 120),Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3952,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1889 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),(R Z2164 u110 110),Z3359⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,Z1514,Z2435,Z3570⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3765⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3974 u51 51),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1110 85),Z1931,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z499 76),Z4073,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1353,(R Z2221 u111 111),Z3428⟩,⟨(R Z719 u110 110),Z1539,Z2541,Z3617⟩,⟨Z922,Z1751,(R u127 (R u120 Z2837 120) 127),Z3833⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u76 Z544 76),Z4092,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u76 Z2265 76),Z3488⟩,⟨Z751,Z1561,Z2639,Z3661⟩,⟨Z981,Z1799,(R (R u120 Z2911 120) u128 128),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,Z1867,(R u121 Z2974 121)⟩,⟨⟨Z404,Z4039,Z404,Z404⟩,(R u120 Z1224 120),(R u121 Z2093 121),Z3323⟩,⟨⟨(R Z644 u5 5),Z4125,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1490 85),Z2345,Z3525⟩,⟨(R u76 Z808 76),(R u64 Z1615 64),(R u120 Z2685 120),Z3742⟩⟩,⟨⟨⟨Z113,Z3958,Z113,Z113⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u121 Z3040 121)⟩,⟨⟨Z469,(R Z4058 u51 51),Z469,Z469⟩,Z1288,(R Z2168 u110 110),Z3384⟩,⟨⟨Z683,(R Z4148 u51 51),Z683,Z683⟩,Z1519,(R u64 Z2451 64),Z3578⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2771,Z3774⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3983,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1130 21),(R u101 Z1938 101),Z3158⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),Z2252,Z3446⟩,⟨(R Z723 u110 110),Z1543,(R Z2562 u58 58),Z3635⟩,⟨(R Z930 u81 81),Z1756,(R u127 (R u120 Z2841 120) 127),Z3859⟩⟩,⟨⟨⟨Z305,Z4020,Z305,Z305⟩,(R u85 Z1171 85),Z2016,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z550,Z4099,Z550,Z550⟩,(R u92 (R u76 Z1436 76) 92),Z2270,Z3495⟩,⟨(R Z775 u111 111),(R Z1577 u63 63),Z2645,Z3668⟩,⟨(R Z988 u81 81),Z1814,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3901,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1001,Z1822,(R u121 Z2934 121)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,Z1193,Z2042,(R u64 Z3276 64)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4106,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u21 Z1449 21),(R u37 Z2290 37),Z3505⟩,⟨Z785,(R u127 Z1588 127),Z2663,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1057 21),(R u37 Z1874 37),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R u121 Z2109 121),Z3331⟩,⟨⟨Z654,Z4133,Z654,Z654⟩,Z1503,Z2353,Z3547⟩,⟨(R u76 Z815 76),(R u92 Z1633 92),Z2697,Z3749⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R Z3099 u128 128)⟩,⟨⟨(R Z480 u12 12),Z4066,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3412⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,Z1529,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3604⟩,⟨Z898,Z1727,(R u120 Z2792 120),Z3810⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u64 Z3174 64)⟩,⟨⟨Z531,Z4084,Z531,Z531⟩,(R u92 Z1376 92),Z2257,Z3462⟩,⟨Z742,Z1548,Z2588,Z3644⟩,⟨Z944,Z1765,(R u120 Z2889 120),Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1015 u28 28),(R Z1843 u44 44),(R u121 Z2938 121)⟩,⟨⟨(R Z352 u69 69),Z4031,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1215 120),(R u120 Z2049 120),(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,(R u21 Z1462 21),(R (R Z2325 u110 110) u111 111),Z3512⟩,⟨Z792,(R u127 Z1597 127),Z2676,Z3710⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u85 Z1064 85),(R u37 Z1880 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3345⟩,⟨⟨(R Z668 u69 69),Z4138,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1511,Z2395,Z3564⟩,⟨Z819,Z1659,(R u37 (R u21 Z2720 21) 37),Z3757⟩⟩,⟨⟨⟨Z151,Z3970,Z151,Z151⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z496 76),Z4070,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 Z1326 92),(R Z2218 u111 111),Z3424⟩,⟨Z700,Z1536,(R Z2511 u51 51),Z3613⟩,⟨Z904,Z1735,Z2797,Z3823⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4003 u51 51),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u76 Z539 76),Z4088,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 (R u76 Z1423 76) 92),Z2261,Z3470⟩,⟨Z748,Z1556,Z2592,Z3652⟩,⟨Z971,(R Z1791 u51 51),(R (R u120 Z2907 120) u128 128),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1023 92),Z1855,(R u121 Z2942 121)⟩,⟨⟨Z377,Z4036,Z377,Z377⟩,(R u120 Z1221 120),(R u120 Z2054 120),Z3319⟩,⟨⟨(R Z640 u5 5),Z4121,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1481 85),Z2340,Z3521⟩,⟨(R u76 Z804 76),Z1606,(R u120 Z2680 120),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u101 Z1890 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,(R u121 Z1268 121),(R Z2165 u110 110),Z3372⟩,⟨⟨Z677,Z4143,Z677,Z677⟩,Z1516,Z2437,Z3572⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3767⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3978,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z500 76),Z4074,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1355,(R Z2222 u111 111),Z3430⟩,⟨(R Z720 u110 110),Z1540,Z2547,Z3619⟩,⟨Z924,Z1752,(R u120 Z2838 120),Z3835⟩⟩,⟨⟨⟨Z290,Z4017,Z290,Z290⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R Z3209 u110 110)⟩,⟨⟨(R u76 Z545 76),Z4093,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u92 (R u76 Z1430 76) 92),(R u76 Z2267 76),Z3489⟩,⟨Z771,Z1565,Z2641,Z3663⟩,⟨Z982,Z1808,(R u57 Z2923 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),Z1868,(R u121 Z2975 121)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u120 Z1226 120),(R u121 Z2096 121),Z3325⟩,⟨⟨Z645,(R Z4126 u51 51),Z645,Z645⟩,(R u85 Z1493 85),Z2346,Z3531⟩,⟨(R u76 Z809 76),(R u64 Z1621 64),(R u120 Z2686 120),Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨⟨Z476,Z4059,Z476,Z476⟩,Z1294,(R Z2169 u110 110),Z3385⟩,⟨⟨Z684,(R Z4149 u51 51),Z684,Z684⟩,Z1520,(R Z2457 u44 44),Z3579⟩,⟨Z883,Z1712,(R Z2776 u56 56),Z3776⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3985,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1131 21),Z1958,(R u64 Z3161 64)⟩,⟨⟨Z524,Z4080,Z524,Z524⟩,(R (R Z1365 u28 28) u59 59),(R u76 Z2253 76),Z3449⟩,⟨Z724,Z1544,(R Z2563 u58 58),Z3637⟩,⟨(R Z934 u81 81),Z1758,(R u120 Z2842 120),Z3861⟩⟩,⟨⟨⟨Z308,Z4021,Z308,Z308⟩,Z1182,Z2024,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨Z555,Z4100,Z555,Z555⟩,(R u92 (R u76 Z1437 76) 92),Z2276,Z3496⟩,⟨Z777,(R Z1578 u63 63),Z2646,Z3670⟩,⟨Z989,Z1815,(R u121 Z2930 121),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3902,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1011 u28 28),Z1825,(R u121 Z2935 121)⟩,⟨⟨Z343,Z4026,Z343,Z343⟩,Z1194,(R u120 Z2043 120),(R u64 Z3277 64)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4107 u51 51),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u21 Z1452 21),(R u37 Z2296 37),Z3506⟩,⟨Z786,(R u127 Z1589 127),Z2667,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u121 Z2980 121)⟩,⟨⟨(R u1 Z420 1),Z4047,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1239 57),Z2117,Z3337⟩,⟨⟨Z660,(R Z4134 u51 51),Z660,Z660⟩,Z1506,Z2383,Z3559⟩,⟨(R u76 Z816 76),(R u92 Z1638 92),(R u37 (R u21 Z2710 21) 37),Z3752⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z1102,(R u37 Z1907 37),Z3105⟩,⟨⟨(R Z481 u12 12),Z4067,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3415⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,Z1530,(R (R Z2486 u111 111) u128 128),Z3606⟩,⟨Z899,Z1728,(R u120 Z2793 120),Z3813⟩⟩,⟨⟨⟨Z258,Z3997,Z258,Z258⟩,Z1154,(R u37 Z1971 37),Z3178⟩,⟨⟨Z532,Z4085,Z532,Z532⟩,Z1384,(R u76 Z2258 76),Z3465⟩,⟨Z743,Z1550,Z2589,Z3645⟩,⟨(R Z959 u51 51),Z1770,(R u120 Z2892 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3907,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1016,(R Z1844 u44 44),(R u121 Z2939 121)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1216,(R u120 Z2051 120),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z619,Z4115,Z619,Z619⟩,(R u21 Z1467 21),Z2330,Z3515⟩,⟨(R Z798 u12 12),(R u127 Z1598 127),Z2677,Z3712⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u37 Z1885 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3351⟩,⟨⟨(R Z669 u69 69),Z4139,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1512,Z2400,Z3568⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3762⟩⟩,⟨⟨⟨Z157,Z3972,Z157,Z157⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R Z3129 u63 63)⟩,⟨⟨(R u76 Z497 76),Z4071,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1339,(R Z2219 u111 111),Z3425⟩,⟨Z709,Z1537,(R u121 Z2516 121),Z3614⟩,⟨Z906,Z1737,Z2804,Z3825⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4006,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1159 85),(R u101 Z1987 101),(R Z3206 u128 128)⟩,⟨⟨(R u76 Z542 76),(R Z4089 u51 51),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u92 Z1424 92),(R u76 Z2262 76),Z3471⟩,⟨Z749,Z1558,Z2593,Z3653⟩,⟨Z972,Z1796,(R (R u120 Z2909 120) u128 128),Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3911 u51 51),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u92 Z1029 92),Z1865,(R u121 Z2945 121)⟩,⟨⟨Z378,Z4037,Z378,Z378⟩,Z1222,Z2055,Z3321⟩,⟨⟨(R Z642 u5 5),Z4122,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1484 85),Z2341,Z3522⟩,⟨Z806,Z1608,Z2681,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3954 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,(R u121 Z1274 121),(R Z2166 u110 110),Z3375⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,Z1517,(R u64 Z2438 64),Z3574⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2753,Z3769⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3979,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u76 Z501 76),Z4076,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1358,Z2250,Z3441⟩,⟨(R Z721 u110 110),Z1541,Z2551,Z3620⟩,⟨Z925,Z1753,(R u120 Z2839 120),Z3854⟩⟩,⟨⟨⟨Z291,Z4018,Z291,Z291⟩,(R u85 Z1169 85),(R Z2009 u111 111),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u76 Z547 76),Z4097,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 (R u76 Z1432 76) 92),(R u76 Z2268 76),Z3491⟩,⟨(R Z772 u111 111),Z1570,Z2642,Z3665⟩,⟨(R Z983 u81 81),Z1811,(R u57 Z2925 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3941,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),Z1869,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1227 120),(R u121 Z2100 121),Z3326⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,Z1496,Z2347,Z3543⟩,⟨(R u76 Z810 76),(R u64 Z1622 64),Z2689,Z3745⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3961,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),(R u101 Z1896 101),Z3052⟩,⟨⟨Z477,Z4062,Z477,Z477⟩,Z1296,Z2170,Z3390⟩,⟨⟨Z688,(R Z4151 u51 51),Z688,Z688⟩,Z1524,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3589⟩,⟨Z894,Z1723,(R Z2777 u56 56),Z3780⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3987,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1132 21),(R u37 Z1959 37),(R u64 Z3162 64)⟩,⟨⟨Z525,Z4081,Z525,Z525⟩,(R (R Z1366 u28 28) u59 59),Z2254,Z3454⟩,⟨Z731,Z1545,(R Z2565 u58 58),Z3639⟩,⟨Z936,Z1760,(R u127 Z2849 127),Z3862⟩⟩,⟨⟨⟨Z317,Z4022,Z317,Z317⟩,Z1187,Z2029,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4103,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u92 (R u76 Z1439 76) 92),(R u37 Z2278 37),Z3498⟩,⟨Z779,(R Z1579 u63 63),Z2647,Z3672⟩,⟨Z990,Z1817,(R u121 Z2931 121),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3903,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1013 u28 28),(R Z1839 u44 44),(R u121 Z2936 121)⟩,⟨⟨(R Z347 u69 69),(R Z4027 u51 51),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1199,(R u120 Z2045 120),(R u64 Z3280 64)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4111,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R u21 Z1456 21),(R u101 Z2320 101),Z3509⟩,⟨Z787,(R u127 Z1592 127),(R u120 Z2674 120),Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u37 Z1876 37),(R u121 Z2981 121)⟩,⟨⟨(R Z429 u41 41),Z4048,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u57 Z1242 57),Z2135,Z3339⟩,⟨⟨(R Z665 u69 69),Z4135,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1507,Z2387,Z3560⟩,⟨Z817,(R u92 Z1644 92),(R u37 (R u21 Z2716 21) 37),Z3754⟩⟩,⟨⟨⟨Z147,Z3967,Z147,Z147⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z486 76),Z4068,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1314 u28 28) u58 58),Z2205,Z3417⟩,⟨⟨Z697,Z4159,Z697,Z697⟩,Z1532,(R (R Z2487 u110 110) u128 128),Z3610⟩,⟨Z901,Z1729,(R u120 Z2794 120),Z3816⟩⟩,⟨⟨⟨Z261,Z3999,Z261,Z261⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R Z3183 u58 58)⟩,⟨⟨(R Z533 u12 12),Z4086,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1393,(R u76 Z2259 76),Z3467⟩,⟨Z745,Z1553,Z2590,Z3647⟩,⟨(R Z962 u51 51),Z1774,(R u120 Z2897 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1017 92),Z1847,(R u121 Z2940 121)⟩,⟨⟨Z375,Z4034,Z375,Z375⟩,(R u120 Z1217 120),Z2052,Z3317⟩,⟨⟨Z621,(R Z4117 u51 51),Z621,Z621⟩,Z1470,Z2335,Z3517⟩,⟨(R Z800 u12 12),(R u127 Z1599 127),(R u120 Z2678 120),Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z449 65),Z4053,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R (R Z2142 u41 41) u58 58),Z3352⟩,⟨⟨(R Z670 u69 69),(R Z4141 u51 51),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1513,(R Z2406 u63 63),Z3569⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3763⟩⟩,⟨⟨⟨Z160,Z3973,Z160,Z160⟩,(R u85 Z1109 85),(R u37 Z1913 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u76 Z498 76),(R Z4072 u51 51),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1341,Z2220,Z3427⟩,⟨Z718,Z1538,(R Z2537 u81 81),Z3616⟩,⟨Z908,Z1749,(R (R (R Z2827 u51 51) u56 56) u63 63),Z3830⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u76 Z543 76),(R Z4090 u51 51),(R u76 Z543 76),(R u76 Z543 76)⟩,(R u92 (R u76 Z1426 76) 92),(R u76 Z2264 76),Z3475⟩,⟨Z750,Z1559,Z2630,Z3658⟩,⟨Z980,Z1797,(R (R u120 Z2910 120) u128 128),Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3915,Z35,Z35⟩,(R u92 Z1035 92),Z1866,(R u121 Z2973 121)⟩,⟨⟨Z400,Z4038,Z400,Z400⟩,(R u120 Z1223 120),(R u120 Z2057 120),Z3322⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1487 85),Z2342,Z3524⟩,⟨Z807,(R u64 Z1610 64),(R u120 Z2684 120),Z3724⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u121 Z3039 121)⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,(R Z1282 u81 81),Z2167,Z3376⟩,⟨⟨Z681,Z4146,Z681,Z681⟩,Z1518,(R u64 Z2443 64),Z3577⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2770,Z3773⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3981,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1129,(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),Z2251,Z3445⟩,⟨(R Z722 u110 110),Z1542,Z2560,Z3632⟩,⟨Z927,Z1755,(R u127 (R u120 Z2840 120) 127),Z3858⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4019,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),Z2011,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R u76 Z548 76),Z4098,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 (R u76 Z1434 76) 92),(R u76 Z2269 76),Z3493⟩,⟨(R Z773 u111 111),(R Z1576 u63 63),Z2644,Z3666⟩,⟨(R Z985 u81 81),Z1813,(R u57 Z2927 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3943,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1048 21),Z1870,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1228 120),(R u121 Z2102 121),Z3327⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,Z1500,Z2348,Z3545⟩,⟨Z811,(R u64 Z1626 64),(R u120 Z2690 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,Z1305,Z2188,Z3399⟩,⟨⟨Z689,(R Z4152 u51 51),Z689,Z689⟩,Z1526,(R (R Z2483 u110 110) u111 111),Z3591⟩,⟨Z896,Z1724,(R u120 Z2790 120),Z3782⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3990,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z3168⟩,⟨⟨Z528,Z4082,Z528,Z528⟩,(R u92 Z1372 92),Z2255,Z3456⟩,⟨Z736,Z1546,(R Z2567 u58 58),Z3641⟩,⟨Z941,Z1761,(R u127 Z2850 127),Z3863⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4023,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1188,(R Z2032 u56 56),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4104,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u92 (R u76 Z1440 76) 92),(R u37 Z2284 37),Z3500⟩,⟨Z780,(R u127 Z1583 127),Z2661,Z3689⟩,⟨Z992,Z1818,(R u121 Z2932 121),Z3898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
