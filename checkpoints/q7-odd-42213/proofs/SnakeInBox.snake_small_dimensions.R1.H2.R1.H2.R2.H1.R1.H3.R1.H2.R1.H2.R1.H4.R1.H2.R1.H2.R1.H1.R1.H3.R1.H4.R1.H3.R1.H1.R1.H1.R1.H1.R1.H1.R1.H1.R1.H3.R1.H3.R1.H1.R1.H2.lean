import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (lf 155653) (lf 12685107355) (lf 139654017433774) (lf 155653)) (node (lf 46730922074131) (lf 127008023044231) (lf 141304358887615) (lf 46730922074131)) (node (lf 51129237069845) (lf 1531274456545771588) (lf 3522881) (lf 51129237069845)) (node (lf 12684992677) (lf 69825498701903) (lf 123155503644696) (lf 12684992677))) (node (node (lf 13221568645) (lf 8389107741) (lf 17114800375) (lf 13221568645)) (node (lf 99516339626131) (lf 7315529805) (lf 3162371) (lf 99516339626131)) (node (lf 29139809902597) (lf 1108007568553951382) (lf 3342673) (lf 29139809902597)) (node (lf 3288719377) (lf 1585320401457348688) (lf 1376296) (lf 3288719377))) (node (node (lf 13745036271623) (lf 8523341883) (lf 8389615675) (lf 13745036271623)) (node (lf 1677910035) (lf 7449862223) (lf 3277077) (lf 1677910035)) (node (lf 127005338443943) (lf 68725718605909) (lf 3514795) (lf 127005338443943)) (node (lf 1387141674136125460) (lf 129757741858980) (lf 123159664394326) (lf 1387141674136125460))) (node (node (lf 9887797121270329483268) (lf 15369674949) (lf 141304224653533) (lf 9887797121270329483268)) (node (lf 1261021641035644936) (lf 1008921229322190992) (lf 3244331) (lf 1261021641035644936)) (node (lf 483373) (lf 123709890928845) (lf 3219847) (lf 483373)) (node (lf 12819161239) (lf 68726792429645) (lf 1884262) (lf 12819161239)))) (node (node (node (lf 1204359) (lf 12550824091) (lf 679987) (lf 1204359)) (node (lf 29139004497941) (lf 114362498449544) (lf 9445881521099734106302) (lf 29139004497941)) (node (lf 8117414157133615890572) (lf 120960574963908) (lf 3293509) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 6376054863) (lf 136349643374616) (lf 15906218125))) (node (node (lf 13221798021) (lf 103916399665309) (lf 17114783975) (lf 13221798021)) (node (lf 99516339658901) (lf 14027432133) (lf 3260675) (lf 99516339658901)) (node (lf 95119098552453) (lf 6376104027) (lf 3490133) (lf 95119098552453)) (node (lf 97318524493969) (lf 193520556802128) (lf 123157382692916) (lf 97318524493969))) (node (node (lf 9740061023700435124228) (lf 17114325179) (lf 16980599003) (lf 9740061023700435124228)) (node (lf 47830433718279) (lf 14966972615) (lf 3522841) (lf 47830433718279)) (node (lf 15503581351) (lf 68725987057741) (lf 3342701) (lf 15503581351)) (node (lf 103916265447589) (lf 7449927751) (lf 136353804124246) (lf 103916265447589))) (node (node (lf 1543675923) (lf 1026937276964839556) (lf 1153060609606910140) (lf 1543675923)) (node (lf 153933305774088) (lf 5704933395) (lf 3211569) (lf 153933305774088)) (node (lf 1532079) (lf 139103053717709) (lf 3506557) (lf 1532079)) (node (lf 1107986675349635222) (lf 139104127590573) (lf 2031736) (lf 1107986675349635222)))) (node (node (node (lf 1409359877) (lf 4094124085) (lf 2023603) (lf 1409359877)) (node (lf 46732801155093) (lf 13960249480) (lf 141304359002361) (lf 46732801155093)) (node (lf 1288081174635429902) (lf 120960574849172) (lf 3162443) (lf 1288081174635429902)) (node (lf 7449468943) (lf 140202833862875) (lf 117658213859356) (lf 7449468943))) (node (node (lf 4764917767) (lf 139100905971885) (lf 2023655) (lf 4764917767)) (node (lf 117110136316053) (lf 15906480325) (lf 3416479) (lf 117110136316053)) (node (lf 125905424130181) (lf 16846135515) (lf 3490135) (lf 125905424130181)) (node (lf 3557187603) (lf 1153045214430625952) (lf 117661971955796) (lf 3557187603))) (node (node (lf 11342520455) (lf 21475344444) (lf 1144052860663316666) (lf 11342520455)) (node (lf 10268893319) (lf 1712209) (lf 3359007) (lf 10268893319)) (node (lf 3288670217) (lf 105180088500219139439820828) (lf 3252619) (lf 3288670217)) (node (lf 828761849185206420) (lf 1108016365720846502) (lf 1835104) (lf 828761849185206420))) (node (node (lf 12013707411) (lf 1468229558850871302) (lf 2089087) (lf 12013707411)) (node (lf 828750302635278484) (lf 14698586323) (lf 3506485) (lf 828750302635278484)) (node (lf 3288702989) (lf 9298167940976811344076) (lf 3441023) (lf 3288702989)) (node (lf 12416622745) (lf 69826438291535) (lf 139654620758136) (lf 12416622745)))) (node (node (node (lf 4630683653) (lf 4094074909) (lf 1859795) (lf 4630683653)) (node (lf 83418980840616371454885892) (lf 1794255) (lf 141304291885304) (lf 83418980840616371454885892)) (node (lf 123705863938193) (lf 1540278906820018198) (lf 3293515) (lf 123705863938193)) (node (lf 16040452263) (lf 140202699579599) (lf 138548935098396) (lf 16040452263))) (node (node (lf 11208417415) (lf 1135011022429913260) (lf 17181909238) (lf 11208417415)) (node (lf 117110136283269) (lf 6376005711) (lf 3383707) (lf 117110136283269)) (node (lf 810742502202318980) (lf 9224371956933029675162) (lf 3318163) (lf 810742502202318980)) (node (lf 1532083) (lf 6778560549) (lf 1736788) (lf 1532083))) (node (node (lf 10268778629) (lf 1459212463857246212) (lf 1711436586065690684) (lf 10268778629)) (node (lf 14429642887) (lf 15101206735) (lf 3227941) (lf 14429642887)) (node (lf 792726454291169416) (lf 139103322218715) (lf 3449251) (lf 792726454291169416)) (node (lf 12819308711) (lf 6913040425) (lf 1867876) (lf 12819308711))) (node (node (lf 7748434236364146507923) (lf 15503909063) (lf 1720444884026638398) (lf 7748434236364146507923)) (node (lf 10404369013426366930962) (lf 14698569875) (lf 3375425) (lf 10404369013426366930962)) (node (lf 7315365933) (lf 69825498701915) (lf 138548129792016) (lf 7315365933)) (node (lf 16711622809) (lf 140203773452463) (lf 16711622809) (lf 16711622809))))) (node (node (node (node (lf 141838207991812) (lf 16845873339) (lf 1007699) (lf 141838207991812)) (node (lf 29139004465171) (lf 1035945575865442438) (lf 140204578824383) (lf 29139004465171)) (node (lf 10478164998020038606868) (lf 1531274456545771540) (lf 3547567) (lf 10478164998020038606868)) (node (lf 11611185293) (lf 8523620447) (lf 125354526933016) (lf 11611185293))) (node (node (lf 11074117765) (lf 68723570810925) (lf 16712130791) (lf 11074117765)) (node (lf 117108525670547) (lf 5436448781) (lf 3187075) (lf 117108525670547)) (node (lf 55528894308389) (lf 1108003719927611542) (lf 3375445) (lf 55528894308389)) (node (lf 3288703017) (lf 193520556818524) (lf 139649252048936) (lf 3288703017))) (node (node (lf 22541666164743) (lf 516143) (lf 8523833435) (lf 22541666164743)) (node (lf 47830433718291) (lf 14027448519) (lf 3375385) (lf 47830433718291)) (node (lf 11342766215) (lf 53332555767885) (lf 3539297) (lf 11342766215)) (node (lf 1387137825643986964) (lf 125909249589412) (lf 125358687682646) (lf 1387137825643986964))) (node (node (lf 26939175837705) (lf 14295801989) (lf 141304224653501) (lf 26939175837705)) (node (lf 153933305790484) (lf 1728595) (lf 3260715) (lf 153933305790484)) (node (lf 163831125229612) (lf 139103322218709) (lf 3391869) (lf 163831125229612)) (node (lf 855785096216887446) (lf 68726792429613) (lf 136354877866086) (lf 855785096216887446)))) (node (node (node (lf 9798992004) (lf 16845856923) (lf 2056439) (lf 9798992004)) (node (lf 46731190542357) (lf 114362498449544) (lf 9445881521099733975230) (lf 46731190542357)) (node (lf 4228079639) (lf 120960574963860) (lf 3342661) (lf 4228079639)) (node (lf 4228259887) (lf 8523604055) (lf 139648178307096) (lf 4228259887))) (node (node (lf 1543577607) (lf 139100906021045) (lf 17114783959) (lf 1543577607)) (node (lf 117108525703317) (lf 14832771277) (lf 3293443) (lf 117108525703317)) (node (lf 125905692598437) (lf 6376087635) (lf 3539285) (lf 125905692598437)) (node (lf 97318457409680) (lf 141302345490653) (lf 1474612) (lf 97318457409680))) (node (node (lf 84122371432583) (lf 17114325167) (lf 16980598971) (lf 84122371432583)) (node (lf 5838659591) (lf 16040714439) (lf 3277083) (lf 5838659591)) (node (lf 15503515783) (lf 68725987057693) (lf 3211631) (lf 15503515783)) (node (lf 101716973625493) (lf 127008828350631) (lf 138552827412566) (lf 101716973625493))) (node (node (lf 5570224147) (lf 1630279) (lf 1153060609606779068) (lf 5570224147)) (node (lf 88520954929301) (lf 6107619411) (lf 3375413) (lf 88520954929301)) (node (lf 12483674284) (lf 121510330736797) (lf 3359103) (lf 12483674284)) (node (lf 1107989974287171734) (lf 130307430383788) (lf 2064508) (lf 1107989974287171734)))) (node (node (node (lf 2483101701) (lf 8389107771) (lf 2056419) (lf 2483101701)) (node (lf 29139004465157) (lf 181425459019852) (lf 141304359002337) (lf 29139004465157)) (node (lf 1288081174635397134) (lf 1761367) (lf 3195211) (lf 1288081174635397134)) (node (lf 12819243183) (lf 123710025162959) (lf 123155772080156) (lf 12819243183))) (node (node (lf 10134560903) (lf 139100905971869) (lf 2023639) (lf 10134560903)) (node (lf 99516339626117) (lf 15906611405) (lf 3449251) (lf 99516339626117)) (node (lf 125906229502117) (lf 14967070931) (lf 3539287) (lf 125906229502117)) (node (lf 1482931) (lf 15504023779) (lf 123159530176596) (lf 1482931))) (node (node (lf 84122371432581) (lf 21475344432) (lf 2072701) (lf 84122371432581)) (node (lf 118207768879239) (lf 53331750412305) (lf 3522847) (lf 118207768879239)) (node (lf 101716168335525) (lf 105181121531399715726917660) (lf 3375481) (lf 101716168335525)) (node (lf 846776247694688404) (lf 1108012517094375590) (lf 136354475212896) (lf 846776247694688404))) (node (node (lf 14161191059) (lf 14430101703) (lf 1720444884832075870) (lf 14161191059)) (node (lf 828746454143238280) (lf 14295916691) (lf 3522869) (lf 828746454143238280)) (node (lf 7315267629) (lf 9298167940976811278492) (lf 3506559) (lf 7315267629)) (node (lf 16711622837) (lf 69826438291503) (lf 139654889193596) (lf 16711622837)))) (node (node (node (lf 4630814725) (lf 8389107765) (lf 1859763) (lf 4630814725)) (node (lf 86321931657363) (lf 14631420108) (lf 141304291885280) (lf 86321931657363)) (node (lf 123156108116112) (lf 1540282755446259734) (lf 3342667) (lf 123156108116112)) (node (lf 16040583343) (lf 1008928926708973774) (lf 139648446742556) (lf 16040583343))) (node (node (lf 13355901063) (lf 1135011022429847708) (lf 16712122552) (lf 13355901063)) (node (lf 6641530511650192507012) (lf 7449747535) (lf 3178761) (lf 6641530511650192507012)) (node (lf 1026915284316102788) (lf 1810525) (lf 3375457) (lf 1026915284316102788)) (node (lf 1466515) (lf 13134568224772871192612) (lf 136353669906516) (lf 1466515))) (node (node (lf 11342520453) (lf 1459221259950268420) (lf 1711436586065559612) (lf 11342520453)) (node (lf 963853893275631750) (lf 15101206733) (lf 3309861) (lf 963853893275631750)) (node (lf 828755251310133384) (lf 139103053766869) (lf 3506553) (lf 828755251310133384)) (node (lf 12819308695) (lf 8121016361) (lf 136354743648356) (lf 12819308695))) (node (node (lf 1220629) (lf 14430036103) (lf 141304358985967) (lf 1220629)) (node (lf 102814874558611) (lf 981902380739747986) (lf 3408193) (lf 102814874558611)) (node (lf 11879686309) (lf 53332690001999) (lf 85772107743256) (lf 11879686309)) (node (lf 101716973658265) (lf 131407143362735) (lf 101716973658265) (lf 101716973658265))))) (node (node (node (node (lf 1106053) (lf 12819325083) (lf 1007667) (lf 1106053)) (node (lf 46732801122323) (lf 14027382981) (lf 140203773386943) (lf 46732801122323)) (node (lf 10478164998020038557708) (lf 1531270608053633044) (lf 3178821) (lf 10478164998020038557708)) (node (lf 15906218149) (lf 6376087639) (lf 126454038577176) (lf 15906218149))) (node (node (lf 11074183301) (lf 68723570810909) (lf 16712130775) (lf 11074183301)) (node (lf 117110136283283) (lf 6241755205) (lf 3227907) (lf 117110136283283)) (node (lf 10773348923201055662084) (lf 1108007568553853078) (lf 3391829) (lf 10773348923201055662084)) (node (lf 3288670225) (lf 1585320401457348688) (lf 116560312827956) (lf 3288670225))) (node (node (lf 22541666164741) (lf 8523341871) (lf 8523833403) (lf 22541666164741)) (node (lf 1677910023) (lf 14966989007) (lf 3408153) (lf 1677910023)) (node (lf 15503532199) (lf 68725987057749) (lf 3391845) (lf 15503532199)) (node (lf 1387141674136010772) (lf 129757741613220) (lf 126458199326806) (lf 1387141674136010772))) (node (node (lf 114910844690577) (lf 15369543813) (lf 139104127525053) (lf 114910844690577)) (node (lf 1261021641035644936) (lf 5839167571) (lf 3309867) (lf 1261021641035644936)) (node (lf 1433773) (lf 123709890928797) (lf 3416479) (lf 1433773)) (node (lf 1107989974287270054) (lf 1639370194458083372) (lf 138553901154406) (lf 1107989974287270054)))) (node (node (node (lf 1089541) (lf 9224227824150620029082) (lf 2023651) (lf 1089541)) (node (lf 29138736029701) (lf 13289160840) (lf 9445881518900173848766) (lf 29138736029701)) (node (lf 6375858203) (lf 117112082825364) (lf 3227975) (lf 6375858203)) (node (lf 7449485359) (lf 8523604047) (lf 98966515908636) (lf 7449485359))) (node (node (lf 4764803079) (lf 139100906021021) (lf 2089207) (lf 4764803079)) (node (lf 99516071190661) (lf 15906513101) (lf 3326211) (lf 99516071190661)) (node (lf 99517145063557) (lf 6376087579) (lf 3359063) (lf 99517145063557)) (node (lf 1466419) (lf 1153045214564942032) (lf 136351522422836) (lf 1466419))) (node (node (lf 92919001325703) (lf 139650796044462) (lf 17114816731) (lf 92919001325703)) (node (lf 10268893331) (lf 16040845519) (lf 3326235) (lf 10268893331)) (node (lf 1035923583082487942) (lf 51132995575837) (lf 3285391) (lf 1035923583082487942)) (node (lf 846777897163571364) (lf 131407143297191) (lf 139652339056726) (lf 846777897163571364))) (node (node (lf 10134659219) (lf 56630687948871) (lf 1139548160517701820) (lf 10134659219)) (node (lf 101715631349909) (lf 5839151123) (lf 3391797) (lf 101715631349909)) (node (lf 3288703013) (lf 139103053717661) (lf 3383707) (lf 3288703013)) (node (lf 1107989973884518550) (lf 138554371571884) (lf 2080894) (lf 1107989973884518550)))) (node (node (node (lf 4630585349) (lf 68723570860085) (lf 2056403) (lf 4630585349)) (node (lf 46732801187861) (lf 1695949) (lf 141304358969569) (lf 46732801187861)) (node (lf 88521223381137) (lf 1540282755446358086) (lf 3244363) (lf 88521223381137)) (node (lf 16040468655) (lf 140202833862871) (lf 1277980) (lf 16040468655))) (node (node (lf 11208302727) (lf 139100905906333) (lf 2039929) (lf 11208302727)) (node (lf 117108525670533) (lf 15906480269) (lf 3514795) (lf 117108525670533)) (node (lf 125905692565637) (lf 16846151899) (lf 3178845) (lf 125905692565637)) (node (lf 12550840499) (lf 15436906723) (lf 125358553464916) (lf 12550840499))) (node (node (lf 9731907717) (lf 21475328048) (lf 68726792364093) (lf 9731907717)) (node (lf 14429659287) (lf 53331750395921) (lf 3178789) (lf 14429659287)) (node (lf 6789194545579406164104) (lf 105181121517887267174711324) (lf 3408249) (lf 6789194545579406164104)) (node (lf 846777897163456660) (lf 1108016365720617126) (lf 138553498501216) (lf 846777897163456660))) (node (node (lf 14161207443) (lf 15503843527) (lf 1720444884832075838) (lf 14161207443)) (node (lf 828750302635278472) (lf 14698602707) (lf 3277117) (lf 828750302635278472)) (node (lf 4094009381) (lf 1826911) (lf 3539327) (lf 4094009381)) (node (lf 12416524441) (lf 1648378493358686254) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 10000343173) (lf 4094009373) (lf 1728691) (lf 10000343173)) (node (lf 99516071190675) (lf 5436448837) (lf 141304291852512) (lf 99516071190675)) (node (lf 1351717) (lf 1108007568553951430) (lf 3178833) (lf 1351717)) (node (lf 1450033) (lf 1144037465621479630) (lf 98967321215016) (lf 1450033))) (node (node (lf 13356032135) (lf 1564735) (lf 8523849851) (lf 13356032135)) (node (lf 7822230220957683957892) (lf 5436465167) (lf 3178765) (lf 7822230220957683957892)) (node (lf 1026919682631049348) (lf 53332555817045) (lf 3408225) (lf 1026919682631049348)) (node (lf 1482805) (lf 130307497681061) (lf 138552693194836) (lf 1482805))) (node (node (lf 11342651529) (lf 14295867589) (lf 1711436585126035516) (lf 11342651529)) (node (lf 1253401) (lf 14027432081) (lf 3162411) (lf 1253401)) (node (lf 828759099802173576) (lf 121510733455517) (lf 3539321) (lf 828759099802173576)) (node (lf 12416508055) (lf 8120999977) (lf 138553766936676) (lf 12416508055))) (node (node (lf 15944596496403) (lf 15503777927) (lf 141304358953199) (lf 15944596496403)) (node (lf 120407060603027) (lf 1744981) (lf 3440961) (lf 120407060603027)) (node (lf 12685025453) (lf 69825498701911) (lf 98966247473176) (lf 12685025453)) (node (lf 136901614280857) (lf 139654017630414) (lf 136901614280857) (lf 136901614280857))))) (node (node (node (node (lf 1204357) (lf 16845889723) (lf 811091) (lf 1204357)) (node (lf 15944596496389) (lf 13960265924) (lf 9445881521099734106334) (lf 15944596496389)) (node (lf 8117288054694580748428) (lf 1531274456545656852) (lf 3227973) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 8523604059) (lf 1245208) (lf 15906349229))) (node (node (lf 13221666949) (lf 95509714816837451367415836) (lf 2040055) (lf 13221666949)) (node (lf 86321931657349) (lf 7315628109) (lf 3252619) (lf 86321931657349)) (node (lf 99517413531813) (lf 9076798001593970114710) (lf 3424597) (lf 99517413531813)) (node (lf 11215841098488869093392) (lf 193520556818512) (lf 117659824472116) (lf 11215841098488869093392))) (node (node (lf 22541666230281) (lf 1040447) (lf 17114833147) (lf 22541666230281)) (node (lf 5838675991) (lf 16040730831) (lf 3490073) (lf 5838675991)) (node (lf 127004935774343) (lf 53332555767837) (lf 3178861) (lf 127004935774343)) (node (lf 99517816152213) (lf 1892455) (lf 1753174) (lf 99517816152213))) (node (node (lf 7674638256168252850316) (lf 125908377182341) (lf 1153060609606910172) (lf 7674638256168252850316)) (node (lf 153933305790472) (lf 6107603027) (lf 3326251) (lf 153933305790472)) (node (lf 1532077) (lf 139103322218701) (lf 3441021) (lf 1532077)) (node (lf 1107989974287270038) (lf 139104127590605) (lf 139653412798566) (lf 1107989974287270038)))) (node (node (node (lf 872488965) (lf 1548349) (lf 2023635) (lf 872488965)) (node (lf 46730922074117) (lf 13960265864) (lf 9408965512754617893054) (lf 46730922074117)) (node (lf 1288081174635429910) (lf 990909030104334484) (lf 3342663) (lf 1288081174635429910)) (node (lf 7449600047) (lf 123710025195735) (lf 116558702215196) (lf 7449600047))) (node (node (lf 1543626759) (lf 103915996946589) (lf 16577781975) (lf 1543626759)) (node (lf 117108257235077) (lf 14832738501) (lf 3350935) (lf 117108257235077)) (node (lf 125906229469349) (lf 14967087323) (lf 3424599) (lf 125906229469349)) (node (lf 3959857203) (lf 1013431976714698912) (lf 138550545711156) (lf 3959857203))) (node (node (lf 10268778631) (lf 175926021685296) (lf 17114816699) (lf 10268778631)) (node (lf 118207768879251) (lf 16040714383) (lf 3490077) (lf 118207768879251)) (node (lf 1384489) (lf 68725718556701) (lf 3342703) (lf 1384489)) (node (lf 846777897163571348) (lf 1108016365720846534) (lf 126458870415456) (lf 846777897163571348))) (node (node (lf 10403094675) (lf 56630687883271) (lf 1153060608667254972) (lf 10403094675)) (node (lf 720660063086346376) (lf 14430150867) (lf 3424565) (lf 720660063086346376)) (node (lf 4094042157) (lf 139103053652125) (lf 3408255) (lf 4094042157)) (node (lf 12416622761) (lf 1957999) (lf 138555109113976) (lf 12416622761)))) (node (node (node (lf 2483200005) (lf 4094074925) (lf 2056371) (lf 2483200005)) (node (lf 46732801122309) (lf 1794253) (lf 141304224751841) (lf 46732801122309)) (node (lf 123705863938201) (lf 1540282755446358038) (lf 3260747) (lf 123705863938201)) (node (lf 12819226791) (lf 140202699612375) (lf 136349911810076) (lf 12819226791))) (node (node (lf 13355786375) (lf 851282596235411612) (lf 3080313) (lf 13355786375)) (node (lf 117110136348821) (lf 5436465223) (lf 3547567) (lf 117110136348821)) (node (lf 125906229436549) (lf 14698569883) (lf 3277149) (lf 125906229436549)) (node (lf 12148170899) (lf 1876069) (lf 126458065109076) (lf 12148170899))) (node (node (lf 92919001325701) (lf 1613893) (lf 1711436586065690716) (lf 92919001325701)) (node (lf 14429642899) (lf 1513254010252525584) (lf 3195173) (lf 14429642899)) (node (lf 828759099802173604) (lf 123709890978005) (lf 3424633) (lf 828759099802173604)) (node (lf 12416606375) (lf 8121016421) (lf 139653010145376) (lf 12416606375))) (node (node (lf 14161240211) (lf 13893165191) (lf 1720444884831944766) (lf 14161240211)) (node (lf 828750302635262088) (lf 14430134419) (lf 3350935) (lf 828750302635262088)) (node (lf 7315234853) (lf 53332690034775) (lf 1179664) (lf 7315234853)) (node (lf 16711622825) (lf 140203773452495) (lf 16711622825) (lf 16711622825)))) (node (node (node (lf 11074084997) (lf 8389107757) (lf 1126035161941164210) (lf 11074084997)) (node (lf 117108257235091) (lf 6241787981) (lf 141304157634784) (lf 117108257235091)) (node (lf 29140078370853) (lf 999917328870719638) (lf 3293521) (lf 29140078370853)) (node (lf 3288719401) (lf 1843297) (lf 117659019165736) (lf 3288719401))) (node (node (lf 1122313) (lf 516155) (lf 8389615707) (lf 1122313)) (node (lf 1237015) (lf 6375989319) (lf 3326221) (lf 1237015)) (node (lf 11745435815) (lf 68725987057755) (lf 3490145) (lf 11745435815)) (node (lf 1387141674136125476) (lf 129757741859012) (lf 139652204838996) (lf 1387141674136125476))) (node (node (lf 6198790635083801870468) (lf 15369609413) (lf 141304224768221) (lf 6198790635083801870468)) (node (lf 13745439023113) (lf 15101206673) (lf 3195179) (lf 13745439023113)) (node (lf 828759099802157192) (lf 139103053766813) (lf 3187075) (lf 828759099802157192)) (node (lf 12013854871) (lf 1941613) (lf 139653278580836) (lf 12013854871))) (node (node (lf 29138736029715) (lf 127008023109831) (lf 141304358887647) (lf 29138736029715)) (node (lf 1286173) (lf 51132995510293) (lf 3506497) (lf 1286173)) (node (lf 15906250925) (lf 6510338135) (lf 117657945423896) (lf 15906250925)) (node (lf 12819341499) (lf 131407076245678) (lf 12819341499) (lf 12819341499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17d6136837b0629 0x78e0f1841103d5 0x11da0f5c1b303cd 0xb9418b45f7887a) (w 0x17ee20184768bf3 0xc6a2a2c5650a89 0x2440e045fd86fe 0x10ac1cc831c8bff)) (q (w 0x180e2b6852c8c03 0x14f4302c5650ac5 0xd241d184570c0f 0x11400143e187c2) (w 0x106c1e846098086 0x1054243460b8822 0x180c261460d881e 0x1846051800a8c1f))) (q (q (w 0x184e184830b004e 0x185623384150615 0xc0a30bc44708cd 0x15b42b5461985ca) (w 0xc7c20783248c37 0xc961c98273063f 0x2e430ec2630619 0x188604481c08c3f)) (q (w 0x154a2fec0c70bf9 0x10dc311c56b0ada 0x14b42b685228c4b 0x18a62b284fa8c4f) (w 0x11aa289c5610a25 0x15b429d462b888e 0xe9c317c56b0c5b 0x108c24884388c63)))) (q (q (q (w 0x18d62ac84ee8c67 0x14f431bc5650a49 0x18b6316852c8c73 0x13fc31dc5410a7d) (w 0x18fe31484ec8c7b 0xc8a320c53d0749 0x1564293464384f2 0x191e25a85728c8b)) (q (w 0x11a2324c25d0611 0x15b427c4469888e 0x18ae249862a8c97 0x18d627e86350389) (w 0x19362c680b10b1d 0x10ea327c411039d 0x2c42dd4651884e 0x12d426745ad8b5a))) (q (q (w 0x16ac05885b88ca7 0x10dc25a855a8cab 0x14e428c46578a7e 0x14660b1829309ca) (w 0x139a32cc27b0015 0x10ea273c163095e 0x15942aa465b884a 0x197e21b865d89da)) (q (w 0x79a330c2ef0615 0x2ac2d24663885a 0xc2a2d2c64d0152 0xdac14d464d86da) (w 0x7d42ce466586ba 0xaa4147459d83e2 0x5ec0b54667851a 0x19ae2b284ec8cd3))))) (q (q (q (q (w 0x19b6294854109e1 0x9741b580a30621 0xf5621883d48cdf 0x5aa338c233039d) (w 0x192c2b542498492 0x19ce2a085288ad7 0x13f627e85590aad 0xc1433ac6370aa9)) (q (w 0x19e61728677886e 0x7a2221c44308ed 0xc1233dc40f083a 0x13940b1467d8812) (w 0x19fe0a3815c89cb 0x3f617c80fd0671 0x7a2340c34b0209 0x6cc33846838866))) (q (q (w 0x344066800a8ce3 0x184e33286128d0b 0x116a343c5590acd 0x2d418846898696) (w 0xa6c005836b04ba 0x184e30982f105e6 0x944314c6290ac5 0x1a3605380f68d17)) (q (w 0xa6a347c2610785 0x7cc21d469185e2 0x1a5620481c08d27 0xfd414985130a95) (w 0x152e11082548a27 0x15c4297c5590a5d 0x1a5e12382528ab3 0x129234cc447090d)))) (q (q (q (w 0xc270869b8aa2 0xf0c0c283ec8d3b 0x8c40b5469f877e 0x1a6c28a46a18456) (w 0x1a8e14980030d37 0x1a7a352c60708b5 0x154428a46a784ce 0x1a6e34d82928d53)) (q (w 0xc52355c1b303a1 0xf9c1df46ad86fa 0x8b411a816a8d5f 0x8d63178476845b) (w 0x1ac61238383074e 0x1e2256c4af0959 0x28400544af836e 0x1ad60dc841e8d67))) (q (q (w 0xe8a35bc5410a61 0x1aee1a286b98a76 0x1aec25c852d0629 0x28433846bb85ca) (w 0x1afe0dc816a8d7b 0x1ae2360c0b30ce1 0x115a35cc52d0972 0x112420f46c3887a)) (q (w 0xd1c04a83028d8b 0x1b2621184388d8f 0x18f61d1863d04a1 0x942345c68b08b5) (w 0xe8a31fc1c10c7e 0x1ae42fe46a58d4a 0x1b36227816a8d97 0x1632264c4b70991)))))) (q (q (q (q (q (w 0x19142b3458d8116 0x116c20183028c8b 0x12cc25a85670a52 0xa25ac4ef09e2) (w 0xc0a277c4a7094a 0x159c20484b30a4e 0x12ce25a845b0382 0xb9418186270d59)) (q (w 0x159e10d84b28a4f 0x189e1be86b90d59 0x39a35cc37d0d75 0x2442b346bb808e) (w 0x139e273854e8acf 0x153e0a486bf03cd 0x5aa367c1b30399 0x12dc27946d18282))) (q (q (w 0x13ce34e8162896f 0x101425ac4b50381 0x159c10d80910d3b 0x161a369c3450acf) (w 0x58a36ac3450ace 0x145414944e189c2 0x8bc114816a8daf 0xc04201845a8453)) (q (w 0x8be25885250ac6 0x17b436cc4910bd5 0x13b42b284c48db7 0x1b7604585948acb) (w 0x70a36fc181039d 0x2442c646e18122 0x1b8e0f986ce8b1b 0xf02372c1f303d5)))) (q (q (q (w 0x101423b46e787d2 0x1bae31b84c48dd3 0x1bb625184a10005 0x1bbe25885250605) (w 0x1aca378c4fb04a9 0x8a437181cf004a 0x1a4a359c1b303e6 0x1b6c24646f38846)) (q (w 0xc5435683750be6 0x12361e6842304d6 0x130c37ac0c701c5 0x764246852d0972) (w 0x17f2246c09105ca 0x16ba37bc4b90a5a 0x9e42e586f3091a 0x191c239448d8b0e))) (q (q (w 0x101435682bb0a62 0xdec37086db074e 0x145412d82930246 0x129425184a70a0a) (w 0x11406180030942 0x3a407183050086 0x130c27585230a76 0xcf41a1809105ca)) (q (w 0x108c246843a8a63 0x16be1a383a2891b 0x1b2a18dc0bf0635 0x9ac1a2864786fe) (w 0xc0c37580e28d97 0x8f411082508dd7 0x13ec07180bf0dca 0x88422d46e5898a))))) (q (q (q (q (w 0x14942b183030806 0x1acc2c886e50962 0xd1401e84230292 0x123436586d50b4e) (w 0x1aca292c58704f2 0x149404585910292 0xf436586d50b4e 0x123624682790b0e)) (q (w 0x24413585270b8d 0x149432385cc8a4b 0x14c2292c49104d6 0x114c0a285a30dee) (w 0x149e13585250922 0x14c402482d30525 0x128c25384bb0a2a 0x5400184a1094a))) (q (q (w 0xc141d380c30192 0x148c29d80e301d2 0x1ab429684b90986 0x9ac172852706fa) (w 0xcf41a1809108a6 0x16aa169c5c70a4a 0x161c16984a18d26 0xb4e24682790846)) (q (w 0x10e2246c4470911 0x139a169c42305a6 0x11dc0c783f50482 0x192c296418f88e6) (w 0xb4e16985b88947 0x12961be82790b8d 0x112422f86490535 0xb44148445f883e)))) (q (q (q (w 0xc4429d801d074e 0x14b419d825d0972 0x1ab4313829b0016 0x117c17182f105e6) (w 0x9e413a85c704d6 0xf4211843b03ae 0x1b2416984a50796 0x117e36484530db6)) (q (w 0x1162252c2670785 0x23407444a78436 0x145601e86128973 0x704291c40508b5) (w 0x12c427685630a4b 0x6b411e863e8963 0xbc4226841f091e 0x117e22f85ea89db))) (q (q (w 0x149e2cf837d0b45 0x14b617981bb083d 0x1492298c6f30b55 0x18222b1c56909e2) (w 0xa6c27685270d36 0xdd41bd829104ba 0x30c19682a305a2 0x4141d483a3007e)) (q (w 0x14fc07480e30206 0x158c2a084c7099e 0xf2c044834b0b8e 0x161c0fb8279079a) (w 0x108c21d82750436 0x14542ca853105a6 0x41622f82d304ea 0x10ea07dc0fb0499))))))) (q (q (q (q (q (q (w 0x108c08282d383f2 0xcb610c8594820b 0xf2e11280950969 0xb4a22fc24708ed) (w 0x139c1fa42d38846 0x12d6177832087eb 0x8261058209083d 0x82e29485410ac5)) (q (w 0x3da100c2010471 0x69412a423980ba 0x139e211843a899f 0x952276c1810475) (w 0x12542e845158436 0x149e08286c90bda 0x117a1e5c34f0795 0xd3c30c445f8716))) (q (q (w 0x14c61a783028a53 0x14fe0b281670499 0x108c2cfc3b307a5 0x1c00280da8b47) (w 0x18261fc816a8b4f 0xc72309c3930639 0xc8a30cc2f5071e 0x189e21980d705ee)) (q (w 0x1002323c0d70015 0xfcc28c464b8596 0xecc1e843f187e2 0x1a6e02c868c87e7) (w 0x1ace07a801d01e1 0x7440e781ff09d9 0x1b2e13583d289db 0x116c2abc6870aad)))) (q (q (q (w 0x1b5630185528d0f 0x1b6e00e801f03a9 0xa3a372c3ef079d 0x64c334405f80be) (w 0x1bde01b83d28cd3 0x73237cc0b10619 0x12b400146fb8836 0x1bf61ca831e895b)) (q (w 0x1bfe1d9842f07a5 0x7a2380c3dd0bb1 0x7fc12647038296 0x9261258248849b) (w 0x792382c13703a1 0x92c24487078332 0x7a2384c42d088e 0x65e0d981eb032e))) (q (q (w 0x5aa385c56b08f1 0x1c36205844b032e 0x932387c43103d5 0x742388c1eb032e) (w 0x6942bb46df8dbe 0x140628185008e27 0xe2c22f8559062d 0x1c440e74559887a)) (q (w 0x10f422d47118366 0x1c5e130813a8e2b 0x1b9238cc3630615 0x25429846e584d6) (w 0x1c761d983ce8e37 0x133a269c50309a5 0x10f422f45038442 0x10dc27e825288bf))))) (q (q (q (q (w 0x141a390c2470e3f 0x141e12d82930d52 0x1aa62ca85310bd5 0x19fa391c4250871) (w 0x7dc328467f80a2 0x153e218854e8e4b 0xa255c4ab0005 0x13740b140038952)) (q (w 0x137626f81628953 0xa4a0b1c4e302c5 0x145c14944df8a22 0xa4e28d829289c7) (w 0x131a268c56d09a1 0x157c25444c78a82 0x137e2af84de8953 0x137226bc56109ad))) (q (q (w 0x154426c44dd8ac2 0x14362a8850c89b3 0x58a001c54d0005 0x153427141638a9a) (w 0x142629c850889c7 0x12aa288c5390a3d 0x13dc26644ab8a72 0x12fe27b84be899b)) (q (w 0x2a27bc54f03c5 0xc4428bc2f304c6 0x1c6a28dc3630616 0x82e04a834f0416) (w 0x147e10c821b0b31 0x13ce0d881af09e5 0x4860e281c10242 0xf4a29cc2610521)))) (q (q (q (w 0x15360a285418862 0xfac2a7c18708d5 0x1546158841507d7 0xd8c30a830b0622) (w 0x6ae0c981aa8abf 0x19fc0ad817b0279 0x8ec0e74561828e 0x8ee20b844f0dbe)) (q (w 0x942227c2490cc5 0x91c2b6c43709fa 0x6cc09681d08e4f 0x1cae1eb85e08e53) (w 0x2a1f5c3eb08cd 0xac41f5472d85e6 0x13f421b472f8612 0x1cc60a283d089fb))) (q (q (w 0x1a8a399c0250399 0x702173c2e905ce 0x19f633586370cfa 0x122a259c69d0965) (w 0xde4221469d888e 0x1cd620a83228887 0xe8a043c08701d1 0xde4221862f8c5e)) (q (w 0x3040714737867a 0x17ec18147398102 0x14f429d86370c36 0x112c235473b8746) (w 0x89c0b184f48e7b 0x89e00184c082c7 0x180213bc2770511 0xda432444c184e6)))))) (q (q (q (q (q (w 0x10c06280e689eb 0x1d06220845a8e7f 0x11d2323c0d90c8d 0x11e23a1c18b031a) (w 0x14723a2c18b031a 0xc7228ec2d709be 0x142a3a3c42f04f2 0x6600c8259095a)) (q (w 0x1d0212cc16f08b9 0x89c04c450b8426 0x11404780e88133 0x1d06264855c844f) (w 0x11da3a4c2a300c1 0xf3a3a5c241088a 0x83c128474d84f2 0x11ca3a7c46b047a))) (q (q (w 0xe061c083a70576 0x2a3a8c24104a1 0x8fc12847538052 0x5cc12c47558426) (w 0x1d5e177864284b3 0x94a3acc4c701c5 0x12fc290475b8486 0x186151806105ae)) (q (w 0xa8e24781e1064d 0x139225fc2130ea1 0x11da290c19f0346 0x123a3a8c4f90c36) (w 0x364191448f8826 0x9423aec43304f6 0x1d44128475f8a02 0x1d863a585188ea3)))) (q (q (q (w 0x17a2385c70b04a5 0xbbc3a347638e02 0x18be31785f68e8f 0x1cfc39c822709dd) (w 0x1cfe21e86a4844f 0x1a2e1a582210d15 0x1d961a3808b0e75 0x1a2a3b3c6370609)) (q (w 0xd141d14769887a 0xb5616a83a88ed7 0xf4a3b6c34b0745 0xa6a3b7c3270832) (w 0x7cc3b1477184e6 0x1dd6052800a8ee7 0x9523bbc2ef0c3d 0x9e418f46298c52))) (q (q (w 0xa3c33382e08ef3 0xa3c010828685c3 0x9a613482868ef7 0xc0a3bec0a50619) (w 0x1dfe1d186398c72 0x10ea399c733039d 0x1d8e3b184250ee6 0xa223b9c19b07fd)) (q (w 0xcc422847818066 0x9ec06c831e8f07 0x1e1e21e84728f0b 0x1e2605b8229039d) (w 0x1c2e1c182470e15 0x10023b1c7630b8d 0x6843ad478b858e 0x1d6e32b83a28343))))) (q (q (q (q (w 0xc723c6c3df08b9 0x155421b478f872e 0xf423c9c6370f23 0x11c41e785278a4e) (w 0x2b407b47958842 0x10b4246479780b2 0x1e6e1ba83148f33 0x1c0a3cec3630621)) (q (w 0xd437b47038862 0x181e30383a48def 0x1e7e0f4803501e5 0x18b61d1862d062d) (w 0xf40cc83cd0299 0x35433d8322807b 0xf36027800a829b 0x18b23d0c37f0c59))) (q (q (w 0xcc07b47a38676 0x100c31647a581e2 0x98c38b47a78d4a 0x1bb4282825a8e2f) (w 0xf3c08283d08a0b 0x1ea61bf83a6820b 0xefa3d5c603062d 0x66c38347ad8766)) (q (w 0x1ebe17783228e0f 0x168a38bc7170621 0x100c3d547b18296 0x1ac61d386b10a76) (w 0xc2211ac2350745 0x98418447ab85de 0xddc175862c8f67 0x96412a4377867e)))) (q (q (q (w 0x189423a4259843e 0xcac181462d887a 0x1b5421b432b8652 0x1ed61d9841e8dab) (w 0xc2a3acc75909e1 0x1a323dbc309004e 0xdf42d7468d80ae 0x2d413183108f73)) (q (w 0x1ef636a83188f77 0x10a41fb8275079d 0x9423e0c3b30f7f 0x10bc3a647c38436) (w 0x984186474d8766 0x1f1e21783228f8b 0x3ca3e4c1850271 0x10bc32147cb80ba))) (q (q (w 0x1f3613c828c8c87 0x1a3a134c77b04d1 0x108421c47cf8766 0xc8a3e9c4910fa3) (w 0xc82164c3210592 0x125c21c47d5884a 0xc2c157830c8faf 0x108424a8438855f)) (q (w 0xc7401d83208fb3 0x1f7621282ef0fb7 0x121e24387730915 0x199a3b9c2ef09e9) (w 0x9f414647df84f6 0x1f8e2ad84368fc3 0x2c43f2c2610621 0x6dc17b80788fcf)))))))) (q (q (q (q (q (q (q (w 0xc2a3f4c0cf013a 0x13f412a47eb85e6 0x1fb60c483ec89fb 0xf0a3f7c2f30f89) (w 0x86c22e47f18766 0x190a3fac5690fe7 0x18c423c47f785ee 0x1fe608e83c48c63)) (q (w 0xc7c02782c50511 0x51c0ad47fb81a6 0x1ffe13087aa8ffb 0xefa400c2f50641) (w 0x1f2620c83c30f92 0x1fba401c14502b5 0x13c07a47ef813e 0x1e7a403c0d1100b))) (q (q (w 0x7e4328479f81a2 0x202602e82908ca3 0x742405c14503d1 0xdc0a6480d8162) (w 0x12d2407c433006a 0x67438f44b58866 0x60c09c4811847a 0x7bc09786aa9027)) (q (w 0x15602a8288902b 0x205e04e80ad0015 0x7920cac1950801 0xb943de48198862) (w 0x206e21483ce8f7b 0x1ad23abc42f0ead 0xa409c46b58862 0x207e1d9854c903b)))) (q (q (q (w 0x208604280970959 0xa6a411c345045d 0x1e62412c2d905b6 0x7fc0b547998492) (w 0x209e2358467030e 0x1e3a279c4f30381 0x1a223c7c42b05ea 0x167a344c43d044a)) (q (w 0x1c041ed85e104f2 0x20a615b82708b3f 0x1b5418b86250bf5 0x1a92312c38b048e) (w 0x1ca2352c34b0442 0x3a236ac1ef015a 0x1f8a394c4370e82 0x1f8e0718741898e))) (q (q (w 0x64c0ab482b817e 0x18960638624905b 0x1bfa1f9c14907e5 0xe0c39d46ff84f2) (w 0x20be02380e88e77 0x1f12418c1330dcd 0x1044406483385de 0xdf423948358876)) (q (w 0x9841874837887a 0x20ee15682909073 0x10ea41ec2ad077d 0x7d411c483f83ee) (w 0x210e21384389083 0x197c0df4845892e 0x21261238250908f 0x1ab21aac29f06a9))))) (q (q (q (q (w 0x212e1c082b70806 0xa321f9c43107e5 0x33c3fb484d84d6 0x213e17787188fef) (w 0x1f5215ac2b50fd9 0x108c08247d585de 0x1ed621187b4820b 0x8ea0fec1fd1069)) (q (w 0x10cc0a6423b888e 0x15860028560829b 0xa8a105c2250415 0xdf435842a38856) (w 0x158602885608d63 0x71234cc4930d31 0xed420f466d8cda 0x38c30785f88fdb))) (q (q (w 0x116c32285308c1f 0x62298c4050812 0x6607480e700d2 0x56a034c0c3062d) (w 0x2f2322c04d0286 0x1dd2002c009000a 0x1dd618580bd8172 0x20d6067809d01e1)) (q (w 0x21461c1837f0b99 0x11f623e847b083d 0xc7a343c687086d 0x1862429c033006e) (w 0x15230cc42f04f2 0xe1418b405584c6 0x143c1384855818e 0x17fe0d785fe90af)))) (q (q (q (w 0x39a187c419061d 0xa7c1d14859818e 0x50c0ae485b874e 0x29c005485d809a) (w 0x1ba431f485f8136 0x12b2430c2470706 0x20c0878111005e 0x442041c0930202)) (q (w 0x208407c810f005e 0x14d40418355010a 0xaec14984df099a 0x13441d183a710b6) (w 0xbe27f863b09f2 0x942041c33b0cc1 0x11dc2228861005e 0x91c23c85f70886))) (q (q (w 0xecc398402f8706 0x9e40ee83d48127 0x15d2080c4e70eae 0xbe123802f0ebe) (w 0x12602486ed0975 0x43e21084230bcd 0xbdc21980d70641 0x7415582888527)) (q (w 0xd5612e82af0f6e 0x163a222c41708cd 0x61c08444bb8112 0x7c40cb41898312) (w 0x12d606a84b4832f 0xd4626f853506a1 0x1b3a266c0c70c1d 0x4fc35f44df83de)))))) (q (q (q (q (q (w 0x149227fc1e3089e 0x1814335834f012a 0x2b40f887048a4b 0x163e218880a8a6b) (w 0x183e13180af0621 0x9c235fc4310125 0x215a138c6d70a1a 0x9ac18d450d895a)) (q (w 0x20741df431b83da 0x27c07946d78782 0x1bc005409f819e 0x83c27e4027804e) (w 0x1c1617787b680df 0x6fa398c1b303c9 0x6bc0df475f8246 0x207625485469017))) (q (q (w 0x13f242bc2df075d 0x3242564861843e 0x85422c48638186 0x95c33c44418882) (w 0x91412084e490cb 0xaee15d851890cf 0x3ca16ac34905a9 0x3240724869815e)) (q (w 0x14dc1a9486b8086 0x20a418a435389c6 0x32402180e689c7 0xd0421f86868a6f) (w 0xf8e1f184588683 0x141a436c0150a09 0xc6407282bf002a 0x21c600a80e890df)))) (q (q (q (w 0xa942fc832b10dd 0x21be1728303060a 0x179a439c02d01cd 0x21d60f48431085a) (w 0xf8a43bc2b7074d 0x52c1e943e3843e 0x47c10b81c490f3 0x21f621681ec90f7)) (q (w 0x1382405c2151015 0x141243fc23f0486 0x22061818305054a 0xfa421682490d39) (w 0x1742441c44708ce 0x3ec03c48858926 0x8e011881280f3 0x3ee21483f90d31))) (q (q (w 0x6fa409c3e90271 0x45c11c4887880a 0x160404885a89113 0x222e443845a8b53) (w 0xfdc41383670535 0x10a434c869d07f2 0x16aa1b3c493088e 0x15f234cc5870122)) (q (w 0x15ee2c6857b012a 0x8e2446c8410b41 0x2fc3de488f83f6 0x10602080e69123) (w 0x111c245824b104d 0x224e09784de8917 0x17444ac68501e9 0xb341cd468d8d1a))))) (q (q (q (q (w 0x13fa1cdc69d091a 0x19d4363448d8492 0x15f6063857c89ff 0x163a33ac01b1101) (w 0x5b412a46c78376 0x22660d9858e912f 0x226e2c7841b0a99 0x10c440f864b0125)) (q (w 0x1d0e3a1824e8127 0x5d60e081750249 0xf42444c0a91111 0x66c325489d8c96) (w 0x226c2c7860b03c6 0x31c2ac489b828a 0xd4e15283528ab3 0xb943dc83470c71))) (q (q (w 0x1b9e09586e68c73 0xfb23dcc3e902d5 0x227e1e183c10562 0x17da3fec0510ff9) (w 0x49c0b548a1848a 0x6d60e781d5036a 0x1fd23a1c2450e85 0x1c6e38d834f0ce6)) (q (w 0xa0a346c1170d19 0x1fd614682910586 0x2234451c1170b29 0x19f2446c07b0d32) (w 0x10341e1401b8036 0x18e604a8638914b 0xf92453c37f0999 0x13bc43f481d903a)))) (q (q (q (w 0x138e27183a09153 0x1a8a3cdc26b0f35 0x1d82136c26f04da 0x44c23c82bd0322) (w 0x14cc35b84d30ae6 0x1ac43d085f9053e 0x91c39b837d05ca 0x6e4304860a8227)) (q (w 0x85c089426f9032 0x13440884113805e 0x133207cc0f909f2 0xe241a941118716) (w 0x19d40e2429f870a 0xaf633586370cfa 0x1d9a268c0130389 0x38c37584c506a6))) (q (q (w 0x134e116846a86a7 0xd9c07d8359104d 0x1a7207dc4470d3a 0xd9e2238489059a) (w 0x712244c20f0389 0x204c1e14533896e 0x4dc1e14609877e 0x2084287467584ca)) (q (w 0x138e172830309c6 0xf4233ec7010b41 0xf742c1469d87f2 0x1a8e44e83d28b07) (w 0x2202358c27507a9 0x132443846b78362 0x10dc33c855d0a0a 0x15541a686ee8a0b))))))) (q (q (q (q (q (q (w 0x30c17284370a0a 0x157426480e30192 0x15940e2434d886e 0x1bae1dc81c48acb) (w 0x10a40b586d10d39 0x1abe12f86ae8d3b 0x1c2c34b819101f1 0xc29084e50996)) (q (w 0x84439b80cb0956 0x91c0178113042e 0x21404b863906fa 0x21602c83cc8007) (w 0x1ba2065c6e90385 0x5ec1e040f98ad6 0xd7c23641138dae 0xf642f041918892))) (q (q (w 0xf361fc879886bf 0x1332265c35f0bb1 0x17b231cc31310a2 0x112c3dc46d18fa2) (w 0x124431c85d68dd3 0x19442c54639892e 0x1b4424886390ddf 0xf9c1b784668c73)) (q (w 0x210c24886ee86df 0x161a31cc6390122 0x1682088c6510222 0x16a2001c1110006) (w 0x125c08880030ca2 0xe2d586391086 0x11ba088c2ad07d5 0x11be116846b0dd2)))) (q (q (q (w 0x119a11bc1ff046d 0xfe41f941118222 0x47e08f81be87f3 0xbea07cc0f90c7d) (w 0x1ad41068077066e 0x6cc29a40778372 0x8360f78898837f 0x217219bc1f50c89)) (q (w 0x7ec444446783ea 0xbae17588548a6b 0x14c22d4c42f0edd 0x10a407d4531869e) (w 0x73c20e830a81f7 0x8ce11980b706da 0x149231cc02d10d9 0x124c07d4525844a))) (q (q (w 0x191624b86c881f7 0xe21386930005 0xa349c2df051d 0x32a001c5e90e4a) (w 0x13e427d861b0cd6 0x3e607c82508197 0x1b7227cc6e508f1 0xfc14546718ce2)) (q (w 0x1b4617287a08517 0xecc03b83f902d5 0x14c07746dd8492 0xecc1fb879480a7) (w 0x1ec33885868dcb 0x1ba605f820c8ce3 0x16820dac6a10369 0x1a8436e46ef87b6))))) (q (q (q (q (w 0x20c42f6844707f2 0x19f437785e10766 0x141606185048e6f 0x1ab42ad863b10ed) (w 0x10dc2a9860306fa 0xcf4138476785ca 0xc5c01884e30686 0xdf4356876705ca)) (q (w 0x180c2aa863705ca 0x10dc2ad863b0aa6 0x9c612384788063 0xb941be86ad0792) (w 0x10dc2a9861b0c06 0xfa40c8829a8793 0xfe4223822d0dba 0xb9427f84368323))) (q (q (w 0xe441ac8882845b 0x8b42e884930536 0xc4c3df81910b2a 0x19f41d986af05fa) (w 0xc2d586ef0bc2 0x103420d81e68323 0x9ac44884f683cf 0x5241f983d30336)) (q (w 0xc52116c3b30862 0xd66123838b09f2 0x180c1c5c2e50862 0x17b421b85530c36) (w 0x1bbc2f083b30322 0x2a0c8c0030cfa 0x1cdc0c8439184fa 0x646001831305fa)))) (q (q (q (w 0x1bbc2f083b30715 0x154c30d86030cfa 0x6460018191086e 0x1ef21c5c09101c5) (w 0xc12271c0bf04d6 0x19ac31b82190dd6 0x31c37a84c506a6 0xf5c2f3435385ca)) (q (w 0x8f423c44f78bbe 0xf5420d83ef03da 0xc5c13580bf07a6 0x10c4301861b0d5a) (w 0x1cf40b5447986fa 0x7bc33844f98d42 0x229c27fc0910b56 0x1762338c5870322))) (q (q (w 0xe141a946dd8e56 0xa7a1a9c4cd0712 0x114c1a984cd069a 0x1e4c18283030ce2) (w 0xa7e00182e50b0e 0x111c2498709104d 0x66c3c5828a869b 0x9ac26483d501ca)) (q (w 0xd3421b87bd0aba 0x6cc1068819017e 0xcec14f85ab03de 0x1e4c182830304ae) (w 0x161c0c882e5028a 0xc36e86710ba2 0xa2c27f85868517 0x138c146428b8322)))))) (q (q (q (q (q (w 0x4f401280290f96 0x174401815d02f6 0xa2c0fa86dd028a 0x1a1209ec1910006) (w 0x64409e820d0daa 0x4f614580030dba 0x19e43de82571099 0x106c0dc869c841b)) (q (w 0xa2e0a282491032 0xc5214fc19b0125 0x10dc2a9860306fe 0x207c135800305ca) (w 0x179a1a6c13d0322 0xf242f640318062 0x32428240318062 0x1574264858510de))) (q (q (w 0xc0c15285530c06 0xb9421b85550c6e 0x21c428343538cf2 0xcf41a985f50b0e) (w 0x132409e83b7069a 0xa942a986030aba 0x10dc2aa86370606 0xd36001867905ca)) (q (w 0xd342c080c710dd 0x1574264813d076e 0x154c30185550c6e 0xd3634c8003086e) (w 0xd4e05f837f0bf1 0x1b9c116828b0125 0x7d409e80030766 0x20440af40938322)))) (q (q (q (w 0x1234373812b03ce 0x4f402e835303ea 0x180c01881910006 0x24c2d584370aa6) (w 0xc62e88003069a 0x6b4315829f03d9 0x4740e281c3041e 0xc0c12b833b0fe2)) (q (w 0x10c435f82e50cf2 0x9ac3de80bf028a 0x12dc09e8191103e 0x10dc2aa86370aba) (w 0xd642c541e78006 0xc40f3809101f6 0xdd430d84310766 0x10dc2a98603062a))) (q (q (w 0x64440f826b0126 0x15f400182e5027a 0x207c049826b0f7a 0x24e09e81910006) (w 0x10dc2ae84c90de9 0x120f3c00301f7 0x2fc14187cb0d1a 0xa44146820d05b2)) (q (w 0x79c2c381f500ba 0xc40c882fd0626 0xc049867904ae 0x1404a888c800b) (w 0xc40c8814f0b56 0x4fc41681e4800b 0x2294231846509f2 0x7bc0d9812f078a))))) (q (q (q (q (w 0x19da018c8930462 0x644172803104ae 0xe0018005027a 0xc049c07b1029) (w 0xe0c8813d000a 0x3e2002c829074d 0x10e42f4413d848e 0x32c12941918862)) (q (w 0x30c3ac81c28197 0xe040c740c38362 0x150c43d81c3080a 0x130c264866b0c36) (w 0x32a0c7c123098a 0x84410b852110ce 0x148437840cb8246 0x3e40e282410cd6))) (q (q (w 0x21ac02284ab0196 0x30c1be818f01d2 0xf1c2f685d90246 0x16ac2f484910b42) (w 0x1f5c2e840cb8322 0x161c06584310bd2 0x118401287168197 0x10e41df8609030a)) (q (w 0xc2dc82610d1e 0x32e06584230766 0x1a3c30480250f39 0x17a207cc3b304c2) (w 0x9418840cb8196 0x63e13384a5004b 0x646223854f0c2d 0x32e2c380fb0195)))) (q (q (q (w 0x20fa0f3c0030b71 0x32e06585e90862 0x1d6a106c19302d5 0x1292116c37d0676) (w 0x32a120c3b30262 0x182c18d40cb81f6 0x11cc11e83ef07aa 0xdf423c84030bf6)) (q (w 0x3ee30d86030862 0x105c20e872f0889 0x32e06585868507 0x70214fc14501f5) (w 0x225c0e2431b835e 0xdb4269434d842e 0xd8c3f2855e86a7 0xc442a8861486b3))) (q (q (w 0x17a21c2c36d0c9a 0x10642a643898c4a 0xb428643c984fa 0x106436583188807) (w 0x19142e8441785c6 0x19342ca44458712 0x22403d831705c6 0x118e063860306fa)) (q (w 0xa44185827d0a2d 0x1bdc0054465851e 0xc44010841905e6 0x119621184650616) (w 0xe8c1d3833b05a2 0xdf403d84630a76 0x79c22283890196 0xa1443c800a888b))))))))) (q (q (q (q (q (q (q (q (w 0x1194131841905e6 0x118e21183110616 0xd62222c4450b55 0xd662cd85930926) (w 0xe161b687e50709 0xdb40c883cd06a5 0x22141c24353888e 0x111403d83590bda)) (q (w 0xc2dc80cb0112 0xe1622285ec86b3 0x100a1e6c0890b29 0x100e18b831906f6) (w 0x180c21484170c99 0xf4220bc4370aa6 0x107420c887d0902 0x51421480bf0c9a))) (q (q (w 0xd4e0a2841706a6 0x1aec42d82b70a39 0xdfc3d482eb0bfa 0x1ec1a985a1018e) (w 0x154c301855d0992 0xf3421b855b0c76 0x17a41c280cb06b2 0x118c1a9c0030b72)) (q (w 0x11142cd836d00f6 0xd4c31980cb0112 0x161c2d580cb83ce 0xd660fa889a86a7) (w 0xe160fa80cd0d8d 0xaa615482c70535 0xd6c1e6c2f10611 0x11162b280e8882f)))) (q (q (q (w 0xc42231c2190112 0x111c30b83eb0562 0x119620a830887d7 0x11ce1ad83690535) (w 0x11e61b180b107d5 0x3ac07682370cc5 0xa0c1f583b10156 0x4440c8862b08f2)) (q (w 0x2ea076c363088e 0x48c231411180da 0x8de1b685928323 0x916122819f04a5) (w 0x11aa129c07b1071 0xbc43d9428388ca 0x94411e842d0736 0xc4c21b855d0a02))) (q (q (w 0x17821cdc20f0cfa 0xd9c21483b18dde 0xda431e829b047a 0x83c1cd833b06b6) (w 0xb5a1b3c5ed06fe 0x216c433884b0a22 0x186c31d8251074e 0x68c0d285010c06)) (q (w 0x13f42ae85530ab6 0x2a0d2c37d086e 0x6fc0f887ef0f3e 0xb5e2d581b30caa) (w 0xd9c2d0820f0349 0x1bbc3e085e086cf 0x11ac1f3835b0536 0xda62f6844708d2))))) (q (q (q (q (w 0xa0c0d2836d0659 0x696130800305ae 0x11241f983fb0535 0xd4c116846b09f2) (w 0x6143578431034a 0x9841d983bf0f9e 0x16841b486ef0bc2 0x6962e883670cfa)) (q (w 0x21a116c04510c5 0x11425c4087808a 0x8740d182548507 0x1f9c3078608843b) (w 0x1f9c3e442d784c2 0xe8c19d860f0f66 0x10dc130855b0c76 0x71c41c432d8cfa))) (q (q (w 0x1efc2308691083e 0x1f3c1a986af077e 0x98422383b30852 0xcb4377849d0bc2) (w 0x19f41cf81a5086a 0x98440441c786fe 0xd9e20c86ae865b 0xda6046807f0959)) (q (w 0xe6e028805b0015 0x1fbc13083910519 0x46a120c24100ba 0x6d40a0815d0352) (w 0x7ec02e82390466 0xd9c27a41418162 0x105c14682c30536 0x161c130805d065a)))) (q (q (q (w 0x1ec24441a98dba 0x6d6209830f08da 0x13520fdc851062d 0x6c406481250dda) (w 0x704071834d038a 0x132428082190112 0x8ce21b855d096e 0x16541b680b5061d)) (q (w 0x34098868f0466 0xc42d5872b029e 0x71c0d486dd04c2 0x8cc26880e8801b) (w 0x12dc26482190112 0x70a098c4370aba 0x6b60d6841d04a6 0xb8c05f837f062d))) (q (q (w 0x10b4124841f10fa 0x1d3c0f641c3888e 0x1bd2119c40f082a 0x6b4119883900f6) (w 0x20e417181fa8467 0x8cc05f80e300f6 0x54c0d681c3093a 0xe7c21a868f023a)) (q (w 0x157425b84c90a02 0xdb421b85530c06 0xc42d581310b2a 0x1cac18981a904c2) (w 0x1b741f481c7029e 0x7b4408815882a7 0x2c05f803f0286 0x1ec05180e301d2)))))) (q (q (q (q (q (w 0x103420d83bd061e 0x56621b855d0992 0x1274237813f0465 0x14041cf8435091a) (w 0x10dc2ae84b70992 0x1a3c08e815307d2 0x4c42ca836d02b2 0x16ac006814f0e56)) (q (w 0x1b740d482610062 0x70c4284153838e 0xbcc00583170286 0x38c03d883905c6) (w 0x4740d68153017e 0x13241f481590d1e 0x154c301855d096e 0x16541b6800d086e))) (q (q (w 0x98401885ab0262 0x1cac18981a90dba 0x6d2006c1c7029e 0x341df83c5023a) (w 0x12dc098859506da 0xc42d584370aba 0x1b7439581a904c2 0x17b2006c1c7029e)) (q (w 0x4a42a9828b053e 0x1584401800b086e 0x7d41c2814100ba 0xc600681c7073e) (w 0x137c0ab81930d41 0x18942f6413183de 0x206409881270516 0xd4c2c381ef0366)))) (q (q (q (w 0x71c00681450062 0x90409783528063 0x3401881318f9e 0xdc143400d838e) (w 0xbb403440318522 0x1a608c8856806f 0xa42006c00d0ba1 0x105c179839b104a)) (q (w 0x341b182610f66 0x3b20a0c3b10dba 0x1a141ac40ed8926 0x7bc218873082a7) (w 0xf2428d4159828a 0x3b40a941938e32 0x5041a9860f0cfa 0x6aa076c00d06c6))) (q (q (w 0x9f402881270d26 0x56400587fd0cfe 0x64c05280b903de 0x50400680ed0cfa) (w 0xb5c23081a481db 0x9841df835301f2 0x3b40a081310766 0x209413e828681f3)) (q (w 0x1c5c20b80a50016 0x3e409b800d06c6 0x9841df813107d2 0x50407683b30f9e) (w 0x3b610c802e801b 0xc7207cc0d50c85 0x12141ea4131872a 0x16443441378b52))))) (q (q (q (q (w 0x155430284a68283 0x5661a2868682a7 0xc0a0c9c4970e45 0xf7c25341a58d2a) (w 0x6ae206869e8353 0x6b620481b10579 0x1b5a0d8c2730639 0x6c20c1c3c10306)) (q (w 0x1dec00541b18726 0xb6413987850526 0x10ac09841b58726 0x70e20587348263) (w 0xc7c19183330739 0xfdc13f881a838f 0x39c00880e283f7 0x96428584e08023))) (q (q (w 0x8e6211871c8467 0xb9a08fc223023d 0xc1c181802b002a 0x73a129c0e301d2) (w 0x6f410782210b4a 0xa7e10d802e8517 0xf1206dc06d01b5 0x70408e84050352)) (q (w 0x2a0d4c21b038a 0x5140ad833700ae 0x211a15ec38503ea 0x2ac08d42d78436) (w 0x119c40380f300ca 0xcb414687f50076 0x1740fa82610482 0x46e153835080cb)))) (q (q (q (w 0x1e1a120c2e90605 0xd9418842d98c46 0xf443ec864a85cf 0x12aa174c4230b46) (w 0x1002176c081011e 0xc3e1e983cf0332 0x1a7a18bc4050d0d 0xc32196c287107a)) (q (w 0x9d413440af815e 0xc36302888a84d3 0x19ac30285230ebd 0xc36335830c8667) (w 0xcde00183450be5 0x1112012c0290049 0x1d7400543518436 0xb2c166831e86b3))) (q (q (w 0x10bc13f861286c7 0xd841ab829a86cf 0x5cc27e4025804a 0xecc2a0417982f2) (w 0xe46179877c870b 0x13a40648041034d 0x62c27284dd0956 0x422020c25504a2)) (q (w 0x2002083c1070402 0x18140d44201871e 0xe3e2ae8555096e 0xb9a057c263015d) (w 0x149c11c42e78156 0x1cb2087c3b3021e 0x1e9407b830b0042 0x8608b836505ce))))))) (q (q (q (q (q (q (w 0x1b4207bc3dd0bb9 0x33c1914239818e 0xb9e1be873e819f 0xc3c14a82c704d1) (w 0xcd420f4269879e 0x1b40388321052b 0xb1e3a080e680e3 0x18021cdc2ef0639)) (q (w 0x10941cd439d8c1a 0x98420c869e8737 0xe6c1b843bd8f8a 0xdc615582990586) (w 0xa1a138c38304e1 0xf263b982610ee2 0xc9a1f3c383074d 0xf4a0efc41d03be))) (q (q (w 0x10bc13c83b30332 0x1f1a0ccc3fd0802 0x35c0f443278502 0x8e21f4c4330376) (w 0x1b40054239868a 0xce21f5c7dd0faa 0x121a013c309004e 0xfac3304339889a)) (q (w 0x10021f5c2ef0f6e 0x191c3ab43fb8336 0x5f410643fd84c6 0x314454417d83fe) (w 0x314277420d8182 0x8fc25440c18182 0x9f443c423f8486 0xfec1e842438862)))) (q (q (q (w 0x1dc0e781d90492 0x12ba205c1b30862 0x11160d981cf03ba 0x5241f9819b03d9) (w 0x7fc205419b8862 0x10c42a081ed0596 0x10540b381b30766 0x1d403982f705e6)) (q (w 0x7fc0ec81ce87e7 0x72444f41d98366 0xecc03b870f0456 0xbdc179841502ce) (w 0xfcc1e8407780ea 0x10c4039807703b2 0x1b3435140778766 0xecc0d98077083e))) (q (q (w 0x5a60b381690862 0x1b438781cb113d 0x80c1038169088a 0x1dc20f82090896) (w 0x6cc1d9843102ce 0xa643df845080ef 0xd2c30286c282d3 0x17b42ca85d10aaa)) (q (w 0xa141d685e9086e 0xcd42268499061e 0x107c0b4829b0662 0x1b8c05080730bd6) (w 0xac41ef818703a6 0x4cc41883c30782 0xecc218814902d6 0xfea0a4c0770366))))) (q (q (q (q (w 0x1cc0f6841f0906 0x150416581b300da 0x10c41d9814907a2 0xf040c381d282d3) (w 0x112414d41338266 0x214416c41878d5e 0x7262f685d1086e 0x174c2f886b90b91)) (q (w 0x172a0e4c1c90b76 0x7242f785bd0f7a 0x1dd434f8285075a 0x11443c18297066a) (w 0x1d420f81870932 0x66c0f980bf01ae 0x4cc0b583f90e0e 0x9ac16583ef02d2))) (q (q (w 0x1dc0a4854107a2 0x6cc1d984310012 0x2c1d982428013 0x261d986750012) (w 0x1d6218828110f1 0x100203bc2f50d89 0x1c0a099c4510532 0x113c38840d181a2)) (q (w 0x2a0a4c1b30dbe 0xf4a050c0a10166 0x254298403b8076 0x15ec35440958796) (w 0xca428940b38b72 0x11dc23a818d0582 0x186c2ae8501049e 0x10f425382a70aa6)))) (q (q (q (w 0x1554302821b0e2a 0x61e0dc866882d3 0x1742c781e302ba 0x66e0a282bd03ea) (w 0x11740c582a10a31 0x964285825504a2 0x93c0b984588393 0x19b418241cb843e)) (q (w 0x43e1e3810e83b3 0xe72067c2f7019d 0xb141b841ff8732 0x25611280948407) (w 0x30a103c3b305d1 0x108c13440c380fe 0x39431c87bc8413 0xc0c152855d0992))) (q (q (w 0xb9421b85550c6e 0xafc28340e58cf2 0x1ef407285f90002 0x621b85530c06) (w 0x244072c865071d 0x242d5422b886e 0xc2f5822b049f 0x19f2115c67d0762)) (q (w 0x10da12cc3b1049e 0xf7c3fc40e581ca 0x95c17f87f3061a 0x422134c21b0c0a) (w 0x8e01181070302 0xf0415a8189020d 0x9a4180833b0046 0x165408b80e500f6)))))) (q (q (q (q (q (w 0x161c12c81bd0416 0xec42f583b30456 0x155431b82e50cfa 0x2104011c003086e) (w 0x1b7407285ea820f 0x95c146827d0b56 0x26c05386790016 0xc29a810700f6)) (q (w 0x223a072c02300ba 0x82c29485ab00f6 0x18dc17285950bd6 0x8c00184370aaa) (w 0x16743e540e581ca 0xa341358319017e 0xd3c03d830104ae 0x18dc17285250a52))) (q (q (w 0x10dc2a986030aaa 0x17ac011805d029e 0x39600180e51146 0x2083c0030bd5) (w 0xa941dc81ad0192 0xd040e281c10cf2 0x161c10d80910ace 0x10dc2aa855d096e)) (q (w 0x1b72064c0e5020e 0x16ac3f181098dd2 0x8c07285870192 0x204439850c8313) (w 0x17e415f8189011e 0x16ac1e381090f7a 0x157426485870dba 0x39421b85530c06)))) (q (q (q (w 0x2040c0c90046 0x19e4181832b054a 0xb942fc85ab0126 0x154c30185550c6e) (w 0xedc0648023086e 0x161a000c0c70102 0x1552000c00101ca 0xca422d4023845e)) (q (w 0xc2da4081887e 0x2122064c5c30127 0x1882072c45f0ad6 0x9941e14109844a) (w 0x6b605187ea8313 0x82e001800d0b6d 0xbea115c21b0ad9 0x1f2434f8007052e))) (q (q (w 0xd5c3d9422f8832 0x1324113425985e2 0xa06069880484fb 0x3a2142c1b30d05) (w 0x2282116c0e3045a 0xe0c11a429786fa 0xaf621e8235848e 0x87c0d1862907c5)) (q (w 0xafe2b58244843f 0xea209bc279026d 0x1b3435a42c18696 0x195c3b542d982d6) (w 0x14e053805285d3 0x9b2053c1c90751 0xa8422b41c98022 0x722136c3490742))))) (q (q (q (q (w 0xdfc2fe80c7006e 0xa8614c83388393 0x22e2ca808b0b0d 0x216c1d3816f0575) (w 0x9c43a284430e96 0x140430d863b1092 0x1c7c2ae85530ab6 0x7c40a442bb848e)) (q (w 0x3404942f3881e 0x1b740cd867c8127 0xbd61fe828c8337 0x16aa17fc3270015) (w 0x7c4406423b8476 0xe5c15043018366 0xc6605a8610861b 0x79a05ac0b50c39))) (q (q (w 0x3f432c41e7801a 0x200207ec44d072e 0x2a193c42b072e 0xa04005409b8136) (w 0xc5a140c797106a 0x42608482250696 0xadc01681c90a19 0xddc2fe83a710b6)) (q (w 0x18ec2a9860306fe 0x132400880e70ab6 0x79c2f5402d8aba 0x10dc32e810881cf) (w 0x16ac2c684ba8213 0x173400085be862f 0xd401981e28653 0x52c01e805e806b)))) (q (q (q (w 0x189c1008770807b 0x71202fc43301ae 0x74005414b82ee 0x5de10585c4803b) (w 0x17fa049c0930b85 0xacc3d6420b8422 0xecc0c786a704ce 0x99e36985b8831f)) (q (w 0x108c296818f0015 0x994196418f8766 0xb62159c3b304f2 0x624159822f026a) (w 0x1c9400483b304ca 0x97c14d413587f2 0xa4c23e82f9045e 0x63c09a800b0376))) (q (q (w 0x41423d847f0012 0x1b2424d86e50766 0xecc1218725073e 0x6261f686d6826b) (w 0x8be2c382670bd5 0x1bfc0cc81dd06c5 0xd4c2e387d30cb6 0x4d41d981050012)) (q (w 0xbdc3da41058ca2 0xecc03a87530376 0x63c23d849a80eb 0x4d61d982430d92) (w 0x61409c801f0f99 0x66600487ad0fe2 0x99e0cc82650c8d 0x5940e1847b0c95)))))))) (q (q (q (q (q (q (q (w 0xecc1e086d700ea 0x192a03ac6c90012 0x1f640c4830f02ca 0x1d415885d1092e) (w 0x99c3a686c906c6 0x241d984230332 0x1c6c2ca4075820a 0x19c08c85ab0b72)) (q (w 0xb8c17d8007007a 0xa64167818f083e 0x1e2c09987b103ae 0x5fc32582070802) (w 0xad40c4816502ce 0xecc21184970bd6 0x1b24004865109ce 0xd4c24d400787be))) (q (q (w 0xac400341898b82 0x16ac18b8350800f 0xfc03381190b0e 0xb3c0c7828f007a) (w 0x10043c581330f62 0x5940b3864b040e 0x1b5c0c1811d0052 0x17ac00381130782)) (q (w 0x1b241d98189092e 0x129a003c0090ca2 0x7041ef803d880a 0x47425b85690782) (w 0xc140ec852b0ce6 0x19e10d809105ca 0x170403381350b65 0x1f4c24a85d50b02)))) (q (q (q (w 0x16ac32883b3000e 0x1a7a003c6c90012 0x4e400f83b31076 0x1fc400487ad030a) (w 0xd4c24b85c0803f 0x44e10d80e480cf 0x43c2f585c70b56 0x19c00f8257000e)) (q (w 0x1d400486510d92 0x1562003c725020a 0x9fc0ff400985ca 0xf40e0401f87ee) (w 0xebc3cd8286807b 0x15dc19d811905be 0x19cc41780b30606 0x13c412b8603098e))) (q (q (w 0x1a640e281d909d6 0x48c17282d30b0e 0x16ac10d85b90bb2 0x191a033c6450bd6) (w 0x106416d86430ef6 0x1f640da82090536 0x19c2e382790c32 0xeac18440678b42)) (q (w 0x1b243a383fd05de 0x1d407285c680eb 0x19c10d87d90bda 0x1bcc2d586450bd6) (w 0x161a033c725000e 0x191c17f40758ca2 0xfbc12386308167 0x1dec1ba83d505a2))))) (q (q (q (q (w 0xc8c059831d03ba 0x189c10485ed0832 0xd4c2e382790fa6 0x7e42d58423045e) (w 0xcbc166829a8167 0x9e43a3810106aa 0x190a080c2ef0f6e 0x40617781010c8e)) (q (w 0x90a082c4c510b1 0x6b4185800b0832 0xccc0e2833b00f6 0x6442ca81050cd6) (w 0x41610d85a10246 0x37c12a84a30805 0x1d7c0e281510812 0x86c09180c30cd6))) (q (q (w 0x68c43f40df808a 0x37c27d82550f86 0x414022804309de 0x86c09180c3078e) (w 0xcec1e640438b42 0xb4416e829b0752 0xa442bb853d04ea 0xfc02380df051a)) (q (w 0x1efc3324047878e 0x165405a87bb0832 0x10c13180470322 0x17442d086c90936) (w 0x4042e380cb0bd6 0x139c0fc85870166 0x17642e886f30b56 0x1e0338725000e)))) (q (q (q (w 0x133a021c7630b55 0x2a023c0910c6a 0x12e07780530096 0xa341ea82a9051d) (w 0x19e1a282bc80a7 0x1dea059c4910915 0xe402940b5904a 0x13ec42440398066)) (q (w 0xd6c013830a80a7 0xbbc0d840278892 0xdfc3ad40c3884a 0x10dc063802c8197) (w 0x10dc2a98603006e 0x37e39985aa805b 0x1fea077c38305d1 0x186405a410184e6))) (q (q (w 0x43e1c182ba820b 0x16aa016c37f0059 0x2a42d540b7816e 0x46610d84b28153) (w 0x18fa099c1b70b55 0x4d610c868b080a 0x221a0a8c0890699 0x5e412a84a702da)) (q (w 0x49c2d54165842e 0x59e0e685aa824f 0x16aa0b6c1d10b55 0x73c2d5417983d6) (w 0x6260f985aa8307 0x16aa058c0b10b55 0x7542d5418f83a6 0x2ee0de80ba8323)))))) (q (q (q (q (q (w 0x16aa04ec09d0b55 0x2b42d540a5814a 0x2e605c85aa815b 0x16aa096c12d0b55) (w 0x7c42d5419983de 0x6c60d985aa835b 0x4e2097c12f0b55 0x8c42d54139837a)) (q (w 0x6de36785aa8367 0x16aa0e1c6c10b55 0x1b6c2d541cd8452 0x74637c85aa839f) (w 0x16aa0e9c6df0b55 0x1a842d541d589da 0x76637d85aa83af 0x16aa0eec61f0b55))) (q (q (w 0x1fa42d541eb8f12 0x7c640b85aa83df 0x16aa0f9c7770b55 0x7f42d541ff8d56) (w 0x2f605e85aa83fb 0x16aa0cbc1970b55 0x1c342d541bf837e 0x8260de8698840f)) (q (w 0x16aa114c8930b55 0x1af42d542318c9e 0x99e33a85aa8487 0xd4a139c28b0b55) (w 0x6f40884275837a 0x6f61c885aa8223 0x16aa0a4c1490b55 0xa142d540a18142)))) (q (q (q (w 0xa2e18085aa850b 0x16aa140c2810b55 0x1024370429985e6 0x5600a8013060a) (w 0xaa62dd80070b6d 0x155404b801b0389 0xf5200dc55d096e 0xfdc20984190546)) (q (w 0x25e13f839903f6 0x71615480030b89 0x7ee1a586070d11 0x130213fc7bb0c21) (w 0x6b40bc42a385de 0x19ac302803c82f3 0xbbc324805e8553 0x1d74382800a80bf))) (q (q (w 0x1eba02fc05f05de 0x1b742f442b18f02 0xd9c0368833056b 0xbbc14d80c3064a) (w 0x1b602f836106ae 0x1f1414488530039 0xd9c15a82ef04c2 0x20943b880c30726)) (q (w 0xd841ab82ef0536 0x69200ec06d00be 0xfd202fc66b0c6e 0xa9c1f2406d871a) (w 0x86c22d84a70187 0xa9e1c08518834b 0x208a15ac4270941 0xd1408c821b04d2))))) (q (q (q (q (w 0x43e087843684d3 0x30a15dc1330305 0x58440584410246 0x1554302855d096e) (w 0x58605587c48187 0xaf63f780850a71 0x12c2166c2ab06e5 0xa6a167c2250696)) (q (w 0xefc14682ad0586 0x214178841904c2 0xa6a156c2bd0fde 0x9641b0882504ee) (w 0x2c02787b304c2 0x96615680af0fde 0xa24239832f0599 0x34c13d8101063e))) (q (q (w 0x1941d84101809e 0x964080804f0fc2 0x1ecc05787ef0016 0x19613082ad02c2) (w 0x17bc2f8885103f5 0x10e415085d30b2e 0xb3c1bf864083f7 0x7e42e985970bde)) (q (w 0x7ea13bc5c700f6 0xcbc13b843b093e 0xb0c239829b0356 0x1f8419d87c503a2) (w 0x2c12c8101009e 0x9840b080af0fde 0x1ecc15582d100ca 0x2c027828d055a)))) (q (q (q (w 0x98415680af0fde 0x1fbc005804f0522 0x19615680af04c2 0xf12057c40d091d) (w 0x2a080c6050f1a 0x58641981f3014a 0x6ae116853706d1 0xa9a0e4c2eb0391)) (q (w 0xd2419f8173097e 0x1c54253874309fa 0x1574280843d0436 0x156c31d85530c36) (w 0xcfc1d14173886e 0xe0c3a541d186f2 0x2ce21080b283f7 0x1e42116c2110635))) (q (q (w 0xa74129425984d2 0x17c3c84253860e 0x9de28a85ea80bf 0x1732114c2290b41) (w 0x4c214ec5bf0006 0x8c21b413184f2 0xa860ce87208047 0x18142ae8501014d)) (q (w 0x29e2ad863b0aaa 0x16820afc15f0b41 0x4cc0b6412f825e 0x27415d4133813a) (w 0x65e06a8196854f 0x1682156c6590645 0x6c4068404d809a 0x86055802081a3))))))) (q (q (q (q (q (q (w 0x2a055c15b0b41 0x9c3b8415b8fee 0x9e13d82ef0ee6 0x9440a8818b09e5) (w 0x15740158501096e 0x10dc39487e309fa 0x16820a8c0890432 0x89c27042bb8e4a)) (q (w 0xe5c1cc829a844f 0xe040e88760857b 0x7160bb81c483a3 0x77a068c1ad01a1) (w 0x10ac18641df8822 0xb4e3b581068587 0x9ca11cc239020d 0x1cc03842738436))) (q (q (w 0x1ce10d82a880e3 0x1e2025c1150095 0x23c00a40798376 0x23e09485a0802b) (w 0x168208ac1270b41 0x1742d0412783ee 0x15e02b85a080bb 0x1682028c0510b41)) (q (w 0x7d42d04129825a 0x6660cc85a0825b 0x168209fc13f0b41 0x5142d04147828e) (w 0x4ae09585a0828b 0x168202dc05b0b41 0x55c2d041438286 0x5560aa85a082af)))) (q (q (q (w 0x4ea0aec15d0b41 0x53c09c413b829e 0x4e61df83c3030a 0x17b20a7c14507a5) (w 0x10140a941f5885a 0x53a0a9c2d7086e 0x155c0b9414f8862 0x30c1194173886e)) (q (w 0x1fc25584ef0a42 0x14dc14185490242 0x1324280821b0356 0x1554302855d096e) (w 0x181404080a68187 0x18ec1d482b90aaa 0x102435b40818ab6 0xc14152825a814f))) (q (q (w 0x6ae02e815c8243 0x7de096805d0155 0x9240ed808f0155 0x14ca047c05b026e) (w 0x544394855d0026 0x4e0448219086e 0x54617682410955 0x217c13d81430299)) (q (w 0x4b402e80d501e6 0x76e0a2815c829b 0xdb4326875d04fd 0x340e2423385de) (w 0x4920e2c31304ea 0x202c00bc1c1002e 0x135c26e8215035e 0x3c4407809a835f))))) (q (q (q (q (w 0x26e35980d501ea 0x3c60f981bd0015 0xed40dd82950ee1 0xff4190800b0f5e) (w 0x10cc131825d0c8e 0x1eea07ac2ef0eba 0xd7407e41c18cca 0x3f615181c10f1e)) (q (w 0xab2120c1290515 0x59c05680eb083a 0xbd2075c2a70322 0x3d4078416784f2) (w 0x3e40a2867a81e3 0x64207ac12d01aa 0x3c207cc0ad0252 0x3c6177875d02c2))) (q (q (w 0x4e212dc1270875 0x61c0ae42638832 0x5aa0c3c1e303d2 0x9240dc81e3027e) (w 0x4bc0ff41b9889e 0x7fe10a831a83c7 0xe1210ac14507a1 0x61c0554283828a)) (q (w 0xa560a18051030f 0xa960f2817d02ad 0x98e13082630611 0x13602680570015) (w 0x5fe0bf818502bd 0x6da026c1bb0099 0x2740a44185822a 0x36414240cd819a)))) (q (q (q (w 0x61206cc1990286 0x78a0c2c1990366 0x28606c81990142 0x9943b880cf0015) (w 0x10ac09583c504be 0x6e4193817f0dba 0x10ac09680d5052a 0x68427040cf80ba)) (q (w 0x1ce406280c10092 0x18dc1a68049802a 0x15742aa85010992 0x24421b87290fc6) (w 0x3062c3865f0416 0x2441a6820b0091 0x16e406780c08093 0x7fc40e80728183))) (q (q (w 0x1364092815280e7 0x5943aa887f103a 0x14042aa8605096e 0x1cc04684370aba) (w 0x6bc27481a705aa 0x18ec27e82510316 0x181425b81650ab6 0x10dc2ae85010aaa)) (q (w 0x96408340738436 0x30436e85d10b8e 0x4b434d8894818b 0x171a067c11700ba) (w 0x16e406080c50002 0x6d41ff80ae8183 0x79409f839504ce 0x2be0d8842b0332)))))) (q (q (q (q (q (w 0x8a4057817d02bd 0x2c094805b0332 0x2be1ca80d90526 0x8a4152813f0399) (w 0x3160cc81b1025e 0x57c075819d00dd 0x10ac02e859d0502 0x1be06086dd025e)) (q (w 0x161a050c0a10db9 0xae4129406f80de 0x22c1a385af0752 0x18dc31d80a10b2a) (w 0x15742aa855b0992 0x22e06e85d1086e 0x1ba050c03f02bd 0x1b72037c0c10116))) (q (q (w 0x1be03780c1015e 0x312001c0030b8d 0x402045c6dd085a 0x10dc011855504ae) (w 0x22c2ca834f0442 0x1b7409780030bd6 0x8e2dc806f0182 0x1be0f0817d02a9)) (q (w 0xa6a045c85b0391 0x1743c780970cce 0x4dc0f640af84f2 0x161c048882b0852) (w 0x9e40a2814f0836 0x9ba060c023015e 0x7dc0ae817b0492 0x3160a2805d025a)))) (q (q (q (w 0x171a075c0230b0e 0x17443698101820e 0x2a060c0c101d6 0x1bf405a82f70072) (w 0x2d630c82790262 0x30400080230b8e 0x2064047800a8183 0x6640a283e901b2)) (q (w 0x23e06080230362 0x2ac0c8805101b5 0x20641248115054a 0x6640a280c503d2) (w 0x30401184290362 0x1782047c5b9011e 0x31604780c187b6 0xa6c1cb81df00ed))) (q (q (w 0x1c0404b83b30d5e 0x17ac21482790b3e 0xb8203bc0c5011e 0x1fdc00f804b010a) (w 0x46424f807b04f2 0xd1422980c5086a 0x1dc04a85950ba2 0x1dc229822f01aa)) (q (w 0x7e06280b50ba2 0x41c2e882590e01 0x23c00f85c70002 0x3141278700803f) (w 0x7e2dc808f003e 0x2182025c0d502f1 0x67c06140778346 0xaf4013831c811f))))) (q (q (q (q (w 0x9e177842b0ee6 0xa2204bc07b0fc5 0xb3432c800b00a2 0x7cc18481bd0cca) (w 0x14614d825d05de 0x504191809f0cb1 0xbbc09680d500ba 0x1ffc3328594813f)) (q (w 0x2d62f586dd0212 0x144215809f0b0e 0xa8c21a849f0586 0x1462e8801f004e) (w 0x8843b6834b0101 0x142040c55b0c76 0x7c3a3801f003a 0x196433787708187))) (q (q (w 0x31615181c101fa 0x9e00f80270bd5 0x3142c381090b29 0x12d4177842b063a) (w 0x9e2e88027003e 0xc4c3ed81610085 0x30c00f82ef0856 0x9e00f801d004e)) (q (w 0xe5402880af0b0d 0x1943804051804e 0x1460288587003e 0xaac185827f0221) (w 0xa34143803900b6 0x97417782790eae 0xa6c00f8773016a 0x3740138399072e)))) (q (q (q (w 0xacc09c403980a2 0x14438080b50766 0xe5c14d825d0ee6 0xe400f80270732) (w 0x1964158800a8073 0xc240de80b7059a 0x7cc3b9825d055e 0x7c177842b0072)) (q (w 0xe641cb829b072a 0x9c1ca85d1004e 0x47c3af881c804f 0x14615d85e88073) (w 0x1c2057c1270cb5 0x1eba038c29b076a 0x17c421580c50c8e 0x16ec2cb87bb005e))) (q (q (w 0xaf424d40b58436 0x30e212843904ba 0xa7c2cd80a306b1 0x1edc12e82bd05de) (w 0xbbc1f587ab0cc2 0xd1419d834b0b72 0xcec1a2834b016a 0x15d413e84e08147)) (q (w 0xfc43858271033e 0xbe01782170422 0x2cc248836f0579 0x7e404d40b3888e) (w 0x17a400385e08137 0x3161ec85d8816b 0x1442dc833b0ffe 0x35404d40eb816a)))))))))) (q (q (q (q (w 0x17b405980c48137 0xba059c5eb0676 0x2cc03a8343067a 0x14407583470b2a) (w 0xbe05a85e90146 0xbc39184970ba1 0xdd410d813c8147 0x30c1ca85ed0167)) (q (w 0xfac3d5866100f6 0xcec05185b90bd6 0x30e01785d0816b 0x161c02380690aed) (w 0x4f2023c21b0246 0xdd42c3821b0122 0x181413281a881d7 0x1e1427d800b0cd6))) (q (q (w 0x1a438982550526 0x3ac10d85870122 0x2cc02385d880d3 0x11e03485870122) (w 0x11c034c7d90bd9 0x2d405185eb0676 0x45c04d40478186 0x11e05780c3008e)) (q (w 0xb243ff825d00e1 0x19843db81110176 0x109400382ef0f56 0x1f5c2f540718b72) (w 0x165204dc5d1084a 0xcec038809b069e 0x17a43288047005e 0x11e123873a805f)))) (w 0x1261c5804901d1 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(1,16980295765),(2,106397499862643920616349702),(3,2040039),(4,572025877991956505),(6,139102516093015),(8,153933305790469),(9,66524010487833),(10,102770058244427991996243973),(11,6247705145133016491029139992936485),(12,84627906768339931943206918),(13,1697903792789823493),(14,15101255893),(15,17114497145),(16,1013427026496037017),(17,1148544363044741160),(18,1013427027972497541),(19,17114521721),(22,563016480385064985),(23,118205553811509),(24,13960249479),(26,104465953792135),(27,1540282755445891091),(28,51177813408813617934255669873480155177),(29,9076838540034977226887),(30,114859316620748507757060116),(32,53174799121505360246841867837464788996),(33,125350097354793),(35,572010485164711956),(36,6896811639964329257360832747216916),(37,1108003718585065524),(38,98416559464488),(40,983080),(41,27918327868),(42,959381083127947397),(43,84121834528808),(45,9195003944),(46,10268778536),(47,4464526443736700723220),(48,2988723844902211919876),(50,15369674905),(51,69827377766485),(52,16711950462),(54,38387490409368232504180780),(55,57733181584610906826932264),(57,37783396425436292029153305),(58,2039832),(59,68727597277225),(60,628937015609942896494368686227),(64,207266331238429),(65,118211795386461),(66,10268852361),(67,1261030437598470149),(69,871613161145125369695011790873),(71,933444571763011870982349856793),(73,1139536064412590180),(74,68725181423645),(75,81921736646678),(76,25389360799403214108672004),(78,84122639949876),(79,1108003720128569384),(80,828759099465596937),(82,117107988783156),(83,841829452995734164010535272452),(84,86321931657268),(85,828753601908244520),(86,84122639835188),(87,16711868456),(88,117108257234996),(91,117108525670452),(92,117107988668468),(94,117107988676660),(96,15436029993),(98,15301664809),(100,1139536064413335652),(101,66526963794007),(102,1107986673671757876),(103,123705595469864),(104,127003861770292),(108,118206560108584),(109,963853893275656326),(111,846777896961876020),(114,69827377684540),(115,8322490455),(118,69825498357789),(119,572025880273756245),(120,14430150708),(122,127008022667304),(123,1135032458745421865),(124,6936804518167793008680),(125,15238051027666000945239),(128,14362312789),(130,1040455223410737285),(131,8322211925),(135,8523817057),(137,69827377684533),(138,95118829191208),(141,32946770778245046251143196),(144,841897153395215068136558723076),(148,90718635196456),(150,12416393256),(151,125905154768936),(153,828752501658509364),(154,4612122901679660310548),(157,1026915284114505769),(159,11745419304),(160,959367885968556165),(161,11208286248),(162,15503515688),(163,127004801294376),(164,1107986673470439476),(165,11363685274753373151252),(166,118208037330984),(168,122416283436329223074136068),(171,828759099600830504),(172,4612235524108890841148),(173,1040449721691324548),(174,828759099600601128),(177,37478951172067865758367772),(178,114859760166774358537576493),(179,127008023158920),(180,13909417057456000319541),(182,828760198978109492),(185,572025880273756213),(186,6247705145132758223095811149037572),(187,1139537163924217958),(190,12819341489),(193,846777896961998900),(194,139099831173160),(195,9076626837866068115496),(196,16711622708),(199,846774597487591476),(200,846777896022474804),(201,139104932864215),(202,139654017433777),(203,1108003717578432564),(204,12415565864),(205,125354594451577),(210,114861382656092462492590124),(213,828759099600740392),(214,12416393268),(216,1466420),(219,103366442385460),(223,125904350126132),(225,1139511871331672116),(226,9334737114967692730421),(227,76775866352537745550262422),(229,14020966716627682312237),(231,846777894210412596),(232,63477776521384771730938018378058940460),(233,828760199582089268),(234,76169374120717993496444980),(235,139100905914420),(236,1022420481855488052),(237,1040432680804614184),(238,117112082309172),(241,1031425479670136872),(243,16979533911),(245,7859141735599918260276),(247,968358592548855860),(248,84122639843380),(250,2023550),(251,91270472212520),(253,210015244525627),(254,1121513416210718772),(256,1108009218089869462),(257,76171514123198172359172303),(259,9335183005970116821044),(260,83568588398613),(261,1387155418434150425),(262,283750967458062340),(266,1108016365720846376),(270,175924880678941),(271,563017030408970281),(275,84627943580750642961260569),(276,125906698272808),(277,68727597416501),(278,169328750534676),(279,1135023664531251253),(280,1112492474402766900),(281,139102651064477),(282,69827176439900),(283,9335061429123893952540),(284,53332153114649),(285,9408969982263881269300),(287,26105864236),(288,959350842195345448),(289,1139511871331786804),(290,175930383654953),(292,17114325164),(294,139650796069038),(295,15504023604),(300,8449171802239359688757),(301,16712122408),(305,8449599694783843311657),(308,15385615950514420883509),(310,114860939934234693262360653),(313,6789203543979815764029),(314,1139537709519003701),(315,175938772312112),(321,127008962560040),(325,117108995465268),(331,14093884498192760496175),(332,950343644082241588),(334,1144053407936053374),(336,11879309433),(338,74355911604319755567398952),(346,2039860),(349,2039848),(351,210564999929897),(352,1585335794821365789),(355,66522131382280),(359,15385147560757058314260),(361,1585320401457307733),(363,563016477431971876),(371,4686035998008136097852),(396,117108525670534),(399,122060220711062),(402,123709488226454),(404,9371959417022582866041),(411,9371513496330056687701),(431,15435866153),(452,136347965382681),(461,1121518367436087494),(478,1135033014474604692),(484,9335083945472898539728),(496,4612235513113774637133),(499,193522570109008),(500,118209849376915),(510,127008023158981),(523,139102919499972),(569,139103053717710),(595,1711436586065690677),(598,224851335888900),(600,15385147558008749203476),(603,3547445),(611,3514649),(612,3547417),(613,15436906537),(620,3252517),(624,217707194990636),(631,218254266122244),(634,139102516822221),(635,1144040764491153529),(638,8120664112),(640,3547457),(641,1441220602986995729),(644,3318085),(652,3320765255823988736044),(655,138548934582325),(662,1126035161941188755),(663,3449175),(667,1261055727171215367),(671,17047216301),(674,3416421),(677,175930249445405),(689,15790975927630359339028),(705,1026904286044692504),(723,117657945956485),(726,9150274193224595308596),(727,1585320401457291293),(763,1720444885033271358),(766,1540284404713701401),(769,3383639),(770,3416445),(775,120960574496901),(781,3383679),(786,69827109249049),(790,572025880273862718),(791,4686035998008270356542),(795,3416405),(797,3514721),(803,14429642884),(808,2039961),(809,3514653),(811,2891897),(818,121510330744989),(832,85838345315539249942134796),(834,10268893316),(843,21475876912),(850,563017030140936221),(854,12618144956902162448454),(856,130857387548838),(861,1261030437330010129),(873,563003285439946777),(876,141304358969468),(878,15436906617),(880,11363577184513824161817),(886,213856219611140),(890,153937466564628),(896,15301812265),(906,1711437685778513980),(911,8120680496),(912,8523817008),(915,8523817020),(930,1720444882952527919),(931,127008492937429),(932,9887819639268466335748),(933,210015244501051),(936,572024229194088508),(938,21475860539),(939,127008023158934),(946,38386973864499874327928857),(948,572025878662856733),(949,1585335794821480533),(952,119861197504711),(956,127008492937366),(959,3579091739247865643028),(976,436899747228958742),(977,8153897781426362400790),(979,37782510954696409709248534),(989,120960574529669),(1004,17114800353),(1007,118211258417287),(1009,66522131382292),(1014,9224480048822248685746),(1019,127008022667411),(1023,125908847091925),(1036,1040435979876712614),(1042,15101280465),(1049,125908511531156),(1051,14093884498193632993367),(1058,16980582625),(1060,21475876924),(1063,1139534415213011092),(1082,6789203551128319410278),(1085,1387137825308483604),(1087,26575626284),(1104,1720444885033271343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xa6a038c20d04a1 0x41204dc3250402 0x1ec25840a384f2 0x1dc4162839a8167) (w 0x1ffc20b84730792 0x2d617784f504c2 0xc2029c4b100a5 0x20cc33283190406)) (q (w 0x11a018c7ff04c2 0x126c05a85b90412 0x3141cf84250872 0x144003802f0bc2) (w 0x14a023c5ed0bd2 0x17440c985eb0436 0x174400e85b90412 0x17b402385e9005e))) (q (q (w 0x12f40228748808f 0x43411f80e1074a 0x40c10e85030216 0x18ec27d81350d02) (w 0x12c42ca84c70ca6 0x1ec28f85eb0ac6 0x12441cf88330062 0x124411784250872)) (q (w 0x132a018c4250872 0x1742018c031000e 0x11c2c380310fb2 0x19442f4802f00a2) (w 0xecc10a402f8bd2 0x1c5408d84588063 0x1340c34047887a 0x4b4218814503d2)))) (q (q (q (w 0x14e1fb86b0809b 0x17b205ac02f0b8d 0x1b6421c40bb81da 0x17a405d80c3884e) (w 0x3c1bd80608177 0xb04340806302e2 0x194c2a580e90746 0x158c27d84c50a7a)) (q (w 0xd2c1128089059e 0x2ec05a85e900ea 0x17a2007c5d10b2a 0x1862f5800f108a) (w 0x1f6411280e50bd9 0x17a401780610b8e 0x98a007c595001e 0x178406280618f76))) (q (q (w 0x17ac1b68063800e 0x171c00781070b72 0x1d6028802f0bd2 0x2d6017837f0b8d) (w 0xe8c1de80b30a79 0x114c030833b06d6 0x174410d80b5018a 0x17a400380510bc2)) (q (w 0x142030c075001e 0x1841b285e900c6 0x1944117400f801e 0x1d422985e90ba2) (w 0x44c2e3400f801e 0x17a40348075005e 0x10c4018400f801e 0xc60bb85e4805f))))) (q (q (q (q (w 0x3a030c13f03c9 0x213c2dc40138026 0x1712031c07b0122 0x172a03ac5e7004e) (w 0x3ea059c5f3004e 0x9c2eb40b5828a 0x52c01e40bb8b82 0x1ec041403d8446)) (q (w 0x9c2f640838746 0x16e2070c5c7018b 0x20c07140eb803a 0x1d5c3a380bf06ea) (w 0x3b614185b48107 0x174207dc10f001d 0x18c02440fd803a 0x17ac07e85b90ba2))) (q (q (w 0x12dc264850101f6 0x10dc2aa86370aba 0x171c00780c5001e 0x18c0e285ea80c7) (w 0x16c3234063801e 0x3a02dc75702ce 0x9d42e340fd8e4e 0xff411b83088207)) (q (w 0xbbc00e80830026 0x41612282268107 0x12dc280822d0b72 0x13242ad863b0106) (w 0x42600784370aba 0x20c08480910b71 0x156c264863b0bc2 0x3c03184370aba)))) (q (q (q (w 0x20c062800e8107 0x85c0d184fc8107 0x20e0418063001e 0xf9c2bc82d100a9) (w 0x2fc32385d50d76 0x132413c8757003a 0x10dc2ad863b0aba 0x15600783130166)) (q (w 0x244105887b0209 0x132425b80550b7a 0x2cc21b855d0a02 0x3c18980830bca) (w 0x40c018405580c6 0x1562f5800f00aa 0x8cc2df80910091 0x9c07d80130b36))) (q (q (w 0x157425b84c90a02 0x3c21b85550c6e 0x3c00685c68027 0x12400f829c8093) (w 0x4e007801301f6 0x3c00983db00a9 0x29c0ba86e08027 0x1ac09040498122)) (q (w 0x136c376850902a2 0x126048804909aa 0x4e00980eb0ba1 0x3a400a802b0091) (w 0x12dc31b809101c6 0x10dc2ae85550992 0x15400783d70026 0x4c0f385c68027)))))) (q (q (q (q (q (w 0x3c02a83db001e 0x561bf808a8027 0x5cc009c0130bd5 0x9c2c8402b801e) (w 0x16c2df40498b36 0x1d436985c7004e 0xae015800f0026 0xaa02ac01f0b7d)) (q (w 0xae0078013005a 0xac00983d700e5 0x12dc01e402b801e 0xb62aa86050aba) (w 0x86c3aa81650081 0x157425b84c90a02 0x3c21b85550c0a 0x132437a807f011a))) (q (q (w 0x4c00784370aba 0xe1c1c68046807b 0x91c27d87510c0a 0x224048821b1092) (w 0x4c00780e1087a 0x3f2020c03d0056 0x171a023c0130436 0x1404038401d803a)) (q (w 0x1f8c2ae802d0036 0x16fc10d800f086e 0x11c05d801d003e 0x3c015803d0082) (w 0x11c070401b8026 0x68c047401d801e 0x6c009845304ee 0x7421b855d0a02)))) (q (q (q (w 0xd1c02f4013801e 0x4e00985868037 0x7600980f50b8d 0x91c0b4402b8bc2) (w 0x15c15081da805b 0x4c096804d0d0a 0x94342403d801e 0x3c0cd805303ee)) (q (w 0x1542f681450026 0x174401e800f0002 0x4c03280258056 0xee0a3803a807b) (w 0xbc16581950355 0x4c076812d028a 0xf4007801f076e 0x17440078001004a))) (q (q (w 0x3c36e80258056 0x101400b82d6805f 0x8fc26c8547034a 0x86c115816510fe) (w 0x12dc28083b70062 0x10dc2aa86050aba 0xac0128313005e 0x199428f4017801e)) (q (w 0x674307805304aa 0x61c0ae86850bda 0x3409681450862 0x7421b855d0a02) (w 0x2d4009805d001e 0x5c00e84370aa6 0x10da00ec00f078e 0xcdc0654025805a))))) (q (q (q (q (w 0x5c00f85bf0b9a 0x43c007801d078e 0x5e00783c7002e 0x5a00ec0ef001d) (w 0x1b7400bc01301ea 0xae007801300ca 0x13da016c1070b71 0xca408385d104b2)) (q (w 0x5c01580230b7e 0xac0168113001e 0x2540678590805b 0x16c410d81590b82) (w 0xac01185cd087a 0x3c00b802d0026 0xb400185b08047 0xe011802b0bd6))) (q (q (w 0x8e001814d0025 0x1b72015c0fb0ba1 0x26c412829104be 0x354100801700ba) (w 0x3c00184330026 0x6a015c02b002f 0x3cc2df85d700f6 0x17404f80170432)) (q (w 0xc4c011802b0092 0x10cc096800f004e 0xe001801301aa 0x179a00bc04f0025) (w 0x10bc00dc5cf021e 0xc7c14782c5038e 0x3c1ed802704f6 0x5c00980d30006)))) (q (q (q (w 0x6e00d800e8047 0x4c02c800b0fee 0xc00783db004e 0xb6051815a8057) (w 0xc00783db0035 0xa3c16281c68037 0xac00d82790ef2 0x6e00780270046)) (q (w 0x178200bc0170fbd 0xf6c04d8017005a 0x3542198003001e 0x354219801b0026) (w 0x6e2e380178026 0x3c38080650025 0x79c00d40138006 0x16c200dc00f0bd6))) (q (q (w 0x10dc2aa801b04d2 0x8e00b800f0026 0x86c253874b0071 0xf3c13586ad0812) (w 0xecc218826d07de 0x10f41be8297106e 0x6c1ed85bf0b6e 0x1554302855d096e)) (q (w 0x18ec2a9861b0c06 0x7c00184370ab6 0x9a4011800f0026 0x6c00784370aaa) (w 0x7c01283288047 0x4c01185d10036 0xc00783db002e 0x400e85d08037))))))) (q (q (q (q (q (q (w 0x24c2e185df0bd6 0x4c00f801b0b6a 0x3c001801707ba 0xd2007c2b50007) (w 0x6640ab80ab02fa 0x3c2009c0030286 0x88407240178006 0x7601085950037)) (q (w 0x60a010c00302d9 0xc0c740238006 0xae0018190804b 0x272016c003016d) (w 0xc052402f8006 0xd600180ac8063 0x6c201cc0030171 0xc2d6403d8006))) (q (q (w 0x11e00181b68083 0x73a024c0030385 0xc0e9404d8006 0x14e00181d4809f) (w 0x76202ac00303ad 0xc11d40598006 0x176001816280b7 0x26202fc00303b9)) (q (w 0xc02140638006 0x19600181ea8087 0x7ba035c00301bd 0xc0fe40718006) (w 0x1d600181be80e7 0x8c203fc003040d 0xc12140838006 0x22e00181488113)))) (q (q (q (w 0x93a046c0030179 0xc145408f8006 0x25600182988123 0x6b204cc00303e1) (w 0xc0c4409b8006 0x27e00180a8813b 0x4ba051c0030161 0xc06840a58006)) (q (w 0x2a60018128814f 0x452056c0030331 0xc0cb40b18006 0x2d600181328167) (w 0x78a05bc0030451 0xc07c40b98006 0x2f600180cc8177 0x362062c0030309))) (q (q (w 0xc12040cb8006 0xe001804a819b 0x2a025c7d90bd1 0x2b40528075016a) (w 0x2dc05280130b0e 0x132405080e88027 0x10dc27e855d033a 0x1ec05b820f014a)) (q (w 0x14400980ad0172 0x7ec2d7805c8027 0x23c06040518706 0x8a009c5e90026) (w 0x17a202ec20f013e 0x3c0094075803e 0xe40548020801f 0x2c018808a8027))))) (q (q (q (q (w 0x2b406580130c8e 0x43c2dd80430063 0xe6007803d0866 0xe601c810f0b91) (w 0xc6219803d0061 0xe42d980170b81 0xe608785c0802f 0xac10280b102d5)) (q (w 0x2ec005802f00e2 0x11c29f813a805f 0x2cc0458055006a 0x3c219809b0006) (w 0x1d140b78050806b 0x14043b586971092 0x18ec2a9861b0aba 0x5c1c184370ab6))) (q (q (w 0xd601a85ea80a3 0x12604480490015 0xba028c0510ba1 0xc04d80cb049a) (w 0xbe21985890166 0x25403c808501e5 0xc06a809b013e 0x15621985890166)) (q (w 0x1da406a84710069 0x8f401780550b2e 0x11c421985890006 0x12403385ee8007) (w 0x1d92017c0cb015a 0xbc2cb82470706 0x1442e980030086 0x1722001c00f002e)))) (q (q (q (w 0x171c05780030072 0x1a12001c00f0086 0x2640f480210152 0x5e05381450862) (w 0xbe00783d70bb1 0x10c406680bd0015 0xd609685e1014e 0xdf42db865705a5)) (q (w 0xd4096803d002e 0xc2f4802f0b0e 0x5e15d80030712 0x183c17180bf0f45) (w 0x17ba017c05f0282 0x17a201ac00f01ee 0x5c0018035001a 0x17ac1ee80c8806b))) (q (q (w 0xd42dd80170626 0xd60078003020e 0x186c14b807703a1 0x156c31d826d0aa6) (w 0x10dc2aa8605087a 0xc4201cc00306fa 0x4ec17380290676 0x26c048804f04e6)) (q (w 0xe42c48041007a 0x5c00782fd0006 0x641dd4029806a 0x13bc18a8045080e) (w 0xdc1d382b7023a 0x146401284e10a6e 0x13242a2852f0c76 0xcfc107821308aa)))))) (q (q (q (q (q (w 0x15d42b785710ae6 0xbf42fb862f0ea2 0x10f410f837d07c2 0x165c016803d048e) (w 0x10f41be85db0d4a 0xafc4504019801e 0xc1be80390032 0xe01a80170052)) (q (w 0xe42dd83450469 0x5c01a8003087a 0x6600785d88007 0xd7a012c04f0275) (w 0xc00b8019000e 0x7e4041843a8007 0x60402f813a802f 0x10ec0398017081e))) (q (q (w 0x5e00780a303f2 0x1772014c0e70bd1 0xd600785db0126 0x62001c0030ba1) (w 0x5143f6403987ba 0xbdc06b83e900fe 0x32c062806b0016 0x3c01e8433015a)) (q (w 0x72c03685f68083 0x1c84316818d0eaa 0x1574280843d048e 0x154c30d85550c0a) (w 0x6740ed4045886e 0x2fc163871f007e 0x5140f2823d03d2 0xfe01e80ad0862)))) (q (q (q (w 0x21242f5820f0081 0x14041eb83dd008a 0x171c00c84370aba 0x17841ec825a8083) (w 0x171c2f48007084a 0x82003c0190082 0x7200cc00f004a 0x16e40148039025a)) (q (w 0x1c00185e90002 0x431285868003 0x2114000c0070bd2 0xb401140038006) (w 0x39400d820f0b2a 0xf400185eb000e 0x1652001c001013a 0x41c00d80e500ba))) (q (q (w 0xf400380030b72 0x41a000c001013a 0x1c00185b90012 0x1ba000c0010b0e) (w 0x9c2c540038152 0x14b2003c0010afe 0x26046800b00b6 0x28c34281f50115)) (q (w 0x2b401e80130b0e 0x7c27b400b8002 0x3c1e3800b0037 0xf5c01a401d8002) (w 0x92c03040218062 0x8e21680ad007a 0x96007800109ed 0x14a004c42d0011))))) (q (q (q (q (w 0x7a40f280bf012e 0x8c03280090286 0x842298025085a 0xf41e383b50026) (w 0x6c007801d015a 0x6e0078001078e 0x924058806f008d 0x50c0f481e50066)) (q (w 0xf400980650012 0x26011842d015a 0x7a009c01b0bd1 0x2e00085e70016) (w 0x1a1402b80030175 0x51443a88190b0e 0x4056803d0016 0x179c004801e8007))) (q (q (w 0x260078001076a 0x2a405582a50099 0x51421880ad007a 0xc01f80088017) (w 0x1bc05d40038026 0x26056868500ae 0x51443a800b0c8d 0x4056803d0bc6)) (q (w 0x16401d80da8017 0x24005842d0056 0x20642f882490162 0xf42f1814510ea) (w 0x40098003015a 0x206412480b1054a 0x17c42f1842d028a 0x4c01e80ad0006)))) (q (q (q (w 0x17b2001c2bb0002 0xf7400140098002 0x1c2c4400b8bd2 0x22c06a85c6800f) (w 0x1c21680a30136 0x641bf802e800f 0xc01e80a30136 0x242dc80070ba2)) (q (w 0x1c2c18588800f 0x10ea003c00f0006 0x242168007013a 0x4e1ee85f0800f) (w 0x42ef858b002e 0xa00bc00f0006 0x1c025800f0e02 0x17f2003c5b9002e))) (q (q (w 0x14dc1bf8015000a 0x3c02140058006 0xdc03140158006 0x31c1bf86f50022) (w 0x3fc008c0030a6e 0x157426485530c06 0xc0038043086e 0x31c0214017801e)) (q (w 0x6e0078003000e 0x1f4256850f0009 0x1664043801b0fc6 0x156c31d85530c06) (w 0x10dc2ae84c90a6e 0x1c00b8043001a 0x42002c00f0006 0x157426485530c06)))))))) (q (q (q (w 0x1c02184370102 0x1744002800f0006 0x3606185e8800b 0x46063837f0f4d) (w 0xb400c85a70115 0x5e001842d007a 0x16541a582210021 0xc4c2f4809d002e)) (q (w 0x3400380dd0086 0x3c0018009000a 0x2c2ec40058ba2 0x3c00280090fb2) (w 0x1e17e80058b72 0x400180130bbd 0x1c03a4003801e 0xc4c00a40038006))) (q (q (w 0x2fc03d808a800f 0x109c1bf87a10efe 0xd142e382e503f2 0x1400180070202) (w 0x8e42c340078ba2 0x1c2e88005002a 0x140348002800b 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1481 85),(R (R Z2856 u117 117) u120 120),(R u1 Z5 1)⟩,⟨Z463,Z1811,Z3246,Z463⟩,⟨Z678,(R (R Z2138 u44 44) u58 58),Z3619,Z678⟩,⟨(R u85 Z1107 85),Z2390,Z3931,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1516 32),(R u121 Z3026 121),(R u65 Z65 65)⟩,⟨Z491,(R u37 Z1908 37),Z3317,Z491⟩,⟨Z897,(R Z2219 u108 108),Z3696,Z897⟩,⟨(R u32 Z1190 32),(R (R Z2456 u44 44) u64 64),(R (R Z4030 u56 56) u120 120),(R u32 Z1190 32)⟩⟩,⟨⟨Z146,(R u32 Z1557 32),(R u57 Z3112 57),Z146⟩,⟨(R u15 Z513 15),(R u37 Z1972 37),Z3417,(R u15 Z513 15)⟩,⟨Z969,Z2335,Z3763,Z969⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2589 u116 116) u122 122),Z4124,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1752 100),Z3198,(R Z270 u5 5)⟩,⟨(R (R Z586 u16 16) u28 28),(R Z2061 u120 120),Z3521,(R (R Z586 u16 16) u28 28)⟩,⟨(R u21 Z1046 21),Z2366,Z3868,(R u21 Z1046 21)⟩,⟨(R u91 Z1384 91),Z2770,(R (R Z4150 u56 56) u120 120),(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1490 85),(R u57 Z2928 57),(R u65 Z25 65)⟩,⟨Z471,(R (R u100 Z1866 100) u108 108),Z3259,Z471⟩,⟨Z723,(R (R Z2164 u108 108) u122 122),Z3639,Z723⟩,⟨(R u85 Z1112 85),(R u15 Z2400 15),Z3937,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1532,(R u121 Z3036 121),(R u65 Z71 65)⟩,⟨Z497,(R u101 Z1932 101),Z3323,Z497⟩,⟨Z921,(R u37 Z2278 37),Z3713,Z921⟩,⟨Z1214,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4041,Z1214⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1592 91),(R u121 Z3137 121),(R Z164 u36 36)⟩,⟨Z521,(R u101 Z1995 101),Z3439,Z521⟩,⟨(R u91 Z980 91),Z2343,Z3817,(R u91 Z980 91)⟩,⟨Z1325,(R u52 Z2600 52),Z4130,Z1325⟩⟩,⟨⟨(R u1 Z408 1),(R Z1763 u97 97),(R Z3206 u122 122),(R u1 Z408 1)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u57 Z2074 57),Z3546,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),Z2372,Z3878,(R u85 Z1066 85)⟩,⟨(R u91 Z1391 91),Z2797,(R (R Z4162 u56 56) u120 120),(R u91 Z1391 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1501 32),(R u121 Z2938 121),(R u1 Z37 1)⟩,⟨Z475,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3291,Z475⟩,⟨(R (R u15 Z748 15) u16 16),(R (R Z2169 u108 108) u122 122),Z3661,(R (R u15 Z748 15) u16 16)⟩,⟨(R u21 Z1145 21),Z2411,Z3951,(R u21 Z1145 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1544,(R u121 (R u91 Z3040 91) 121),(R u1 Z103 1)⟩,⟨Z501,(R u101 Z1937 101),Z3331,Z501⟩,⟨Z925,(R u101 Z2310 101),Z3722,Z925⟩,⟨(R u57 Z1245 57),(R Z2487 u108 108),Z4114,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z3155 u117 117),(R u100 Z177 100)⟩,⟨(R u91 Z546 91),Z2011,Z3460,(R u91 Z546 91)⟩,⟨(R u52 Z1008 52),Z2351,Z3854,(R u52 Z1008 52)⟩,⟨(R Z1338 u122 122),(R Z2642 u116 116),(R (R Z4137 u56 56) u120 120),(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1788 u33 33) u36 36),Z3211,(R u65 Z440 65)⟩,⟨(R Z614 u108 108),(R u121 Z2096 121),Z3569,(R Z614 u108 108)⟩,⟨(R u21 Z1079 21),Z2376,Z3883,(R u21 Z1079 21)⟩,⟨(R u91 Z1423 91),Z2823,Z4166,(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1512 32),(R u121 Z2942 121),(R u1 Z44 1)⟩,⟨Z484,(R u101 Z1895 101),(R (R Z3312 u96 96) u120 120),Z484⟩,⟨Z818,(R (R Z2194 u44 44) u59 59),Z3668,Z818⟩,⟨(R u85 Z1168 85),Z2425,Z3959,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1548 u96 96),(R (R (R Z3099 u108 108) u116 116) u122 122),(R u65 Z128 65)⟩,⟨Z505,(R u37 Z1960 37),Z3341,Z505⟩,⟨(R Z930 u81 81),Z2325,Z3756,(R Z930 u81 81)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u52 Z2557 52),(R (R Z4120 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1734 u33 33) u36 36),(R (R Z3180 u58 58) u64 64),(R u100 Z182 100)⟩,⟨(R u91 Z558 91),(R u100 Z2042 100),Z3491,(R u91 Z558 91)⟩,⟨(R Z1038 u116 116),Z2358,Z3861,(R Z1038 u116 116)⟩,⟨(R u91 Z1372 91),(R u52 Z2651 52),(R (R Z4144 u56 56) u120 120),(R u91 Z1372 91)⟩⟩,⟨⟨Z455,(R u100 Z1799 100),(R (R Z3236 u59 59) u64 64),Z455⟩,⟨(R Z643 u5 5),(R u121 Z2109 121),Z3614,(R Z643 u5 5)⟩,⟨(R u21 Z1085 21),Z2385,Z3916,(R u21 Z1085 21)⟩,⟨(R u91 Z1430 91),Z2850,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1482 85),(R u57 Z2924 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z465,(R Z1817 u97 97),Z3252,Z465⟩,⟨(R Z694 u16 16),(R (R Z2140 u44 44) u58 58),Z3620,(R Z694 u16 16)⟩,⟨(R u85 Z1108 85),(R u15 Z2392 15),Z3932,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1518,(R u121 Z3027 121),(R u65 Z67 65)⟩,⟨Z492,(R u37 Z1909 37),Z3318,Z492⟩,⟨Z898,(R Z2220 u108 108),Z3707,Z898⟩,⟨(R u32 Z1193 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4033,(R u32 Z1193 32)⟩⟩,⟨⟨Z149,(R u32 (R u15 Z1561 15) 32),(R u57 Z3117 57),Z149⟩,⟨Z516,(R u101 Z1985 101),Z3432,Z516⟩,⟨(R u91 Z970 91),Z2340,Z3764,(R u91 Z970 91)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2591 u116 116) u122 122),Z4125,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z365,(R u100 Z1753 100),Z3199,Z365⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2064,Z3522,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2367,Z3874,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 Z1388 91),Z2771,Z4151,(R u91 Z1388 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1493 85),(R u121 Z2935 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z472,(R (R u100 Z1867 100) u116 116),Z3260,Z472⟩,⟨(R u15 Z736 15),(R (R Z2166 u108 108) u122 122),Z3641,(R u15 Z736 15)⟩,⟨(R u21 Z1131 21),(R u15 Z2401 15),Z3939,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1533,(R u121 Z3037 121),(R u1 Z90 1)⟩,⟨Z498,(R u101 Z1933 101),Z3325,Z498⟩,⟨Z922,(R u37 Z2287 37),Z3715,Z922⟩,⟨(R (R Z1232 u96 96) u120 120),Z2464,(R (R Z4046 u56 56) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z172,(R u91 Z1597 91),(R u121 Z3138 121),Z172⟩,⟨(R u15 Z530 15),(R u101 Z1996 101),Z3446,(R u15 Z530 15)⟩,⟨(R u91 Z982 91),Z2345,Z3820,(R u91 Z982 91)⟩,⟨Z1328,Z2636,Z4131,Z1328⟩⟩,⟨⟨(R u1 Z421 1),Z1765,(R Z3207 u122 122),(R u1 Z421 1)⟩,⟨Z592,(R u57 Z2076 57),Z3563,Z592⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2373,Z3880,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1392 91),(R (R Z2802 u117 117) u120 120),(R (R Z4163 u56 56) u120 120),(R u91 Z1392 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1504 32),(R u121 Z2939 121),(R u1 Z38 1)⟩,⟨Z476,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3293,Z476⟩,⟨(R (R u15 Z749 15) u16 16),Z2170,Z3663,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1157 85),Z2413,Z3952,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1545,(R u121 (R u91 Z3041 91) 121),(R u65 Z116 65)⟩,⟨Z502,(R u101 Z1939 101),Z3333,Z502⟩,⟨Z927,(R u101 Z2313 101),Z3724,Z927⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 Z2516 121),Z4115,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z178,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3158,Z178⟩,⟨Z547,Z2020,Z3467,Z547⟩,⟨Z1017,Z2353,Z3858,Z1017⟩,⟨(R Z1339 u122 122),(R Z2644 u116 116),Z4138,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R u100 Z1796 100),(R (R Z3232 u59 59) u64 64),(R u65 Z441 65)⟩,⟨(R Z615 u108 108),(R u121 Z2100 121),Z3570,(R Z615 u108 108)⟩,⟨(R u21 Z1080 21),Z2379,Z3885,(R u21 Z1080 21)⟩,⟨(R u91 Z1424 91),Z2824,Z4167,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1513 32),(R u121 Z2943 121),(R u1 Z45 1)⟩,⟨Z486,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3314 u96 96) u120 120),Z486⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2195 u44 44) u59 59),Z3670,(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1170 85),(R Z2430 u79 79),Z3960,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1550 u96 96),(R (R (R Z3102 u108 108) u116 116) u122 122),(R u65 Z129 65)⟩,⟨Z506,(R u37 Z1961 37),Z3351,Z506⟩,⟨(R Z932 u81 81),Z2329,Z3758,(R Z932 u81 81)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2566 u58 58),Z4121,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1735 u33 33) u36 36),(R (R Z3181 u58 58) u64 64),(R u100 Z183 100)⟩,⟨(R Z560 u79 79),(R u100 Z2048 100),Z3495,(R Z560 u79 79)⟩,⟨(R Z1039 u116 116),Z2361,Z3863,(R Z1039 u116 116)⟩,⟨(R u91 Z1373 91),(R u52 Z2656 52),Z4145,(R u91 Z1373 91)⟩⟩,⟨⟨Z459,(R u100 Z1800 100),Z3239,Z459⟩,⟨Z650,(R Z2112 u97 97),Z3615,Z650⟩,⟨(R u85 Z1103 85),Z2387,Z3918,(R u85 Z1103 85)⟩,⟨Z1434,Z2851,Z1434,Z1434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),(R u57 Z2925 57),(R u65 Z19 65)⟩,⟨Z469,(R u100 Z1845 100),Z3257,Z469⟩,⟨(R Z697 u16 16),(R (R Z2141 u44 44) u58 58),Z3632,(R Z697 u16 16)⟩,⟨(R u85 Z1109 85),(R u15 Z2395 15),Z3933,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1519,(R u121 Z3028 121),(R u65 Z69 65)⟩,⟨Z495,(R u37 Z1910 37),Z3321,Z495⟩,⟨(R Z906 u17 17),(R Z2221 u108 108),Z3708,(R Z906 u17 17)⟩,⟨(R u32 Z1199 32),(R (R Z2459 u16 16) u64 64),Z4039,(R u32 Z1199 32)⟩⟩,⟨⟨Z155,(R u32 Z1562 32),(R u57 Z3118 57),Z155⟩,⟨(R u15 Z517 15),(R u101 Z1986 101),Z3433,(R u15 Z517 15)⟩,⟨(R u91 Z971 91),Z2341,Z3776,(R u91 Z971 91)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),Z4126,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z399,(R u100 Z1754 100),Z3204,Z399⟩,⟨(R (R Z589 u28 28) u44 44),(R u57 Z2067 57),Z3524,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),Z2368,Z3875,(R u85 Z1060 85)⟩,⟨(R u91 Z1389 91),(R (R Z2776 u53 53) u56 56),Z4152,(R u91 Z1389 91)⟩⟩⟩,⟨⟨⟨Z35,Z1496,(R u121 Z2936 121),Z35⟩,⟨Z473,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3262,Z473⟩,⟨(R u15 Z740 15),(R (R Z2167 u108 108) u122 122),Z3645,(R u15 Z740 15)⟩,⟨(R u21 Z1133 21),(R u15 Z2402 15),Z3944,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1536,(R u121 (R u91 Z3038 91) 121),(R u1 Z92 1)⟩,⟨Z499,(R u101 Z1934 101),Z3327,Z499⟩,⟨Z923,(R u37 Z2291 37),Z3716,Z923⟩,⟨Z1235,(R Z2482 u108 108),Z4047,Z1235⟩⟩,⟨⟨Z175,(R (R Z1603 u79 79) u96 96),(R u121 Z3143 121),Z175⟩,⟨(R u91 Z541 91),(R u101 Z1998 101),Z3449,(R u91 Z541 91)⟩,⟨(R Z985 u81 81),Z2347,Z3823,(R Z985 u81 81)⟩,⟨(R Z1336 u122 122),Z2639,Z4132,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z1782,(R Z3209 u122 122),(R u65 Z434 65)⟩,⟨Z603,(R u57 Z2080 57),Z3564,Z603⟩,⟨(R u21 Z1077 21),Z2374,Z3881,(R u21 Z1077 21)⟩,⟨(R u91 Z1393 91),(R (R Z2803 u117 117) u120 120),(R (R Z4164 u56 56) u120 120),(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1507,(R u121 Z2940 121),(R u1 Z39 1)⟩,⟨Z478,(R u101 Z1889 101),Z3296,Z478⟩,⟨Z814,(R (R Z2191 u44 44) u59 59),Z3665,Z814⟩,⟨(R u85 Z1159 85),Z2414,(R (R Z3957 u56 56) u120 120),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1546,Z3052,(R u65 Z117 65)⟩,⟨Z503,(R u101 Z1941 101),Z3337,Z503⟩,⟨Z928,(R u101 Z2316 101),Z3742,Z928⟩,⟨(R u121 Z1268 121),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4116,(R u121 Z1268 121)⟩⟩,⟨⟨(R u100 Z180 100),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3178,(R u100 Z180 100)⟩,⟨(R u91 Z548 91),Z2026,Z3488,(R u91 Z548 91)⟩,⟨Z1036,Z2354,Z3859,Z1036⟩,⟨(R Z1340 u122 122),(R Z2645 u116 116),Z4139,(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R u100 Z1797 100),(R (R Z3233 u59 59) u64 64),(R u65 Z447 65)⟩,⟨(R Z616 u108 108),(R u121 Z2102 121),Z3602,(R Z616 u108 108)⟩,⟨(R u21 Z1081 21),Z2382,Z3886,(R u21 Z1081 21)⟩,⟨(R u91 Z1428 91),(R (R Z2829 u53 53) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1514 32),(R u121 Z2944 121),(R u65 Z63 65)⟩,⟨Z488,(R u37 Z1906 37),(R (R Z3315 u96 96) u120 120),Z488⟩,⟨Z883,(R Z2217 u108 108),Z3689,Z883⟩,⟨Z1182,(R Z2432 u79 79),Z4017,Z1182⟩⟩,⟨⟨(R u65 Z130 65),Z1553,(R u57 Z3106 57),(R u65 Z130 65)⟩,⟨Z510,(R u37 Z1962 37),Z3372,Z510⟩,⟨(R Z934 u81 81),Z2330,Z3759,(R Z934 u81 81)⟩,⟨Z1288,Z2574,Z4122,Z1288⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1749 100),(R (R Z3184 u58 58) u64 64),(R u100 Z187 100)⟩,⟨Z565,(R u100 Z2050 100),Z3517,Z565⟩,⟨(R Z1040 u116 116),Z2362,Z3864,(R Z1040 u116 116)⟩,⟨(R u91 Z1375 91),(R u52 Z2662 52),Z4146,(R u91 Z1375 91)⟩⟩,⟨⟨Z460,(R u100 Z1801 100),Z3242,Z460⟩,⟨Z651,Z2117,Z3616,Z651⟩,⟨(R u85 Z1104 85),Z2388,Z3923,(R u85 Z1104 85)⟩,⟨Z1436,(R (R Z2853 u117 117) u120 120),Z1436,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1488 85),(R u57 Z2926 57),(R u65 Z21 65)⟩,⟨Z470,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3258,Z470⟩,⟨Z719,(R (R Z2143 u44 44) u58 58),Z3635,Z719⟩,⟨(R u85 Z1111 85),(R u15 Z2398 15),(R (R Z3936 u56 56) u120 120),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1525,(R u121 (R u91 Z3029 91) 121),(R u65 Z70 65)⟩,⟨Z496,(R u37 Z1913 37),Z3322,Z496⟩,⟨Z920,Z2222,Z3710,Z920⟩,⟨(R Z1205 u56 56),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4040,(R Z1205 u56 56)⟩⟩,⟨⟨Z158,(R u32 (R u15 Z1563 15) 32),(R u121 Z3132 121),Z158⟩,⟨(R u15 Z519 15),(R u101 Z1987 101),Z3437,(R u15 Z519 15)⟩,⟨Z972,Z2342,Z3810,Z972⟩,⟨Z1322,Z2594,(R (R Z4129 u56 56) u120 120),Z1322⟩⟩,⟨⟨Z403,Z1758,(R Z3205 u122 122),Z403⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u57 Z2070 57),Z3525,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),Z2369,Z3876,(R u85 Z1062 85)⟩,⟨(R u91 Z1390 91),Z2796,Z4153,(R u91 Z1390 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1500,(R u121 Z2937 121),(R u1 Z36 1)⟩,⟨Z474,(R (R (R u100 Z1869 100) u108 108) u116 116),Z3263,Z474⟩,⟨(R (R u15 Z747 15) u16 16),(R Z2168 u122 122),Z3651,(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1144 21),Z2409,Z3950,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1543,(R u121 Z3039 121),(R u1 Z99 1)⟩,⟨Z500,(R u101 Z1936 101),Z3328,Z500⟩,⟨Z924,(R u101 Z2304 101),Z3719,Z924⟩,⟨(R u57 Z1242 57),(R Z2483 u108 108),Z4048,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z176 100),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z3144 121),(R u100 Z176 100)⟩,⟨Z542,(R u101 Z2000 101),Z3456,Z542⟩,⟨Z989,Z2348,Z3825,Z989⟩,⟨(R Z1337 u122 122),(R Z2641 u116 116),Z4134,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z1785,(R Z3210 u122 122),(R u65 Z437 65)⟩,⟨(R Z613 u108 108),(R u121 Z2093 121),Z3566,(R Z613 u108 108)⟩,⟨(R u21 Z1078 21),Z2375,Z3882,(R u21 Z1078 21)⟩,⟨(R u91 Z1422 91),Z2806,Z4165,(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1511 32),(R u121 Z2941 121),(R u1 Z43 1)⟩,⟨Z479,(R u101 Z1891 101),Z3302,Z479⟩,⟨Z816,(R (R Z2193 u44 44) u59 59),Z3666,Z816⟩,⟨(R u85 Z1166 85),Z2420,Z3958,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1547 u96 96),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z118 65)⟩,⟨Z504,(R u37 Z1959 37),Z3339,Z504⟩,⟨Z929,(R u101 Z2320 101),Z3746,Z929⟩,⟨(R u121 Z1271 121),Z2541,Z4117,(R u121 Z1271 121)⟩⟩,⟨⟨Z181,Z1712,(R (R Z3179 u58 58) u64 64),Z181⟩,⟨(R u91 Z554 91),(R (R Z2034 u36 36) u56 56),Z3489,(R u91 Z554 91)⟩,⟨(R Z1037 u116 116),Z2356,Z3860,(R Z1037 u116 116)⟩,⟨(R u91 Z1369 91),(R u52 Z2649 52),Z4140,(R u91 Z1369 91)⟩⟩,⟨⟨(R u65 Z450 65),(R u100 Z1798 100),(R (R Z3234 u59 59) u64 64),(R u65 Z450 65)⟩,⟨(R Z617 u108 108),(R u121 Z2106 121),Z3613,(R Z617 u108 108)⟩,⟨(R u21 Z1083 21),Z2383,(R (R Z3914 u56 56) u120 120),(R u21 Z1083 21)⟩,⟨(R u91 Z1429 91),Z2849,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1515 32),(R (R u121 Z2945 121) u122 122),(R u65 Z64 65)⟩,⟨Z489,(R u37 Z1907 37),(R (R Z3316 u96 96) u120 120),Z489⟩,⟨Z894,(R Z2218 u108 108),Z3694,Z894⟩,⟨(R u32 Z1187 32),Z2435,Z4024,(R u32 Z1187 32)⟩⟩,⟨⟨Z141,(R u32 (R u15 Z1556 15) 32),(R u57 Z3111 57),Z141⟩,⟨Z512,(R u37 Z1969 37),Z3380,Z512⟩,⟨(R u91 Z967 91),Z2332,Z3762,(R u91 Z967 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2588 u116 116) u122 122),Z4123,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z188,(R u100 Z1750 100),Z3187,Z188⟩,⟨Z567,(R u100 Z2055 100),Z3519,Z567⟩,⟨(R Z1041 u116 116),Z2365,Z3866,(R Z1041 u116 116)⟩,⟨(R u91 Z1381 91),Z2753,Z4147,(R u91 Z1381 91)⟩⟩,⟨⟨Z462,Z1808,Z3245,Z462⟩,⟨Z671,Z2135,Z3618,Z671⟩,⟨(R u85 Z1106 85),(R u15 Z2389 15),Z3930,(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),(R (R Z2855 u117 117) u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
