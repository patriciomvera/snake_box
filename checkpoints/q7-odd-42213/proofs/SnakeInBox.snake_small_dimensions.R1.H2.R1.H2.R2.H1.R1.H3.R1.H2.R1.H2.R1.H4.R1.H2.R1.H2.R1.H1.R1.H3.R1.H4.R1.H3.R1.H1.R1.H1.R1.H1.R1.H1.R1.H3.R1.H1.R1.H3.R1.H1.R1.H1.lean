import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2695898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 55528894275589) (lf 14832738445) (lf 66528037642281)) (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 121510599237781) (lf 141303419363537)) (node (lf 117108257235091) (lf 3691421747) (lf 68725987057741) (lf 1139548160517701820)) (node (lf 1270064574820999186) (lf 4228341815) (lf 141302345441441) (lf 3260715))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 16040730831) (lf 68727060930661)) (node (node (lf 44532435656713) (lf 136354743648356) (lf 44532435656713) (lf 44532435656713)) (lf 15906349229) (lf 119311441748167) (lf 1007667)) (node (lf 7822230220957683957892) (lf 3557179412) (lf 121510733455517) (lf 3162371)) (node (lf 8117288054694580748428) (lf 393248) (lf 55531981545509) (lf 3227975))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 12396716465226540220432) (lf 139104396091565)) (node (lf 5570224147) (lf 16040468655) (lf 136904298930389) (lf 17181909208)) (node (lf 12282175639) (lf 34088551759894) (lf 6510338139) (lf 3227925)) (node (lf 999903581619536014) (lf 1468220762757849094) (lf 1062975421309026468) (lf 3244381))) (node (node (node (lf 9739988966106397196292) (lf 126456051843126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 468396903785332744) (lf 14430150867) (lf 132507192058063)) (node (lf 46732801122323) (lf 3288702993) (lf 16846135515) (lf 8389607532)) (node (lf 144128933447761928) (lf 12819325107) (lf 53332690051153) (lf 3277089)) (node (lf 10805780625) (lf 1679437) (lf 131407143297191) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 5436465223) (lf 136905372803303)) (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 3288703013) (lf 990910679573217428) (lf 132507057856721)) (node (lf 86321931657349) (lf 3691405331) (lf 51132995575837) (lf 7449862207)) (node (lf 14698127515) (lf 516143) (lf 9445746397716005126304) (lf 3162419))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 13893165199) (lf 68727060930605)) (node (node (lf 114910844559503) (lf 136355548954736) (lf 114910844559503) (lf 114910844559503)) (lf 3288719399) (lf 122609976533143) (lf 67076786634802)) (node (lf 30238247673863) (lf 103366241173668) (lf 123709890928797) (lf 3227907)) (node (lf 8117414157133615890572) (lf 1459212463857246212) (lf 486445941139456068) (lf 3195211))) (node (node (node (lf 11208351879) (lf 131952670539816) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 132506252353741) (lf 130307497500845)) (node (lf 14161191059) (lf 12819226767) (lf 1117015867454570708) (lf 1024123)) (node (lf 118209782161559) (lf 104465887019174) (lf 6376087639) (lf 3211543)) (node (lf 2214830105) (lf 127007486173319) (lf 61029942616103) (lf 3211615))) (node (node (node (lf 92918464454791) (lf 1736788) (lf 92918464454791) (lf 92918464454791)) (lf 128104447402121) (lf 14430134419) (lf 131957436039342)) (node (lf 29138736029701) (lf 7583703057) (lf 16846119067) (lf 141304224768237)) (node (lf 17593863929864) (lf 16845856923) (lf 53332622934048) (lf 3227941)) (node (lf 123705863938201) (lf 6241755205) (lf 1071984270166769830) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 7449731143) (lf 132506789388457)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 1761367) (lf 9445818464107210014928)) (node (lf 117108257235077) (lf 12550840499) (lf 105181121531399715726983196) (lf 7382745150)) (node (lf 51129505521685) (lf 12819292335) (lf 6913040483) (lf 3350935))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1712209) (lf 13429788193594314358860)) (node (lf 7674638256168252850316) (lf 3154436111) (lf 999917878962077846) (lf 1859795)) (node (lf 47832446984199) (lf 103366241058964) (lf 139103053717709) (lf 3318163)) (node (lf 14966841505) (lf 125907840311429) (lf 486445941139210276) (lf 3342667))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 1080987069898670284) (lf 1957999)) (node (lf 14161240211) (lf 1450033) (lf 1117015867454554264) (lf 1007675)) (node (lf 12282159239) (lf 855784546461073558) (lf 15101321435) (lf 3326231)) (node (lf 2214797329) (lf 647245) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 92919001325701) (lf 1884262) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 51132995510293) (lf 62129856716849)) (node (lf 46731190509573) (lf 132503030849681) (lf 68725987057755) (lf 139105067180221)) (node (lf 119307280490633) (lf 139100906021021) (lf 123710025212065) (lf 3162407)) (node (lf 1351717) (lf 14027432133) (lf 66527500755045) (lf 85771570872336)))) (node (node (node (node (lf 4630618117) (lf 126454038577176) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 7449731087) (lf 1117020816129425576)) (node (node (lf 13892706439) (lf 136354475212896) (lf 13892706439) (lf 13892706439)) (lf 12684992677) (lf 51682885648454) (lf 9445818464106941382832)) (node (lf 117110136348821) (lf 837769598330101906) (lf 123709890978005) (lf 141303956250849)) (node (lf 103914654638229) (lf 507952) (lf 1876069) (lf 3293509))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 10847144912193109417990) (lf 53331750395921) (lf 139104396091621)) (node (lf 1543675923) (lf 4058562945784431820814) (lf 119311441764505) (lf 2039929)) (node (lf 10268893331) (lf 34638307581975) (lf 8265136760400524181660) (lf 3211529)) (node (lf 14966841487) (lf 125358554259588) (lf 130307497435301) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 116560447045686) (lf 22541666164743) (lf 22541666164743)) (lf 22542605918217) (lf 6107603027) (lf 7584210991)) (node (lf 29138736029715) (lf 7583703087) (lf 6376087635) (lf 138555311210682)) (node (lf 1253401) (lf 549473243359494170) (lf 14967070935) (lf 3326235)) (node (lf 10625756950164750401552) (lf 1695949) (lf 495453140528185382) (lf 3195245))) (node (node (node (lf 756688309946753158) (lf 117661971955796) (lf 756688309946753158) (lf 756688309946753158)) (lf 385069) (lf 50583239688212) (lf 508966138500743216)) (node (lf 83418980732527781374738436) (lf 132503030800529) (lf 68725718605853) (lf 139104127525053)) (node (lf 972861642219094152) (lf 139100905906333) (lf 123709890961617) (lf 3326247)) (node (lf 55528894308389) (lf 14832738501) (lf 66527500754985) (lf 1179664))))) (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (lf 10773132750418941878276) (lf 15906480269) (lf 132506789404901)) (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 119311307415701) (lf 141303419363505)) (node (lf 99516339626131) (lf 3959857203) (lf 53332555702301) (lf 1153060608667254972)) (node (lf 1270064576834273307) (lf 516155) (lf 9445746397716005191888) (lf 3309867))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 14027448463) (lf 62129722662989)) (node (node (lf 2951695233922430500872) (lf 138553766936676) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 15906218125) (lf 119311441748119) (lf 811091)) (node (lf 1237015) (lf 29140413874196) (lf 139103053766813) (lf 3187075)) (node (lf 8117414157133615939732) (lf 1613893) (lf 59930430971973) (lf 3293511))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 132506252353743) (lf 132507057627309)) (node (lf 3025491222364862709779) (lf 12819226791) (lf 123709622493337) (lf 16712007896)) (node (lf 14429659287) (lf 105015642841255) (lf 53332690001999) (lf 3277077)) (node (lf 999903581216882830) (lf 1468229558850871302) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 9740061023700435124228) (lf 131953610063926) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 468400752277372936) (lf 14698586323) (lf 132507192058031)) (node (lf 15944596496389) (lf 7583703085) (lf 16846151899) (lf 8389607516)) (node (lf 17593863946260) (lf 12819325083) (lf 53332690051105) (lf 3326241)) (node (lf 15100813465) (lf 5436448837) (lf 1071984270166999238) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 6376005711) (lf 132506789404841)) (node (node (lf 918828891648401540) (lf 126458199326806) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 972894631594852500) (lf 132507057856689)) (node (lf 99516339658901) (lf 3959840787) (lf 68725718556701) (lf 8188182622)) (node (lf 120407060603027) (lf 4228341815) (lf 9445746397715736690848) (lf 3227955))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 16040845519) (lf 62129722466349)) (node (node (lf 6493974569610265067656) (lf 138554572243056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228259887) (lf 999917878962176198) (lf 2056419)) (node (lf 47830433718279) (lf 103366241173652) (lf 139103322218701) (lf 3252619)) (node (lf 10805797015) (lf 1459221259950268420) (lf 486445941139456036) (lf 3244363))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 123709085556881) (lf 139104127393965)) (node (lf 12013723795) (lf 16040583343) (lf 1008925627905638552) (lf 8389615707)) (node (lf 12282159251) (lf 104465887019158) (lf 6376054863) (lf 3227927)) (node (lf 53328528777241) (lf 127008023044231) (lf 57731273252903) (lf 3244383))) (node (node (node (lf 92919001325703) (lf 1753174) (lf 92919001325703) (lf 92919001325703)) (lf 128104447385737) (lf 14698569875) (lf 131407076245678)) (node (lf 46730922074117) (lf 91882494582086001678942224) (lf 9224371956933029675162) (lf 141304224768221)) (node (lf 88520954929289) (lf 9224227824150620029082) (lf 53332622835744) (lf 3260709)) (node (lf 123705863938193) (lf 7315497029) (lf 1071983720075411622) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 5302181903) (lf 136904835899561)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 12685025453) (lf 52232641470535) (lf 9445818464107210014896)) (node (lf 117110136316053) (lf 12148170899) (lf 105181121531399715726917660) (lf 141304224751857)) (node (lf 103914386186389) (lf 105015844192430) (lf 194620404039779) (lf 3178821))) (node (node (node (lf 13221798021) (lf 131951865233436) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 62128917192783) (lf 13429734148748914294828)) (node (lf 7674638256168252850312) (lf 7449468967) (lf 999917328870719638) (lf 1859763)) (node (lf 10256632912558071889926) (lf 1499191) (lf 121510330736797) (lf 3326211)) (node (lf 10403111055) (lf 125908377182341) (lf 130307766132933) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 126455917625396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981531652230) (lf 1080978823360118928) (lf 7584211047)) (node (lf 7748434236364146507923) (lf 3288719401) (lf 6376104027) (lf 16980599003)) (node (lf 14429642887) (lf 4228341811) (lf 123710025162959) (lf 3195163)) (node (lf 53328528744465) (lf 745549) (lf 495453140528414790) (lf 3228003))) (node (node (node (lf 92919001391241) (lf 1966192) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 50583239802948) (lf 508967238281003088)) (node (lf 46732801187861) (lf 97318390276241) (lf 53332555816989) (lf 141304224653533)) (node (lf 720660063086346376) (lf 103915996946589) (lf 141302345490649) (lf 3211559)) (node (lf 29140078370853) (lf 14832771277) (lf 57731273498665) (lf 92368640737296)))) (node (node (node (node (lf 2483200005) (lf 131951596797976) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 4058707078566841466894) (lf 1117024664621465768)) (node (node (lf 13892968591) (lf 138553498501216) (lf 13892968591) (lf 13892968591)) (lf 11611185293) (lf 51682885648406) (lf 9445818463007429755056)) (node (lf 117110136283269) (lf 1482805) (lf 139103322218715) (lf 141304157634800)) (node (lf 121508719763613) (lf 507936) (lf 57731139264581) (lf 3342661))) (node (node (node (lf 4764803079) (lf 100066832859176) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 62127843418129) (lf 132507057823949)) (node (lf 3422724115) (lf 11879702695) (lf 136904298930391) (lf 141303956185305)) (node (lf 100615582834835) (lf 34088551858214) (lf 9298167940976811344028) (lf 3293449)) (node (lf 855771900466610318) (lf 1630279) (lf 1062977070778040516) (lf 3342673))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 57727112241189) (lf 5704933395) (lf 7449927759)) (node (lf 46730922074131) (lf 3288703017) (lf 8255168603) (lf 2072701)) (node (lf 18143619768341) (lf 12819341499) (lf 14967038159) (lf 3178785)) (node (lf 10805813401) (lf 1794253) (lf 131407277777063) (lf 3309933))) (node (node (node (lf 756688309946753156) (lf 123159530176596) (lf 756688309946753156) (lf 756688309946753156)) (lf 483373) (lf 119311307530437) (lf 141303419363565)) (node (lf 83418980840616371454885892) (lf 797232803100295312) (lf 53332555767885) (lf 1153060609606910172)) (node (lf 972865490711134344) (lf 851282596235411612) (lf 141302345474265) (lf 3162411)) (node (lf 55528088969221) (lf 15906480325) (lf 66528037642341) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 10773348923201055662084) (lf 8707854109071898083468) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 138552693194836) (lf 112711552868493) (lf 112711552868493)) (lf 12483674284) (lf 121510330671253) (lf 132507191877809)) (node (lf 117108525670547) (lf 3557187603) (lf 68725987057693) (lf 8255299647)) (node (lf 10537361555) (lf 4228309039) (lf 8302034753247350751392) (lf 3326251))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 14966972615) (lf 62129722662957)) (node (node (lf 88520417992841) (lf 131956831289446) (lf 88520417992841) (lf 88520417992841)) (lf 8707709976289488437388) (lf 122610110881991) (lf 811059)) (node (lf 30238247673875) (lf 3557064724) (lf 123709890928845) (lf 3195139)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 57731139018789) (lf 3342663))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 123709085573265) (lf 139104127590605)) (node (lf 10134659219) (lf 11745419407) (lf 136903762026649) (lf 140754200363224)) (node (lf 100615582834823) (lf 100617327796375) (lf 6510338135) (lf 3293461)) (node (lf 1318945) (lf 127008023109831) (lf 1892455) (lf 3293533))) (node (node (node (lf 9740061028098481635332) (lf 136351656640566) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 468400752277356552) (lf 14295916691) (lf 132507191861423)) (node (lf 29139004497941) (lf 3288670225) (lf 14967070875) (lf 68727664902236)) (node (lf 13745371906056) (lf 16845889723) (lf 53332689952801) (lf 3178789)) (node (lf 15100813457) (lf 6241787981) (lf 1071984270166999206) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 7449747535) (lf 136904835915945)) (node (node (lf 918828892453707908) (lf 131955757547606) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 990909030104334484) (lf 141303419347121)) (node (lf 117108525703317) (lf 11289668611578937106450) (lf 68725718491165) (lf 8188182590)) (node (lf 981886983818403986) (lf 4228309039) (lf 9445746396616225063072) (lf 3309875))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 16040714383) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449485359) (lf 999917878962176150) (lf 2056403)) (node (lf 47832447000599) (lf 99517749035156) (lf 123709890863261) (lf 3260675)) (node (lf 12819112091) (lf 125908377247941) (lf 468429893160960036) (lf 3260747))) (node (node (node (lf 11208417415) (lf 1474612) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 132505178579089) (lf 1080994217999302828)) (node (lf 14161207443) (lf 16040452239) (lf 1117012018962530456) (lf 8389615675)) (node (lf 14429642899) (lf 100617260679318) (lf 12913153249393756520526) (lf 3277079)) (node (lf 2214830097) (lf 117661570228358) (lf 61029808365639) (lf 3293535))) (node (node (node (lf 84122371432581) (lf 1835104) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 981902380739747986) (lf 1974385)) (node (lf 46732801155093) (lf 97318524493969) (lf 1810525) (lf 141304224768189)) (node (lf 119307280507017) (lf 103916399665309) (lf 53332488618016) (lf 3309861)) (node (lf 123705863905425) (lf 7315628109) (lf 1908841) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 7449862223) (lf 136905372803241)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 11879686285) (lf 47834326425623) (lf 8892402629997261095088)) (node (lf 99516339626117) (lf 12550856883) (lf 105181121517887267174711324) (lf 141304224751841)) (node (lf 103914386186381) (lf 4228259873) (lf 15504023779) (lf 3195205))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 10846928735012546469894) (lf 53331750412305) (lf 13429788193594314162220)) (node (lf 7674638256168252833928) (lf 4228243471) (lf 123709622509781) (lf 1728691)) (node (lf 10256777027746147745798) (lf 34638307680295) (lf 139103053717661) (lf 3350935)) (node (lf 14966546583) (lf 116561924366468) (lf 130307766132901) (lf 3211601))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 1728595) (lf 62129856897103)) (node (lf 1220629) (lf 26941189333009) (lf 6241869907) (lf 16980598971)) (node (lf 14429905047) (lf 4228341787) (lf 15101321431) (lf 3244315)) (node (lf 6509830169) (lf 745551) (lf 495453140528414758) (lf 3309923))) (node (node (node (lf 756683911430455428) (lf 2031736) (lf 756683911430455428) (lf 756683911430455428)) (lf 1044931881915957384) (lf 50583239802900) (lf 508967238281003056)) (node (lf 46732801122309) (lf 132503030833321) (lf 68725718605909) (lf 141304224653501)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 123710025179297) (lf 3227943)) (node (lf 55528357437477) (lf 15906513101) (lf 66528037642343) (lf 98965710602256)))) (node (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 14027448519) (lf 1117024664621449384)) (node (node (lf 927837190414786694) (lf 126459138850916) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 47834259308566) (lf 1007715)) (node (lf 6641530511650192507012) (lf 29140480991253) (lf 123709890977949) (lf 141304157569248)) (node (lf 121506572181645) (lf 4161142816) (lf 59930162520133) (lf 3162439))) (node (node (node (lf 2617434119) (lf 1376296) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 62128917192721) (lf 132507057823917)) (node (lf 1812127763) (lf 12819243183) (lf 123709622509721) (lf 140754200363224)) (node (lf 118207768879251) (lf 34088551858198) (lf 1826911) (lf 3326217)) (node (lf 999887088542466190) (lf 56630687948871) (lf 1062977070778040484) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 6107619411) (lf 7449927727)) (node (lf 29139004465171) (lf 26941055115281) (lf 4501428942933745877018) (lf 68727732019293)) (node (lf 13745439023113) (lf 12685107355) (lf 1008928926708973774) (lf 3211553)) (node (lf 10805813393) (lf 1794255) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 117112149942421) (lf 132507192107217)) (node (lf 86321931657363) (lf 1080961229026328744) (lf 68725987057749) (lf 1153060609606910140)) (node (lf 972865490711117960) (lf 1135011022429847708) (lf 123709890961569) (lf 3195179)) (node (lf 29140078338053) (lf 13758931085) (lf 62129454227497) (lf 117657408552976))))) (node (node (node (node (node (lf 141838207991812) (lf 85772107743256) (lf 141838207991812) (lf 141838207991812)) (lf 10773348927599370608644) (lf 1695823) (lf 128108608659625)) (node (node (lf 95118293049477) (lf 123159664394326) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 990910679573217476) (lf 141303419347177)) (node (lf 117110136283283) (lf 3959873587) (lf 68725718556749) (lf 8255168575)) (node (lf 12550643867) (lf 516151) (lf 9445746397716005191840) (lf 3211569))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (lf 25841275035655) (lf 16040714439) (lf 68727060930637)) (node (node (lf 97317584773263) (lf 138553901154406) (lf 97317584773263) (lf 97317584773263)) (lf 1433647) (lf 119311441649815) (lf 679987)) (node (lf 47830433718291) (lf 103915996881045) (lf 139103322218709) (lf 3219847)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 132505178595473) (lf 139104127590573)) (node (lf 10403094675) (lf 16040452263) (lf 136904298930329) (lf 2056315)) (node (lf 118207768879239) (lf 105015642742935) (lf 6510338127) (lf 3326229)) (node (lf 18143888220177) (lf 118211393151111) (lf 61029942616135) (lf 3342685))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 92919941079177) (lf 14698602707) (lf 131407143362735)) (node (lf 46731190542357) (lf 7583703081) (lf 14698569883) (lf 8389492828)) (node (lf 17593863946248) (lf 12550824091) (lf 53332622934096) (lf 3195173)) (node (lf 88521223381137) (lf 7315529805) (lf 1044962122311188646) (lf 3342703)))) (node (node (node (node (lf 9798992004) (lf 1245208) (lf 9798992004) (lf 9798992004)) (lf 99517145063557) (lf 6375989319) (lf 136905372803301)) (node (node (lf 9731956871) (lf 136353804124246) (lf 9731956871) (lf 9731956871)) (lf 486415151055273996) (lf 990910679573102740) (lf 132507057660081)) (node (lf 99516071190661) (lf 12282405043) (lf 105180088500219139439820828) (lf 8188051518)) (node (lf 1286173) (lf 12819325111) (lf 1859683) (lf 3326259))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 8781650092566125265038) (lf 68726792429613)) (node (lf 7674638247921714299016) (lf 4228243495) (lf 972895731106496662) (lf 2056371)) (node (lf 47832446984211) (lf 846776247694688404) (lf 139103322218653) (lf 3293443)) (node (lf 14966595735) (lf 117111747289221) (lf 486444291670442020) (lf 3293515))) (node (node (node (lf 13355901063) (lf 116560312827956) (lf 13355901063) (lf 13355901063)) (lf 819750800968704134) (lf 132506252353681) (lf 1135039063399170220)) (node (lf 12013756563) (lf 8781505959783715618958) (lf 1117015867454570648) (lf 1007707)) (node (lf 118209782145171) (lf 104465886920854) (lf 123710025195735) (lf 3293463)) (node (lf 6509830173) (lf 126457663250566) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 1867876) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957412) (lf 1744981) (lf 62129856946225)) (node (lf 29139004465157) (lf 132503030849705) (lf 53332555817045) (lf 139105067180253)) (node (lf 119307817394325) (lf 139100906021045) (lf 123710025212121) (lf 3326245)) (node (lf 1008894837687255184) (lf 6241755149) (lf 62129454243941) (lf 83572547584016)))) (node (node (node (node (lf 4630585349) (lf 125354526933016) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 6375989263) (lf 1080992019110461608)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 15906250925) (lf 52232641372183) (lf 9445818464107209818288)) (node (lf 117108525670533) (lf 12282388627) (lf 105181121531399715324264476) (lf 141304224686305)) (node (lf 121508719730843) (lf 4161142816) (lf 15436906723) (lf 3227973))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (lf 10847144907794660253702) (lf 62128917192781) (lf 13429788191944442740780)) (node (lf 1204243) (lf 7449600047) (lf 136903762043093) (lf 137454121795762)) (node (lf 10256777044238822162438) (lf 30239992635415) (lf 139103053652125) (lf 3178761)) (node (lf 14966841499) (lf 125358017388676) (lf 128108474179749) (lf 3260753))) (node (node (node (lf 13745036271623) (lf 1490998) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 5839167571) (lf 7584211023)) (node (lf 15944596496403) (lf 62125695688745) (lf 8255152219) (lf 16846119099)) (node (lf 118209782145159) (lf 8254906427) (lf 15101321423) (lf 3293467)) (node (lf 6509830161) (lf 181425459019852) (lf 468430992672604198) (lf 3178861))) (node (node (node (lf 756688309476966532) (lf 2064508) (lf 756688309476966532) (lf 756688309476966532)) (lf 1044931881915941000) (lf 46734747664404) (lf 508967238012370992)) (node (lf 83417800140907063963435012) (lf 132503030833297) (lf 51133398294557) (lf 141304224522429)) (node (lf 972865490711134356) (lf 139100905971869) (lf 141302345490593) (lf 3309863)) (node (lf 29139809902597) (lf 14027432077) (lf 62129454243881) (lf 100065222246416)))) (node (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 14966989007) (lf 1941613)) (node (node (lf 26940249612297) (lf 131956697071716) (lf 26940249612297) (lf 26940249612297)) (lf 12684992653) (lf 51682885550102) (lf 1007699)) (node (lf 7822122132367603810436) (lf 3557179428) (lf 139103053766869) (lf 141303889133792)) (node (lf 6936696433977169445004) (lf 4161142816) (lf 59930162520101) (lf 3211591))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 12396644407632502292496) (lf 139104396091597)) (node (lf 3422740499) (lf 11879702671) (lf 136903762043033) (lf 17181909224)) (node (lf 10268893319) (lf 30239925518358) (lf 53332690034775) (lf 3178773)) (node (lf 999903581619568790) (lf 56630687883271) (lf 1044961022799544484) (lf 3195229))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277372964) (lf 5839151123) (lf 13503521126143398363182)) (node (lf 46731190509587) (lf 62125695672361) (lf 14967087323) (lf 68727664902236)) (node (lf 18143619751945) (lf 16845873339) (lf 1843297) (lf 3244321)) (node (lf 15100813469) (lf 14631420108) (lf 127008828350631) (lf 3211631))) (node (node (node (lf 95117487743109) (lf 126458065109076) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 121510599237829) (lf 132507192107185)) (node (lf 99516071190675) (lf 1466419) (lf 53332555767837) (lf 1153060609606779068)) (node (lf 1270046982634954770) (lf 1564735) (lf 141302345474209) (lf 3244331)) (node (lf 55528894341157) (lf 15906611405) (lf 66527500738601) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22be1de85430931 0x22c643085f510c5 0x19c459c06d001d 0x8541b98330916b) (w 0xc3c1a548b7822a 0x45410783309173 0x22f6364870e9177 0x11ca45fc4570935)) (q (w 0x1c3a460c6df0d3e 0x3b419048c38d3e 0x58a463c301118b 0x17400348c981da) (w 0x89419d48cb80b2 0x1dfc102827d071a 0x1ca4391872b0eca 0x1792466c0070e42))) (q (q (w 0x4b40b148cf8d66 0x234e329870c91a3 0x122431c8031076d 0x118c36986fb090e) (w 0x235e350833c91ab 0x15441ef48d98e1e 0x126a46ec55711b7 0x41400748df8d4e)) (q (w 0x238e356848891c3 0xc0419e48e58df6 0x23a622b847491cf 0x3fc475c10f001d) (w 0x23be09f800e91db 0x39419048f18272 0x78c0bd48f38d4e 0x23de2c885d291eb)))) (q (q (q (w 0x23e643a84c510d1 0x131c43648fb901e 0x23fe40788fd90ea 0x1ea2480c1130911) (w 0x130c43449038fda 0x12f4435490590da 0x1554256490790da 0x242e34f870a9213)) (q (w 0x824142490d8932 0x24461c3870e921f 0x224a489c24500a5 0x1fb43a949158be2) (w 0x245e3a481328ea7 0x20a248cc1db0375 0xcea48dc8230226 0x6f2158c2b50562))) (q (q (w 0x100c38042b583b6 0x247e1808322923b 0x2132490c6a10e15 0x249643489238226) (w 0x1d3a493c6390e05 0x1f3c3d747318e62 0x1d3e13e83d70f06 0xd32494c6c110e9)) (q (w 0xc4c195492b8482 0x3a497c107125b 0x10644864931820e 0x1cd43c244138826) (w 0x1184244441984fa 0x24ce120834e8f0b 0x16b249ac24100a5 0xddc37f49378d4a))))) (q (q (q (q (w 0x24ee36a82849273 0x1d2a49ec37f073d 0x434427474b8fd2 0x122248dc91b0216) (w 0x14cc1ef493f8a6a 0x1cd43a849418a42 0xa124a1c1330ea3 0x18fc38149458522)) (q (w 0x21aa4a4c537128f 0x90c2f4494b897e 0x253e1bb832a929b 0x207a4a8c23b069d) (w 0x15dc37f495389fa 0x255e30f870292ab 0x5d24acc45708ed 0x1554258495b83d2))) (q (q (w 0x257e367870e92bb 0x13aa4b0c6b50699 0x14ac2c149638da6 0x259e29183de92cb) (w 0x9f24b4c6a708ed 0x14bc49c47838f06 0x25b61fc83de92d7 0x62c275496f89be)) (q (w 0xbd434d418b88d6 0x230c24d49718c82 0x51c09e800e92e7 0x25de187894e92eb) (w 0x25e60a2813b001d 0xc824bdc3c510d5 0x1414371497d8602 0x26060fc832492ff)))) (q (q (q (w 0x21344c1c11b1261 0x261e2ee86c2930b 0x4444c4c101001d 0x2636173839e9317) (w 0x25bc244498f870e 0x25be256898b0916 0xe7a4c8c6c90dc5 0xe1c19d4993870e)) (q (w 0x265e07e800e932b 0x4240be49998212 0x26761fd864e9337 0x1094272c4e50ab9) (w 0x1ada4cfc1c10376 0x1a9c19046d78dae 0x268e062800e9343 0x121c24484ad0062))) (q (q (w 0x269623084e109c6 0x269e1eb89030fbd 0x26ae1c489a98cbe 0x26b64ca86a11221) (w 0x1fa439449af8a8a 0x26ce003877f1363 0x16ec2df829d0c9d 0xa5c14e8276936b)) (q (w 0xdd414249b78c9e 0xcac4ddc36f1373 0x1c4d887aa937b 0xe2432f49b187ae) (w 0x1b2445e89bf8e16 0x270e00f82609383 0x1c3928727122d 0x245e487832c8e4f)))))) (q (q (q (q (q (w 0xc7a4e2c14b001d 0x1fa43d549c78602 0x272e187832c9393 0x70a4e6c5450931) (w 0x13aa4e7c36706c2 0x16f24e8c1890a46 0x1b5435b49d38c8a 0x275e180833a93ab)) (q (w 0x27661b883790509 0x10124b3c53712cd 0xa14007864b0062 0x6240c380c707be) (w 0x259c4ec81a9034a 0x3c369818a93b7 0x276c041807d07be 0xbc152418b92ce))) (q (q (w 0x1b540638285001e 0x2a438081a9034a 0x62c22883f507ee 0x259c162809d13b2) (w 0x62e0fc85ac8153 0x7040de83630725 0x1cce39a873293b7 0x267239ac31301a5)) (q (w 0x9dc2df82970d1a 0x16a24eec2110b7a 0xa124efc4730d46 0xcb4195838f0532) (w 0x3a4f0c30f1172 0x1c324f1c1150206 0xe8c2dd49e58cbe 0x40c49649e788e6)))) (q (q (q (w 0x27a60fc825e925b 0xc5414249eb8bfa 0x27be08a897693db 0x1b7a4f8c4570931) (w 0xe1c4eb49f38d92 0x27de36986b693eb 0x27e627f80f308e9 0x218a4fdc1d50ad1)) (q (w 0x1b8a4fec85f0c42 0x12dc35e49ff89fa 0x280e0ea839a9403 0x10941e64a0586fe) (w 0x28264d78856940f 0xe84505c2e71079 0x283e31486e0941b 0xe82508c1d51419))) (q (q (w 0x285634c8a1385a2 0x12b250bc66f0dc1 0x10f42b54a198ab2 0x287607388229437) (w 0x1a50fc5dd0d7d 0x11d2510c72b0e52 0x28961918a238d4e 0x5a2513c4e901a5)) (q (w 0x61c0df4a2983aa 0x27c62a289f09457 0x28b6437862110e5 0x215c43981d5131d) (w 0xfc41da4a2f907a 0x28ce23386d69463 0x1f9a51ac0330439 0x48c0b14a378832))))) (q (q (q (q (w 0x27fe36489fe9473 0x20f251dc3eb0dbd 0x27b41a54a3d8486 0x215a520c249147f) (w 0xc3c1944a43947a 0x291e076884c948b 0x290418a83650d6d 0x3a524c249050a)) (q (w 0x8fc1424a4b8626 0x293e1bf870c949b 0xa12528c0ed123d 0xe9c4374a53830e) (w 0x26ce4d9827c94ab 0xed252bc2171489 0x296e0138a5987f6 0x16fa512c0ed1449))) (q (q (w 0xc8252ec1f10746 0x1b8c0768a5f8d42 0x9f2531c4fd14c3 0x1a7c36f4a658efe) (w 0x1a8436f4a6788ea 0x299e27e8a6694d3 0xf5a535c69d0b51 0xdb414247ab8f56)) (q (w 0x83c5254a6d86e6 0x245a537c3310656 0x1b8a48bc6af06be 0x29ce2398a718d3e) (w 0x13aa53aca0b10e5 0x13fc23c4a778312 0x29ee01983b494f3 0x15aa53ec2e713d5)))) (q (q (q (w 0x263c42b4a7f83aa 0x2a0e07388269503 0x2134542c0ed0645 0x7c417f8a2f061e) (w 0xb9c49e834a950f 0x7545438a2f107a 0xbc195493d8e26 0x2a1e0128076945f)) (q (w 0x287c36184a71279 0xcaa49ec5dd101e 0x24f44394a898532 0xa1249eca1f0e26) (w 0x2756104831313aa 0x2a2e42b8a511099 0x177c028800f13aa 0x275611f824303e2))) (q (q (w 0x90c4ea820f1515 0x7c436184a1127a 0x21ca49ec80f0bba 0x177435f89d58e26) (w 0xca437686b69517 0x2a3e4c98856951b 0x29bc168802304ed 0x75402889b9151e)) (q (w 0x2a341898311001e 0x2a44ed49b980a2 0x29413b40a983ba 0x3b450e40a5814e) (w 0x6fa50ec169014f 0x1b5435b836706c2 0x15413b82f3050a 0x27405480a5143a))))))) (q (q (q (q (q (q (w 0x14433681d50abe 0x1b544e786b6814b 0x33e06783188153 0x1fe417980850549) (w 0x1ba437686d307be 0xa140e180cf0d6e 0x26e405280a90726 0x29604082a4810b)) (q (w 0x177c121823f0109 0xba454740858bba 0x129c25081d5010a 0x90c1e286c3094a) (w 0x1cdc03140858bba 0x2a600387210e46 0xf7a067c43d0ff1 0x24f404243198ab2))) (q (q (w 0x177435f880f1516 0xd860c3836a810b 0xe821b5c6470b79 0x1286173839383aa) (w 0x216042883d101e 0x21bc252c0ed1301 0x24f61d184768ddb 0x1c3a4dcc7130d7d)) (q (w 0x28764ca89cf8d42 0x11ca042c0851515 0x1c840034a8b89f6 0x21443b47218e46) (w 0x7540b3408593fe 0x2a3627f84748e47 0x15a2547c4cb0d85 0x4b424e4a9189fe)))) (q (q (q (w 0x2a56091849e9527 0x15a254bc4571525 0xb9c1d04a998a7a 0x13f453884749537) (w 0x2a7e1d18472953b 0xf7a550c12902cd 0x157c5474aa38312 0x216042846f0bba)) (q (w 0xadc32f8383146d 0x5a2552c70b0e1e 0x1c4658aa781d2 0x9f43bf872b0e52) (w 0xf32394c1d5109a 0x12dc435472b883a 0x21a2465c8690eff 0x15144354085810a))) (q (q (w 0x2aae28f83de9553 0x2ab6245848907f2 0x121c555c5311555 0x2ab4062800f0062) (w 0xf1425b8461095a 0x2abe29e8aa900a2 0x1ca2558c4610959 0x273446183830712)) (q (w 0x2922394c12b024e 0x127c22a8729050e 0x20f42ef83bb139a 0x21ac1dd8a950486) (w 0x203c0428aaf096e 0x15aa2efc5dd0d86 0x26b442b47298ce2 0x177c0428223155e))))) (q (q (q (q (w 0x8fc4dd8a6e8bbf 0x12dc2308aac94df 0xc3c4de4aad879a 0x92450449bd849e) (w 0x2ab41e2886b137a 0x177c02889830446 0x20f2504c255010a 0x177c4c18a0914de)) (q (w 0x3a2efc051010a 0xecc2df4a0988ca 0x2abe353849c94df 0x2ace1d082e710e5) (w 0x3a4c3c4b7130d 0x6140d14ab58066 0x2ae604080b0956f 0xc8455dc6a10dc5))) (q (q (w 0x2afe13b883c957b 0xd2a560c5df10ed 0xbdc0584ac385fe 0x2b1e1d9848e958b) (w 0x25ea564c55f0e39 0x26445604acb8a8a 0x119418b86b6959b 0x1fb43ef89c0959f)) (q (w 0x171456583d70f52 0x13c4564866d080e 0x177c5608acd0a02 0x27060c280d28bbf) (w 0x119418b8ac1820a 0x177e2ef8a1e9593 0x2142ef89870799 0x20c228408580a2)))) (q (q (q (w 0x177e0f380ab0166 0x2b24c3c4bf0d85 0x13143614a1f80da 0x2b3651a85ba9597) (w 0x2cc05583f708a1 0x2b4e079832095a3 0x197a56ac0c70379 0x73c2b44ad7946e)) (q (w 0xd9c35b4ad98a0a 0x12a4503436786d2 0xf5c48187c886d3 0x1f2603e8a1e8953) (w 0x614481c071001d 0x287e162809c940f 0xe7256dc1230939 0xb941d0439d85d2))) (q (q (w 0x2b7e14c837c95bb 0x21a2570c3131205 0x2142ee8ae39596 0x2b9e30f86e695cb) (w 0x2b944f8894b0d85 0x21604285dd0776 0x2442572c1410695 0x2bae2a28ae98d92)) (q (w 0x1b82576c4c70d79 0x10a45514aef8c42 0x237646e81c1037e 0x16f2578c69f08ed) (w 0x2bce32789b5146a 0x123a57ac4c70d85 0x10742c24af78746 0x2bee230848a95f3)))))) (q (q (q (q (q (w 0x1b8a57ec1c90741 0x1a942d54aff8a16 0x12dc3614b018646 0x127435185d29607) (w 0x2c1e0738824960b 0x1b02584c50b11d1 0xa441944b0b8976 0x2c3614b86fd0d5e)) (q (w 0x1c2a587c0930165 0x142c23a4b118ca6 0x2c5626086c09627 0x2c5e30487190d7d) (w 0x181458cc5950bcd 0xc3c5178a449637 0x119c2a784aa945f 0x53c23484ae963b))) (q (q (w 0x2c860a7800e963f 0x2c8e2598575095d 0x1752592c05f0ff1 0x1fb43ca4b278b22) (w 0x2ca63648afe8f2b 0xa04188821f0651 0x13c028834c9657 0x2cbe2138668965b)) (q (w 0x2cc632d865d0e9d 0x5ea599c5950bc9 0x194c5934b35808a 0x5f4012832c966f) (w 0x1a742e94b39821e 0x2cf630f86fc9677 0x162a59fc6c90e15 0x15542c54b418886)))) (q (q (q (w 0x110c2a9858a9687 0x2d1e296858c968b 0x2d2632883bb0bd5 0x2d2e25785dd0699) (w 0x2d360bd802302ed 0x1b125a7c6050d85 0x2d4e38c8b518c12 0xcb4195835b15bd)) (q (w 0x2d56085833095bf 0xcaa167c093059d 0x35437f8b578d5e 0x2d66239847709da) (w 0x7c43578b3d0b61 0xd2259ec3310656 0x12d45584b5b8492 0x8c012833096bb))) (q (q (w 0x2d860c381a296bf 0x1bf25b1c5f910e1 0xaf44a24b658c72 0x2d9e02385e6928b) (w 0xca25b4c1130915 0x1acc1964b6b8d66 0x2dbe2308b6896db 0x227a399c733000d)) (q (w 0xd325b8c6010bfe 0x24c0e04b73849a 0x2dde141837c96eb 0xcb25bcc50b0dcd) (w 0x10c42c54b7b8436 0x2dfe163834896fb 0xc3c45c82c30699 0x2e0e36a82851703))))) (q (q (q (q (w 0xd3a544ca890659 0x1c445c2c22306fe 0x2e263298674970f 0x2e2e17382e51005) (w 0x7025c6c57f02f9 0x2e3e1c8834f058a 0x1c025c8c5910bad 0xa4417e4b938d8e)) (q (w 0x27865c089e0972b 0x2e5e02280490155 0x2e660068009023d 0x12225cdc04d0691) (w 0x14f42c34b9d8a4e 0x2e860798b12973f 0x122a5d1c5950bc5 0x5040bb4ba5804e))) (q (q (w 0x2ea62d986fa974f 0x1e5a5d5c6c90e19 0x27261d583d71392 0x17025d6c60110e5) (w 0x2ec637d8baf8d56 0x87a5d9c93b0dfd 0x287a5dac02b0536 0x12e45b74a1f8092)) (q (w 0x1f260f387c896df 0x2372586c3751619 0x17bc59b48dd83be 0x104e2a58412966f) (w 0x1a397c72f000d 0x1cb400347258e4a 0x1cb63bd827c800f 0x9f23bdc77d04f9)))) (q (q (q (w 0x1e2c186427d8f02 0x1e063c6830c8efb 0xc323c4c7890619 0x1e9c1eb430d8f1e) (w 0x1e363d483d68f17 0xf5a3c7c7ad07ad 0x1ec41eb47a78f5e 0x1ea63e9859287af)) (q (w 0x1dc22c9c7d50b25 0x1fac3ce47718fd6 0x1cb63f5872c8f3b 0x1e2a3c4c7eb0f11) (w 0x1fb43b3478b8fd6 0x1eb63f687be8ecf 0x1c923d7c7ed0fb1 0x1fb43bd47258fda))) (q (q (w 0x1e363f6878c8ef7 0x1da23a0c7e90e81 0x1fa43ba47698fd2 0x1e5e3f487968eeb) (w 0x1df23d0c7e90f41 0x1fa43d4477d8fd2 0x1dae3f1876a8f53 0x1a3d8c7e30f6d)) (q (w 0x1f8c13e40078fc6 0x1e3e3f1878e84fb 0x1d1239dc7cf0e75 0x1f3c3ab47458f9e) (w 0x1e663e787988eaf 0x1ee23d1c7cf0f45 0x1f3c3e247b78f9e 0x1efe3e787cc8f73)))))))) (q (q (q (q (q (q (q (w 0x1e9a397c7cf0e5d 0x1e443b747a78f9e 0x1d663c887588edf 0x1cf23bcc7910ef1) (w 0x1e443a3473d8f22 0x1d8e3c887628e8f 0xd3a186c7910619 0xf6c46a47919482)) (q (w 0x1f3630989dc8f8b 0x17023e7c1f91601 0x13b435886e70c3e 0xc7a3e9c48f0916) (w 0x21ba3eac1f9126e 0xc0c4d947d98bfe 0xc840fb87e3860a 0x9410f47e9864a))) (q (q (w 0x179a3f5c32d1512 0x2e1c59347ed8486 0xa8437f48d58ca6 0xfec35689378c9a) (w 0x2394244848f13bb 0xfac3a74a418a4e 0x2c062d585ad0516 0xc3c5c3c20f0659)) (q (w 0x2ee62fd886e976f 0x2eee45185fb1155 0x2ef62f885fb1149 0x1bea5dfc241001d) (w 0x110c2c14937926e 0x2f0e50489009783 0x2f1624383fb126d 0x1c0a5e3c1f9063d)))) (q (q (q (w 0x13b42b44bc98a6a 0x2f361d1848c9797 0x2f3e57786a1178d 0x2f460ab8b970699) (w 0xca25e9c6d11221 0x2cac1888bd5805e 0xcc45da81a89657 0x16ac34e86de97af)) (q (w 0x116c22c89b097b3 0x2f76073816897b7 0x19325efc4370ad9 0x25a41904be1853a) (w 0x1bfc14b893a97c7 0x12dc360493b8e06 0x8a411789b297cb 0xbc14e821e97cf))) (q (q (w 0x1bfc35783290656 0x88c12f4be98e06 0xc44595832a97d7 0x2fb60928a209657) (w 0xf5a4afc54112bd 0x1c2a5f7c433086e 0x1c025f8cbef0d9e 0x188c3394bf38d5e)) (q (w 0x2fde35684ae97eb 0x2c9a5fcc0e302d1 0x1d3409b4bfb845a 0x119c4e84bfd800e) (w 0x34a4e8c6d30ab2 0x6141898469029a 0x2441ef4bff8206 0x1e9c3ed86368123))))) (q (q (q (q (w 0x36c09487329803 0x300e0b4816701d6 0x301609280db02c5 0x301e02e80590e65) (w 0xf5a601cc051806 0x15b42b584fb0a8e 0x49419e4c0597de 0x89420c8733060e)) (q (w 0x98c0fd81f50456 0xc2419e4c0984ca 0x3022606c1251817 0x11da603cc0d180e) (w 0x17f44504c0981aa 0x13bc2394c0f8c02 0x304e2a085689823 0x8e412f4c1589de))) (q (q (w 0x13b44ab4c178b42 0x30662d086a892af 0xcf260dc3ff0c99 0x16743544c1d8d4e) (w 0x2f7e27d8bde983f 0x304a610c0070e85 0xa4410f4c1389e6 0x30961fe808c9847)) (q (w 0x16a42d581fb0751 0x30a601983b6984f 0x14d44134c2b87f6 0x30be11685d6985b) (w 0x14d4618c1190911 0x30d608d84889867 0x1cba18cc55b0631 0x194c2e94c3781ae)))) (q (q (q (w 0x169c33c4c398b22 0x30f6350833a9877 0x11d261fc22b067d 0x2040554c4189da) (w 0x2fb2622c08f1887 0x194c3394bed8252 0x31263648aee988f 0x1222625c6210dcd)) (q (w 0x156c2584c4d81aa 0x314636686e2989f 0x314e0a68153001d 0x1c32590c1571641) (w 0x1c4262ac2ab055a 0x1c8262bc2ab055a 0x169c0b38261007a 0x11cc02f80eb01b6))) (q (q (w 0x1edc22c844108ea 0x18d43eb87db0f16 0x15b42b483e70816 0x316e3c687b498b3) (w 0x1f5c31a4c5d8882 0xa2c1f38c5f8f16 0x31661458c5898c3 0xb942208c1518b5)) (q (w 0x15b42b4840b074a 0x12840ea8c5913be 0x316e1458c5e98b3 0xaac1548c3d18a9) (w 0x1a9412b833a987b 0x18d262fc5a90b62 0x1ccc3cd46358516 0xb3a1d4c01d0752)))))) (q (q (q (q (q (w 0xf141ef42cf8722 0x164435b88710da6 0xc3c2d484b30b1e 0x11840aa83e107c6) (w 0x21a462e885718c2 0x1504205853d0942 0xe1c1f18c5e98c7 0x12846318c5d18c2)) (q (w 0x299262fc5410816 0x26ea630c3530efa 0xb9462f4c63858e 0x7542b6856918b2) (w 0x317e35285d698b3 0x1aa262ccc5910ed 0x18bc3734c658b22 0x18b41d289de98cf))) (q (q (w 0x31ae3db844098d3 0x29ac36f4c6d8f06 0x31b2637c62d07c6 0x31442b68c6f0816) (w 0x319e0ea8c6705a6 0x319a610cc2101f5 0x316662c84a105ca 0x27ea633c1f10661)) (q (w 0xfc2eb4c5998b2 0xab41548b2698db 0x174075816898df 0x31ce2c885aa98e3) (w 0x11d423c83a517b5 0x31de20a85d298eb 0x2e43994c79881e 0x9740fd816902ce)))) (q (q (q (w 0x31b601e8c6c98f7 0x110263ec5910b51 0x16c263fc3d507a6 0x1452640c3e907da) (w 0x28843e180db01ae 0x16a2641c7ab0f1e 0x1bfa613cc2708e2 0x316a642c32f0d5e)) (q (w 0x1d0c07d4c8787da 0x1d3c13e84fb0a06 0x5a405c839b0706 0xc6c12e81fb02ce) (w 0x134c16d82d303aa 0x1f7c4f24c898a8e 0x1a743a7878d0706 0x322464085ab18e6))) (q (q (w 0x12842698547190e 0x279616d82d318b2 0x322631a84190fb9 0x3ee27784f301f5) (w 0x1034613869d0e15 0x1d0c3cd80fb0e9e 0xe0c644827d0832 0x59c0b480b90736)) (q (w 0xb4c18d825d03f6 0x7542b583e505b6 0x321c1c1895e81f7 0x1a745524c279912) (w 0x309e61385ab18e6 0xe0c34e8c890b55 0x309c20687110e16 0x27942b580fb07ca))))) (q (q (q (q (w 0xb4c0ea8c590942 0x1b4438740fb85b6 0x16a2613c38313cb 0x16446364c8b87da) (w 0x323e230848c991b 0x1c2a648c37f0735 0x324e2a3856b081a 0xe6a64ac62f0dc1)) (q (w 0x324c3a78c978706 0x13c428081d51933 0x326e3648c9518aa 0x1b7464ec59f0d51) (w 0x29ae53586e0993f 0x21bc62c8c9b01f5 0x3166124835081f7 0x982550c0591541))) (q (q (w 0x1743974c9b8036 0x36c06084749943 0x329614586e69947 0x329e0fd805d04c9) (w 0xd4207dc0fb0741 0x4642464ca9849a 0x75407d4cab88c2 0x32b61bf870e81f7)) (q (w 0x12c2657c15506a1 0xf9c4ef4cb18a7a 0xeec65849df87c6 0x32ce17b86969963) (w 0x1c3265ac5a70dcd 0x19446594cb78da2 0x293e3288a4e9967 0x111c33083c5085d)))) (q (q (q (w 0x2012217c55b012a 0x2302402c7f10a6a 0x18ca65cc3e307ce 0x1d3a65dc7a70fb6) (w 0x1f6407d4cbd87ce 0xb6c3c140fb90d6 0xddc1984cbf85a6 0xe241cf4cc18232)) (q (w 0x198c12485e49987 0x3ee07d8874998b 0x331e25986b10bc5 0xb6c3a7862d0dbd) (w 0x151c2a0839f05a6 0x332662883870d92 0x1d3a665c22304c1 0x1b543804ccd984e))) (q (q (w 0x17402c8c74999f 0x16442d64cd181ce 0x335636983de99a7 0x317266bc6510e15) (w 0x300c3dd8c7f13be 0x336e1dd84b099b3 0xb1c1424cdd8246 0x1aac36a85e70bc6)) (q (w 0x337e38186ff0c82 0x187c340853b0809 0x45401883df00fe 0x119c00786df0bc6) (w 0xa1425986b108d2 0xd341c78085049a 0x10bc45c8b8113c2 0x21dc36484fd02aa))))))) (q (q (q (q (q (q (w 0x1afc581871310d2 0xc3c592855f0c12 0x1b641af8a2e80ff 0x55c0a789a5001e) (w 0x12dc38984ad0d6e 0x14ee1878be508c2 0x47c0ee808117a1 0xa14006800905ee)) (q (w 0x27841a6838f04a2 0x14ec0aa88b91702 0x9540ac807f0b2e 0x2caa03fc30f164a) (w 0x1adc27186d906be 0x2c0c38986090b2e 0x209a29dcbe508c2 0xbdc27f80ab0102))) (q (q (w 0x6c40dc82850ad2 0x55445c8b81071e 0x1fc29e853b10d2 0x2c9402a8255061e) (w 0x122c1fc83b680ff 0x2c08381b98912 0x269627689908a77 0x26ec595c6d50df9)) (q (w 0xbdc178868b050a 0x280404a8447015e 0x269443b8713155a 0x46c244848b005a) (w 0x12ac027853b001e 0x1a2e23084b7095a 0x13f41c38cc91179 0x2f462f98cd8955b)))) (q (q (q (w 0xf7a601cc0307ad 0x2f442b64cd993a2 0x2f4666c842f10e2 0xf8427d8cd1104e) (w 0x19b42a385411806 0x3362668cb2500be 0xddc20387030c7e 0x13fc27d88271806)) (q (w 0x33864af856909da 0x21dc389838719a2 0x3ec3458869155a 0x215c4378b2500aa) (w 0x13cc2818c5c8d17 0x2fec53f865b0ad2 0x209c2f6860910e2 0x118425b8c331402))) (q (q (w 0x21dc389805f0cda 0x33844344c3395d2 0x2ba443b87131866 0x215c345853d070e) (w 0x1fe43780fb00fe 0x5544f080d502d1 0x28bc10f468b90ae 0x198c2f44c33948a)) (q (w 0x12244b6848a99a3 0x1a2e03f868a92db 0x12dc256812302cd 0x15043d34ce188c2) (w 0x31ec1304ce38a8e 0x1eaa603cc071542 0xf5a63dc5470a82 0x301e2a08547180e))))) (q (q (q (q (w 0x1fc07d8ce110d1 0x332627e8cc899c3 0x301c1f084fb17a1 0x19b42a38cc910ee) (w 0xb943fc8bdd104e 0x26525e8c387073e 0x2f4450e4c078d42 0x18b46014bd1870e)) (q (w 0x257c27e86c90dbe 0x19844bd8cc69993 0x33641f08c02998f 0x2f7443b8c03904e) (w 0x1c42664c95f1992 0x33242a38a7f081a 0x17b42f98871198e 0xe1c1a0812317a2))) (q (q (w 0x19844bd85e894ff 0x151c5ee8c0292f7 0xddc4a48cd897a3 0x2f44548882717bb) (w 0x2f461c3895f0e26 0x25ec5e88aad10ed 0x88c11688710c12 0x1164608497b94fe)) (q (w 0x2ab61bb8c8494ff 0x338407d897b10dd 0x122203fc68b00fe 0x21a44bdc461096e) (w 0x26b25e8c0d509da 0x1b244bf49ad8a7a 0x21dc601c82712ff 0x28044b687130232)))) (q (q (q (w 0x21c430485590ab6 0x25b607d84b708c2 0x21a2608c6510e21 0x1a2c4d6822d12da) (w 0x1c4c5ee468b80fe 0x25b643b88270ab6 0x25b44d6c4fd0ad1 0x1a2c07d853d1522)) (q (w 0x1284439407f80fe 0x15b203fc07f01f7 0x14142b4468b8872 0x2f76665834c92db) (w 0x331e25986b10bcd 0x1fa664c4fd10cd 0xbc4058407f83aa 0x23661c388d899b3))) (q (q (w 0x179c2f182c7049d 0x2f565ea832a99c3 0x3a672c29d0e01 0x20c0d44ce788d2) (w 0xbc404980b099d3 0x33b61c88b5a99d7 0x33be08c8a6d0655 0x2aa03fc07f10d5)) (q (w 0x12141974cf1811e 0x33ce2108668890b 0xe7a2d1c5a308e5 0xbbc1424cf598de) (w 0xfec1db4cf785ea 0x31e663c856a99f3 0x1f6a67dc0410781 0x33f631983ab0f32)))))) (q (q (q (q (q (w 0x230631683a51181 0xcea67fc05504e1 0xcfa680c3850462 0x29943978bed0466) (w 0x10242e942338f06 0x31e663c8d03881a 0x341605980210161 0xd22683c2e10741)) (q (w 0xa341014d098476 0xe9c07584789a17 0x149428c83de9a1b 0xda602783689a1f) (w 0x18ca688c4bf0d81 0x232689c72d0fae 0x345605880b30042 0xd3a68bc1cf1521))) (q (q (w 0x42c1954d198246 0x6f4164809c9a37 0x194c59f4d1d837e 0x348638a86c09a3f) (w 0xa4200819d0119 0x67605680b3052a 0x1bea200c57112a9 0x11400745718e2e)) (q (w 0x348e2638d2092ab 0x1bea692c527091d 0x1141284d278c72 0x34ae02383ce9a53) (w 0x34b625684af0aa6 0x34be25e81431211 0x29ba5b3c04516cd 0x1140bc4d31804a)))) (q (q (q (w 0x5242564d33869a 0x21142fd88489a6b 0x34e6123834e9a6f 0x14416385e104a1) (w 0x34f6036817c9a77 0x1b0269fc067001d 0x25842574d418e26 0x25540bd4d438292)) (q (w 0x10941e74955969a 0x11a42578d45895a 0x4e409f88b29a8f 0x352609f817a9167) (w 0x1c426a5c06703c2 0x51c0bd4d4d8ca6 0xcc2db821e9a9f 0x5dc021817c9aa3))) (q (q (w 0x35560a181769aa7 0xeaa6abcb6d0b7d 0x87a6acc7210f26 0x35761968d5b9512) (w 0x1c026afc4110785 0x2740e04d618c8e 0x18f410b85bc813b 0x359630486be9ac7)) (q (w 0x359e2f180850bc9 0x1afa6b4c5950b79 0x1b40b94d6b8c1e 0x16542dd4d6d8212) (w 0xaec0554d6f8c0a 0xb2c5bf4d718126 0x35ce0a8800e96ff 0x11842574d758296))))) (q (q (q (q (w 0x35e61268b1a9aef 0x2e6e1878b9b1171 0x359a6bdc7131ad5 0x1afa6bec6050b2a) (w 0x195c3854d7f8c0a 0x104e209841a9b03 0x1c0a20dc4b50f09 0xdcc52b4d838a4e)) (q (w 0x361608a8b7a94af 0xd326c3c1571aed 0x17bc2d54d8982a2 0x6d40d04d8b8b22) (w 0x32941d041af835e 0x134c26c8474836b 0x32962ca86b689b3 0x363624380310911))) (q (q (w 0x266a6c7c2a106f9 0xc4c55a499b80e2 0x58a6c8c3310656 0x7540b14d9381ca) (w 0x365e6c8848c9b2b 0x1c326ccc0e714f1 0x151468b4a17942e 0x367616681c09b37)) (q (w 0x16226cfc4c31201 0xcc26d0c717089e 0x10c42c24da38422 0x2be62a98af89b4b) (w 0x12326d3c4230381 0x14d43804da98b72 0x6a401081749b57 0x1c544b54dad8212)))) (q (q (q (w 0x12b421284ae9b5f 0x36ce25b84ac9b63 0x5ca6dac0e711a1 0x122a6dbc1e100e6) (w 0xe7a6dcc48907f2 0xe1c3864dbb85ca 0x36fe30286bc9b7b 0x12b26e0c525091d)) (q (w 0x12c26e1c4ab009e 0x371e0a98dc5878e 0x372623084b71b85 0x12ec6e5c7190d79) (w 0x373e31c85bc9b9b 0xcf26e8c1df0b0d 0x37561808dd3870e 0x239469285b30d79))) (q (q (w 0x18e431f83b69baf 0x26be11689ae9bb3 0xc840f880d50fa5 0x35419047d3863e) (w 0x37761e384b29bb7 0x377e36a84e90319 0x118425c810d127d 0x378e3568dc29bc3)) (q (w 0xe6a6f2c3010d51 0x11942444de78392 0x2cae31c8b2a9bd3 0x37162a981471b89) (w 0x58a6f5c5950b7d 0x153c4b14ded8392 0x37be1c3839892c7 0x121c6f8c6ad0df5))))))))) (q (q (q (q (q (q (q (q (w 0x162a6f9c3f107ea 0x77c2c2458b83c6 0x4b46ea4df58a5a 0x37e6150864e9bef) (w 0x1b0a6fdc4671b85 0xb9c33b4dfd8c1a 0x1bd401883309bff 0x16fc2de89d3076a)) (q (w 0x25ea700c2111606 0x20c05a4e03821a 0xddc4934e05889a 0x382606a897c9c0f) (w 0x1a4a705c1f10b85 0x73c1d04e0d8cca 0x38460e7839a9c1f 0x1e12709c4fd08e5))) (q (q (w 0x5e270ac1130972 0x119c50c4e178286 0x38661bf83509433 0xd3270dc4670959) (w 0x90c1394e1d862e 0x34ce0a28d329c3f 0x249a710c1d70741 0x13143604e238e2e)) (q (w 0x389e02883ce9c4b 0xd32714c527090d 0x44c1964e2b8486 0x38be0f181769c5b) (w 0x38c6013803102f1 0x350e02280471a85 0x32a2719c2ff0641 0x18244dc4ca986fe)))) (q (q (q (w 0x84407f832c9c6b 0x38e63ba82389c6f 0xcfa71dc2111395 0xf2c6734e3d91be) (w 0x244a673c4b1095a 0x3a489c3cb011e 0x2e44d94e3f8212 0xcec680833f0702)) (q (w 0x390630789869a03 0xca2721c2c10cd1 0x1a4a722c2110622 0x1c0c4ec866305de) (w 0x8fc17782749c8f 0x392e22b849c9c93 0x39361f684d307ad 0x393e1c5838d0e9d))) (q (q (w 0x28d2728c4c10d79 0x16f451ac5bb0532 0x18e449386fb0d56 0xacc11a4e538e26) (w 0x1fb272ac5d30bae 0x4641964e578b2a 0x27646674e59861e 0x3d43994e5b850a)) (q (w 0x13f45394e5d81c2 0x119408387349cbf 0x2b560628ad48e6b 0x258e28d846712c5) (w 0xe3c4dd8d610509 0xd8c0c64e618722 0x398e1ad828486c7 0x399637f86fb0542))))) (q (q (q (q (w 0x399e017802304d9 0x6f23f1c7e30641 0x13240bb4e6986c6 0xc1400f87268993) (w 0x11c419083250602 0x82c17982709cd7 0x12f42584e6d80de 0x19242e04e6f8292)) (q (w 0x395e3038e569ce3 0xfb464f828d1a25 0x1b9a739c6e30dc2 0x127273ac31f051a) (w 0x39de098833f0082 0x25ca73cc4090785 0x399a73dc3870a8a 0xdfc5724e678526))) (q (q (w 0x2e1e08d8b869cfb 0x39fe11d8391069d 0x16aa599c2491665 0x1e843f04e818c3e) (w 0x242e485849a9d07 0xcb2742c05f02d1 0x85c1b54e878d6a 0x3a2e39e80609d13)) (q (w 0x1c2a489c0691225 0x23a2746c6c90a8a 0x18cc3704e8f89fa 0x334611f8cd09d23) (w 0x3a4e2f284270799 0x3a560a2806b02e5 0x2b6a74bce930fd9 0x18245654adb8776)))) (q (q (q (w 0x100c151864c9d33 0x3a7623f8d6e9d37 0x2bda74fc6ad0919 0xbb45874af781aa) (w 0x1632750c073161f 0x1b3c3544ea3883e 0x3a9e1f285149d4b 0x2732754c54513f5)) (q (w 0x3aae64984090d3e 0x242a1b0c31506c1 0x48c359849f1692 0x3ab62a2834f0692) (w 0x1a6a757c53714f5 0x2e72758c63f0892 0x36ca759c461096a 0x17c45c84db388c2))) (q (q (w 0x3ad62f88b269723 0x37ca646c5f11919 0x54c4894df387e6 0x39263058e489227) (w 0x1f12668c60b19a1 0x17bc61c47c58a3e 0x3ade2f88c729873 0x351a460c5071181)) (q (w 0x7446dd4d47801a 0x38063098e009d73 0x1ea723c60b1c8d 0x38da03cc0790012) (w 0x17cc5fd407b8626 0x14ee232853a97f7 0x277a634c50718d1 0x183c72949df87ca)))))) (q (q (q (q (q (w 0x32e62838cb89c6f 0x394e2fc85ff1139 0xf5a75dc1f9123d 0x62a75ec4ef09f6) (w 0x38c61b418b8b22 0x30de2978e0681c7 0x1c0c64286ad1b51 0x4641bb85350dfe)) (q (w 0x1ab4615848c9b53 0xddc49c8c850e06 0x20f2615c5350232 0x2c944074e0796c6) (w 0x3b062f8818a9d7f 0x1c0c74dce9b0351 0x3b1610083229d87 0x3b1e117805904c1))) (q (q (w 0x3b265da81df0351 0x24e636985231271 0x1c0a765c6151371 0x12041954ecd87f6) (w 0xfe453d4ecf97d2 0x117c093849c9da3 0x3b5630a86be9da7 0xeda76bc4cd0b0d)) (q (w 0x59276cc0330b6e 0xb046794edb825a 0x19041ba87029dbb 0x146c29583de9dbf) (w 0x3b8e093849a9dc3 0x3b96035824104e5 0x3b9e00680090241 0x49c774c3bd1361)))) (q (q (q (w 0x16a2775c8bf0932 0x76c0c64eed8c46 0xcfa777c1c10386 0x11ca778c12f0612) (w 0x3da779c5071476 0x81a77ac7210e7e 0x43c69e4ef78512 0x4f407f81769a7b)) (q (w 0x38f60968e3c9df3 0x356e0898d5b1c59 0x3a77dcbb910e5 0x10f44394efd8272) (w 0x3a8e75185869dff 0x4b409781311de9 0x3c0e29787009e03 0x3c16224852d0b11))) (q (q (w 0x3c1e15482b30ced 0x38a26c0c69f1b01 0xc3c1954f09896a 0x3c360e88d069e17) (w 0x398a787c71d1c49 0x6840d182c9053e 0x4d2164c1bf056a 0x398e19e833b007a)) (q (w 0x3c4602680510961 0x3c4e02180470961 0x3c5636785490e15 0x1c3278bc1e50379) (w 0x1e941e148d791ae 0x15242a5874e9e33 0x231618188c49e37 0x112c78ec44507bd))))) (q (q (q (q (w 0x3c86358848c9e3f 0x3c8e2b583e50ad1 0x1b0a792c7130d79 0x12e44474f278c26) (w 0x13144094f29903a 0x9d2794cf29096e 0x2272795c06b0482 0x20c2796c60d0c26)) (q (w 0x12fc4084f2f9bc2 0x1ddc11b4f3190f2 0x17c44304f338e5e 0x1e3c3e14f3590be) (w 0x1d3a753cea71e6f 0x3c8c170cc5d05c2 0x3ca47984f398ad6 0x233c1a64f318d72))) (q (q (w 0x90c30385e49e77 0x8ec1424f3d8b2a 0x3cfe35786d5069a 0x1db27a0c7210e6d) (w 0x5ea7a1c2050e5e 0x8d27a2c1e700e6 0x1c427a3ca650eea 0x12ec6904f498a96)) (q (w 0xe841c08cbe9e97 0x1a942ea4f4d8736 0x53c2564f4f867e 0xfe47664f5188d2) (w 0x3b360fc832287f3 0x3d4e13a802504dd 0x20a27aac6af0df5 0xa840d44f5781ca)))) (q (q (q (w 0x29342f442a38546 0x344273818c9eb3 0x51c789817481a3 0x3c4e0a48ab089cf) (w 0x3d6e3c587bd0a1d 0x3d7667383cf0961 0xc7c190801b1e85 0x9fc141837a9ebf)) (q (w 0x9141e585e69ec3 0x3d9605c8ef49ec7 0x3d9e2a1853f0f55 0x27b27b4c2ad0cbd) (w 0x27b61a7834b0476 0x3dae28580f31579 0x16127b6c10f16f5 0xf327b7c3ff07ea))) (q (q (w 0x1442f14f71808e 0x1e841e14f738bca 0x3140be4f758f56 0x8b44eb4f7782f6) (w 0x3dee09889b09ef3 0x5927bec6c911a5 0x336c2ec4f7f81da 0x18a6314874e99b7)) (q (w 0xd027c0c22d1c79 0x4440be4f838e12 0x3e1e0fc82649f0b 0x3c627c4c3bb0bd1) (w 0xeec54a4f198e66 0x3e2e2f58a9586a2 0x3e3619f86a71525 0x5ca566cacd0b79))))))) (q (q (q (q (q (q (w 0x4bc24d4f8f8212 0x3e4e0a283cc9f23 0x34027804b1ddd 0x3e562308d2e9ddf) (w 0x276a59ac04d1669 0x12c4ed4f97838a 0x31c0074f99809e 0x3e6e0ea8992818f)) (q (w 0x12726adc30f1ab5 0x30745494f9d8e4e 0x12ec1e64f9f825a 0x3c262308f089f43) (w 0x3e8e29384611b19 0x23d27d2c9610959 0x5041a74fa78282 0x3eae18783489f53))) (q (q (w 0x2e447d6c4970681 0x3ec615b874e9f5f 0x3ece181830517cd 0x317e1168c5f1329) (w 0x9927dac7330f49 0x48c1a84fb783ee 0x3d040304fb986fe 0x3eee0ea839e9e83)) (q (w 0x1b7a7dec76914c9 0x3e027dfc6cb09ea 0xe7a7c0c22d1f5e 0x14f450e4faf838a) (w 0x12bc69581749f83 0x3f0e07087269a57 0x287268cc37f1a31 0x8b41c38c5f1f5a)))) (q (q (q (w 0x3f1636486e09f5b 0x3f1e2a283870e21 0x2cc27e4c3871ef9 0x7c41924fcb89e2) (w 0x1894311874e9f9b 0x50c5a68ce69f9f 0x12c1e74fd183c6 0x3f5625881c11fa7)) (q (w 0xc7a7ebc02f0439 0x196c3854fd98606 0x12d42c24fdb8a8e 0x175a7eec5290aaa) (w 0x17441304fdf97ce 0x7d416d82649fc3 0xc5c0a58ac09fc7 0x36c0b24ac188ca))) (q (q (w 0x16b27f3c1271fcb 0x2e427f4c1fb074e 0x2f8a7f5c22f077e 0xe0c65b4fed81da) (w 0x10246c084989fdf 0x328665081689b03 0x3fc6532822b1441 0xe627f9c2e70cf1)) (q (w 0x4ac3994ff585ce 0x1b343704ff7824e 0x3fee1f386369ff3 0x25627fec2e30731) (w 0x4b445f4fff8746 0x4ac00b8732a003 0xd62801c169024e 0xe47c650058302))))) (q (q (q (q (w 0x60a7c6c12d0076 0x1dec3b9418386aa 0x401e1f2867886ab 0x19ca804cf0d00c5) (w 0x402e31386df07ca 0x2d721aac355046d 0xe0c3c14b5d82aa 0x2cec469500d8712)) (q (w 0x32347254b3b8ca6 0x404622b8ef2a01f 0xf5a809c02702f9 0x45c56350158822) (w 0x40661118340a02f 0x175280dc10b0991 0x194c588901d8d3a 0x3e3e0388f8ea03f))) (q (q (w 0x275a345c5010d15 0x1752810c39904ae 0x1d3215bc2af056e 0xed2811ce63000e) (w 0xc5c4e05025804e 0x409e0fc89c69383 0x27e2814c1d71b75 0x19da4fccad30d4e)) (q (w 0x39e41e1902b8822 0x49c09587250f3e 0x40b622b88bf0932 0x40be02c812b02c9) (w 0xec818c04104c5 0x3fdc24e90338786 0x40d63c683d70f3e 0x40de20a840b0ced)))) (q (q (q (w 0xe7281cc4d9206a 0xfc7b2503b83a2 0x40f622b88bf0932 0x19d44ef86251e35) (w 0xe0c1c487090cee 0x4c0fd8264a07f 0xfa481c902ca083 0x40b622b847508ee)) (q (w 0x3c543548659182d 0x1e343bc80bf0d9e 0x40cc3cf87a50e4a 0x36048154c17807e) (w 0x3fd260bc499182e 0x1272815c2e7207e 0x7c13250399eea 0x22fc207849ca07f))) (q (q (w 0x3ed67da8e78a087 0xe82822c15b0741 0x1272823c26302be 0x3fdc3999049877e) (w 0x98c01b8e4aa097 0xe62117c22f077e 0x16a2826c78106a6 0x1eac1d284731c9a)) (q (w 0x22fc24e840f09b6 0x41343548457208a 0x115c825872f1442 0x164411780db01d6) (w 0x25ae38b896aa09f 0x322e1d28c8b08e5 0x1e0c1eb8549184d 0x3adc12b8b270cb6)))))) (q (q (q (q (q (w 0x412c39787dd0c6a 0x18d67f582d305b6 0x2ab638b852f1559 0x1eac1cd815b2085) (w 0x314435484f506a6 0x1cbc51087830d9a 0x410e06d80eb08ae 0x413428984d70d51)) (q (w 0x4146825872f0f8e 0xf5c77583bd18ed 0x3ada63bc4572096 0x8a412c874f0c5e) (w 0x97c0fa8b3084b3 0x1aa41858259164e 0x127420785910d92 0x31dc0938fe7117e))) (q (q (w 0x3fac2c8845709ea 0x414e2088b3e84b3 0x415e2a590558932 0x403a82cc55707bd) (w 0x744031500f877e 0x103c62d8eb6a0b7 0x22fc24e825d09b2 0xfa431a81271fce)) (q (w 0x115c23b83a708ea 0x1b7418586a898b7 0x9742078eb71602 0x49c7f388bf093a) (w 0x3fac62d84f518ee 0xe9c23a83e90b22 0x316e169845708ee 0x115c63b84f720a1)))) (q (q (q (w 0x1e3c3e1851298ef 0x40dc26c81c920a3 0x31dc09388bf02c6 0x13643e38512a0bb) (w 0xfa424e84991fee 0x417e22b847508ee 0xe62830c3d50a25 0x1c943b98239055e)) (q (w 0x3f9c0b282630256 0xf541e15063874e 0x169c37050658a26 0x8e4366826120cf) (w 0x1c9439787730f06 0xe9c7f381650256 0x417a834c2d305b6 0x7243d287c720ca))) (q (q (w 0x5940b4812b1fee 0x115c23a847707d2 0xc6c7f38c76a0bf 0x115c23a847707d2) (w 0x113c0f2858c98ef 0x1c5c63b8fe7964a 0x19b462d825910ee 0xe9c23a83e909da)) (q (w 0x56435c8491099a 0x115c23b886d08de 0x417263bcfeb0b22 0x31dc43982e704b2) (w 0xfa418d85911fd6 0x115c23b83a708ea 0x417c38b8fe684b3 0x115c23a84ed10ee))))) (q (q (q (q (w 0x14f482a4c7790da 0x418c592844f0b0a 0xfa42768457206a 0xf7a592c4f5074e) (w 0x2d42a885570106 0x1fe402a844f0b0a 0x2c9416882e520d2 0x31dc584882703be)) (q (w 0x13341d3847509da 0x11bc0ac86b90922 0x2c9622b847710da 0x2c9443982e72059) (w 0x115c23b83a704b2 0x2c9673c849884b3 0xe4c62d8f670ad6 0x1e94510847507d2))) (q (q (w 0x58c09581271fee 0x115c23b83a703aa 0x40b44578ebc8727 0x58c7fb839305ce) (w 0x11dc1d3847503aa 0x20f412c839388ae 0xb4c821863484b3 0x322c82782e705b6)) (q (w 0xc6c22b85911fd6 0x18d612c80db01d6 0x1ccc24e80592061 0xabc1cb4c5b9fee) (w 0x56c0ae82630472 0x12742079032872f 0x1e948228457117e 0x36c075845718b6)))) (q (q (q (w 0x3f9e6138a6498ef 0x152c816cf69196d 0x40d65329031a01a 0x288439787e71fce) (w 0x19b406d80eb0e66 0x29927f3c2d305b6 0x1c323f0c7e1205a 0xf5c7b48c8b0d3a)) (q (w 0x322c3c6502d8fce 0x197c1ac87df0d4a 0x10640c08cb70da2 0x1524816d02d0eb2) (w 0x12740b3840f072a 0x3f9c0958059117e 0x19b406d80e708ae 0x3f9e63b82d305b6))) (q (q (w 0x98434e859f0dc1 0x1c943b982392086 0x36c075815d0256 0x31422cfc2d305b6) (w 0x410e3d58a6509ea 0x413e27a86cb0dc5 0x1640b38395205a 0x41146138cbea0ab)) (q (w 0x22fc82ec12b0e5e 0x40c2831c0db01d6 0xe5c818ccbf05ce 0x1c9439787e70ee6) (w 0x5740958ff71fc6 0x9841bb8c66872f 0x16402088331156 0x103c63b8f1905ce)))))))) (q (q (q (q (q (q (q (w 0x35422b8397093a 0x39c83180db01d6 0xe5e12c86351fce 0x167e634859f2089) (w 0xb4c82190551441 0x103c63b82e705b6 0xe5c634859f093a 0x418c06d80eb08ae)) (q (w 0x96612c863501ce 0x15a420484ef0f55 0x115c2b584991e46 0x3af44ef856c872f) (w 0x28841cb85431ece 0x167e0ea812b1fee 0x18d61bb852f17ad 0x18d212cc2591079))) (q (q (w 0xe942394bd783be 0x8b477889b098cf 0xfa41d38f8d1eea 0x11d423b8edb09b2) (w 0x22fc22b8a93081e 0xe1c7c04c77825a 0x3ac2078f189f03 0xe541314fe781b6)) (q (w 0x2a8411580590682 0x2a4c63b8f811fce 0x20f409688bf08ae 0xd4c3c0425984b2) (w 0x994154823886a7 0x3fdc75e4c7784c2 0x158c2a181631f03 0x5927f3c45708ea)))) (q (q (q (w 0x410e7fb873300b2 0x127482ac04104c1 0x30a831c12b00b2 0x303418481c70306) (w 0x1d6439e873300c6 0xfa41d38f8d07ae 0x11dc4688edb09b2 0x115c549840f08ea)) (q (w 0x144a061c12d117e 0x49c6ac41838f7a 0x1ef61f4812b0eb3 0x1c047c6c6c70e15) (w 0x30de38b8c36a0cb 0x9942e883950e21 0x5c00f8c7104c2 0xb6c53250699ab2))) (q (q (w 0x31dc13282a90eea 0x1ef400b801f04c2 0x41ae095812d184e 0x1f5c748c6cd1d21) (w 0x13d43c5874f20db 0x41a61f49068a0df 0x1dec1ea8ff90a25 0x1ebc3d186330786)) (q (w 0x1ddc17382db0f5a 0x7540e482a90ee6 0x31c41308c7704ca 0x41a43de8017003e) (w 0x126423a847707d2 0x4ac093812d08ae 0x9e411c47ad917e 0x31dc77b820704c6))))) (q (q (q (q (w 0x3ac093905ca0d3 0x22fc12c87ad20bb 0x1e2c83781828f5b 0xb9c16d854b20e3) (w 0x724154856320e7 0x5c00f826504c2 0x40bc1f4875918e2 0x11d412c847709b2)) (q (w 0x272283ac7ad08ae 0x12740b2840f00ba 0x11dc26c83e920ea 0x1eb412c845708ea) (w 0x41de64b8cbea0eb 0x36c397815b208a 0x41e6095907501d6 0x316c3998ef720c5))) (q (q (w 0x17443864c5b8ede 0x32fc1ca82610da2 0xe6283dc76d1dee 0x41342e786a90e0e) (w 0x1cbc78c907b04c6 0x1da43f0507b881e 0xb4c77b839505ce 0xefc83190330512)) (q (w 0x1274207816720f6 0xe6a819cc5b0f4a 0x173c3545063a01a 0xe7c823904d0e0e) (w 0x57c3978f1920ee 0x3ac06d903300b2 0x1274207831b04b2 0x41d43d6845720f2)))) (q (q (q (w 0xd041158f1884b3 0x964819c3871f5a 0x41e43d6849d081e 0x115c83a80eb01b6) (w 0x1274207903284b3 0x3bdc13147ad88ae 0xfa46ac503384c2 0x96612c883ca08f)) (q (w 0x2722826c0171ab1 0x12740b2840f002e 0x41e600b8168a0eb 0x11dc23a8fe70ac6) (w 0x136483a4fe788ae 0x11d423b83e9117e 0x17441a0507d88ae 0x17444f4507f91ae))) (q (q (w 0x309c65f87811e2a 0x135c78c85910d52 0x4206397851307aa 0x420427a905307ad) (w 0x11dc1f4812b025a 0x126482187c708ea 0x63c45f812708ae 0x11d423b88bf0f7a)) (q (w 0x32fc1d0508388ae 0x724843cc27210b 0x11d41f4812d2102 0x410c3e3812b0e5e) (w 0x11dc45f81270932 0x2604411504388ae 0x1ef484190431612 0x115c23a8477117e)))))) (q (q (q (q (q (w 0x41ac2e88710a087 0x11d445f8499072a 0x984132845708ee 0xe9c00b801f18e2) (w 0x417422b84772086 0x1d3a821c259117e 0x1d6483a505d877a 0x26044264759a05e)) (q (w 0x13643ac506b84b2 0x115c23a847707d2 0x1e023acd04320d6 0x40441eb506b8e5e) (w 0x42062a4854b0d92 0x1d6407682591099 0x13640e490728eb3 0x11d41f4904318e2))) (q (q (w 0x98413282a9074e 0x115c0758477003e 0x1ef23acc75900ba 0x11d423b88bf0726) (w 0x754638439388ae 0xe9454543938726 0x28840ad83969517 0x49c095839301d6)) (q (w 0x1643914393917e 0x3d9c1eb8a211fee 0x36c075853f0a86 0x115c54583931fce) (w 0xf8c0ea856c8e47 0x316c1eb8ebd08e6 0x3f9c07580db0e46 0xe4c29f854308ae)))) (q (q (q (w 0x3b47f347238eb2 0xe4e3ac83930e46 0x4052391c1ff0649 0x4034387871109ae) (w 0x3fdc545c72f0eb3 0xfa407683a70e46 0xc9262dc12b024e 0x316c3de8fe7803e)) (q (w 0x20e4076847508ee 0x96445f84570932 0xec82d47bd8726 0x3fdc24e816502c6) (w 0x152c1eb50158e7a 0x11dc1f483a7202a 0x1ef426c845708ea 0xe4c12c883901da))) (q (q (w 0xf5c7f38ff6a087 0xfa4821907d0a96 0x136422b847508ee 0xe4c41c80ed0f7a) (w 0x305c32f425984b2 0xf0c3d187e5197e 0x1c9c05f86a90b22 0x1c3c78a89110712)) (q (w 0xf5424c803f184e 0x22fc12c845709ae 0x40323dec3a707d2 0x73403083991fc6) (w 0x1e9c39e8cbf210e 0x1e2c0c18c2707ae 0x305e0fa825e8307 0x1ddc3ac8cbf0472))))) (q (q (q (q (w 0x22e442b4759984e 0x10447a4837f070e 0xfa409182590306 0x22fc22b8499007e) (w 0x31941e14183874e 0x1ccc3d080bf18cb 0x1b2420883d70f56 0x2132821c03f167e)) (q (w 0xfa43de90430306 0xe9c45f849908ea 0x1aa20c1c45708ee 0x135c78a83c30b9a) (w 0x73403047bd87aa 0x144c1de908720d2 0x1cf43e087bd1392 0x1e5c3b8879d0ede))) (q (q (w 0x2fc3c9879b0f32 0xfc1f48d590756 0x4bc6ac479d8932 0x126401f83e90f3a) (w 0x3dd23cec8bf08ae 0x272400b801f1fc2 0x1f0627a8b3f0822 0x17a27f0c10b12ed)) (q (w 0x1ef482e4c119822 0x1dcc532877d0472 0x357c38842398ef6 0x1e8c11c83871f5a) (w 0xaa461382db197e 0x5c00f826504c2 0xfc1f4879d0006 0x1f0445f84570932)))) (q (q (q (w 0x115c24c803f07d2 0x1d2c0994239917e 0x1f0639881328f3b 0x1dea6afc4f520e1) (w 0x1dcc3d7c7af1d22 0xb9c6af83bd18ee 0x99413082a905b6 0x3a461f48017003e)) (q (w 0x413411689c31ab1 0x11d411c84769387 0x60e12c818308ae 0x1e6c3b8876f20d1) (w 0x2a2a11cc3ab0f26 0xe547a447718e66 0x1d3c20484110ad6 0x1d3a545cc2705a6))) (q (q (w 0x299282dc3bd0452 0x3d241c48e399c72 0x98c82d8f750822 0x41766138fe31516) (w 0xce43c181f504c1 0x10447a4838d0716 0x4bc399872f1d7a 0x115c24c803f20ba)) (q (w 0x2a2a82ec4ef117e 0x38840304a8b85b6 0x38861de8ebd0e7a 0x18439e873b0eb1) (w 0x15ac7a481d70712 0x38847ba84090822 0x115c24c803f1516 0x1d6682e84ef117e))))))) (q (q (q (q (q (q (w 0xe2c19c8c1714c9 0x15ac7a4809f071a 0x288475e84090822 0x1d640978f410e66) (w 0x115c24c803f20ba 0x9641d383e9117e 0x1d440018132813f 0x3d223accebd1392)) (q (w 0x7c20882610672 0x270c8268d591eea 0x1d624e1c03f025e 0x1e6a3acc4ef07d2) (w 0x8e61d582391d16 0x75c11c8017207d 0x1d6445784090ad6 0x13bc4e1803f1516))) (q (q (w 0x22fc22b849907d2 0x11dc0c18259013e 0x353204fc45708ea 0x41920c1d01f170a) (w 0x9342f342398822 0x1b1c656834a8f37 0x13dc28489b09387 0x4c64d44f781e2)) (q (w 0x4c00d82648a13 0xb6c51b8f689517 0x13dc81e8a8b05ce 0x1c4450e84110566) (w 0xfc05c8fad070e 0x309c45f84570932 0x2a2c3e08cbe970b 0x1f06393803f0172)))) (q (q (q (w 0x1c9a60bc30f0699 0x299264dc499007e 0x7cc19242d585aa 0x3a2e07a8fc29c43) (w 0x38841f48fe70ee1 0x32fc6f74fc388ee 0xfc3e0503d8e5e 0x3c623e0cc270172)) (q (w 0x1c442398411003a 0x1f041c38fad170a 0xfc12c809f0172 0x27e45f84570932) (w 0x1c3c20886cf07ad 0xa2c13247c18e22 0x1b3c2089050970b 0x356281fc70f0e22))) (q (q (w 0xfc097891f03f2 0x11dc1f488bf0932 0x40f282ec45708ea 0x115c24c803f184e) (w 0x27c07080f5117e 0x247c0fb905ca07b 0x22fc22b8c9aa0bb 0x41a632c87109937)) (q (w 0x7e418081f31199 0x41c61828320919b 0x3f0a64dc1f71936 0xfc64d8323060a) (w 0x115c23a88bf0932 0x3f0e01f8e8a9937 0x22fc22b84991936 0x326c81e905c9937))))) (q (q (q (q (w 0x14a04fc259013e 0x10443d34c9b811e 0x1a844e7870b06a6 0x13ec2778f7486a7) (w 0x41762088f18a07b 0x2992839c7a70b25 0x1eaa16bc2df05ae 0xb52841c50709ea)) (q (w 0x14bc41342d585ba 0x3d0413042dd90da 0x288453282d50552 0x41861e8906085ab) (w 0x421e5f382d504bd 0x2992844c0b90e4d 0x11da845c25f044a 0x3402823c475208e))) (q (q (w 0x7dc48f4d01845a 0xe14532508d81ea 0xb94354839906ae 0x3d3468081d90b26) (w 0x1d7c18089c703e6 0x34061f586e686af 0x2ec2847c303197d 0xf7a848c6391f9a)) (q (w 0x110c66a5093812a 0x415601d9054a12b 0x127401e803704c1 0x423c1cc5055a0aa) (w 0x40343e1851315a6 0xfa43c7c7a70f1e 0x1f0e23a84771c42 0x762847c0f51391)))) (q (q (q (w 0x40341cc839b05ca 0x42542c4509783e6 0x1c5c43782dd1a4e 0x4256407886d03c6) (w 0x423e079908f07c2 0x20042218cd51a4d 0x1c5c0f18da10b12 0x14f412c9094a133)) (q (w 0x11cc82883e1013e 0x1f0c079853d211e 0x27c2a285490a96 0x21dc439845704b2) (w 0xf5c6408c668f87 0x415407a80e10e66 0x152c3e181f91302 0x1f0e04f84570a92))) (q (q (w 0x300433c85610f1d 0x11dc26c8e2107d2 0x1e3e173903708ea 0xf8c633c3eb0cf1) (w 0xfb4803508f9392 0x401e81b84d320a2 0x319e5f78c6707ad 0x159433c83eb1801)) (q (w 0x397482a81f30742 0x1e3c173903718ce 0xe822b2c53f08ae 0xb9c2b284730ac6) (w 0x1c241cc456588ae 0x4152633c2e71bfe 0x1e9c3b18e5d212e 0x152463383e307ae)))))) (q (q (q (q (q (w 0x3cc2b2900708e6 0x115c17390370f1e 0x15963e1809f04b2 0x1cca3b1c64717e5) (w 0xc8c1d38e4d060a 0x7e423a84770f9e 0x2fce2078f9c8f1f 0xc8c3c783a7060a)) (q (w 0x1e3e0fc845708ee 0x1894633c303210d 0x164475b84db0d52 0x12742078f1907ae) (w 0x38407a83a50e4e 0x7e482a878f1cba 0x3d9c2894e4d88ae 0x39342398c8109a6))) (q (q (w 0x38472e8a210f8e 0x41543c780f301ea 0x115c3e1856503f2 0x271a2b2c09f04b2) (w 0x1d6c39780f3212e 0x39dc4be80e10e42 0x159484684570602 0x159604f854504b2)) (q (w 0x1d6e1eb90370c65 0x1c8439982d30fae 0xc940fb8e210fd2 0x1cb23e1c321060a) (w 0x18cc13187d705a6 0x12746ff8037007a 0x2724207840b082a 0xc0c37087c31c9b)))) (q (q (q (w 0xc9419081f70d42 0x11dc26c85071c42 0x35623e1c45708ea 0x1a8423886e507d6) (w 0x3d422b831d20aa 0x2fcc84146e581c2 0x3d422b90551442 0x1b942398bf381c2)) (q (w 0x1b963e18457063a 0x39d437383eb0eb5 0x1f746288cbf209e 0x3d472e872f0eb7) (w 0x1f0c23886e501c2 0x1b9c1f58e4c8dcb 0x7cc22b8c51209e 0x115c23886e520aa))) (q (q (w 0x27c2b287c301ea 0x4cc24e46e584b2 0xf5c3a68e4d881e 0x3d422b8e5d000e) (w 0xb9c837400781c2 0xe6273ac50705a6 0x1e9c73a8f9da01a 0x7cc2a5850709a6)) (q (w 0x1f0c372847317e6 0x115c2b2809f04b2 0x1aa43178c668dcb 0x127478c85911d6e) (w 0x1c39383d509b6 0x41543c780f501c2 0x115c37281f918d2 0x1e2b2809f04b2))))) (q (q (q (q (w 0x1cbc5d084fd06ad 0x39dc4be80e11442 0xd5e84684570602 0x1cbc1ab875b08e5) (w 0x9644be80e11cba 0x39dc8468565013e 0x2f1c00384570602 0x3a003c0070602)) (q (w 0x5045c14357828a 0xb940e683a089b7 0x17448068cb68acb 0x98424e82db197e) (w 0x5c0998c7704ca 0x27243bb8003003e 0x152c3d3878d0e92 0xfa404f84d904b2))) (q (q (w 0x1b9622b847508ee 0x40cc1d587990ed9 0x103c24e8037007a 0x1d6e00089c90002) (w 0x11dc26c83e90dca 0x1c04f845708ea 0x1db60c883a08dcb 0x401a3c7ca8b211d)) (q (w 0xb9c3c784730eda 0x1e3e00e89c88edb 0x209c2b2909910e5 0x1aac2dd47c39fc2) (w 0x1f0e3e1880e97e7 0x18483d907704c9 0x1c9c39b8565093a 0x7c482a87210e5e)))) (q (q (q (w 0x354413832d01be 0x1f0c2978457061e 0x743c783e10a7a 0x215c43685490a96) (w 0x319e38b88728f87 0x39d642e871710c5 0x209c27bc0df09ed 0x3f8419681f120aa)) (q (w 0x401e18780d508ae 0x7941d082e50fdd 0x1ae48038ed7038a 0x11cc276849108de) (w 0x3b7c26d500788ae 0x205444988971a4e 0x11cc276853d200e 0x13da26dc85708ae))) (q (q (w 0xcb441681f120aa 0xc3c63388151fc2 0x136c73a80d508ae 0x152c22b87c308e6) (w 0x152422b876d109a 0x27c12c88770a96 0x27c2a286e5000e 0x1b961738dee89b7)) (q (w 0x16ea3b6c7070d51 0x4bc60547c38c06 0x99416d90309817 0x1f94399801f002e) (w 0x152c3ad87a707ae 0x319e1c38fad1816 0x1db6184876d1815 0x9841e183370939)))))))))) (q (q (q (q (q (w 0x1aa4399801f002e 0x152c22b85930eda 0x7c00b8260a00f 0x319a818cef10e66) (w 0x11d423b83e909b2 0xec8194c6788ae 0x1c94098822b093a 0x101c1ef47678ece)) (q (w 0x41ee323821ca0df 0x1eb61c38c0b0f59 0xe6416982db2069 0x4c47fa8a210e5e) (w 0x743b387df0f5a 0x3eb41c38c0b08ae 0x2a2c16d877a8ecf 0x13dc32f8ef50fbe))) (q (q (w 0xc1c11582251fea 0xe1c19e834111ae 0x421e0c8839aa06b 0x9f43b081d90735) (w 0x1f843d486a90da2 0xb4c16d82e5066e 0x4c00d8a8b04c2 0x40d47fa90871e02)) (q (w 0x302c7d6876708e6 0x319c22b854b070e 0x96404f800709b6 0x9862ca87c284b3) (w 0x96213ec3070d51 0x3da12cc2550db6 0x96219bcef10a12 0x96612a809f0a8a)))) (q (q (q (w 0x127401e80372065 0x1d0c3c5876b081e 0x1400080f70e7e 0x1d862078f7489b7) (w 0x39323e1d089093a 0x1dcc3bb878d0e62 0xc009801b18ee 0x5da3e1c4db0f86)) (q (w 0xb7c7b447e19dfa 0xcd45458f1b0e1a 0x1db43548ef5060e 0x1ea411582250fca) (w 0x420c3a383370f4e 0x4204364850b0a0e 0x134c1c9800708ae 0x9f2115c255013e))) (q (q (w 0x1dac77b427d8d9a 0x3bd43a19055045e 0xe4c003845701ee 0x8b4803422f84aa) (w 0xd3a16fd0310f42 0x1d6c16f433582a2 0x115c84090830f4e 0x27c2a58549000e)) (q (w 0xb7e28386c904aa 0x14fc2a18d010f1d 0x384c12a84fd013e 0x1d6c6ac433788ae) (w 0x11cc82786e707d6 0x115c06f80f10a16 0x1d0e12a8007013e 0x1dae09987af0e91))))) (q (q (q (q (w 0xb945078e7304bd 0x1841c48383201a 0x173c2e690331756 0x3d9405d849d0d52) (w 0x152c3d384db045e 0x1d0c36490110f86 0x1dbc22b80070a92 0x27c1c990810e7a)) (q (w 0xb9c6af422f84aa 0x8bc54582d305b6 0xcdc22b878f08e6 0x404404f854b0a92) (w 0x8be3a182550d92 0x1d9c7d6822b08e5 0x27c22b854b045e 0x1daa115c255000e))) (q (q (w 0x127416982db05ce 0x7c00b8e9104ca 0x1d6c5848e8f0006 0x136423a850708ee) (w 0xe4c04f80070456 0x2722117c45704aa 0x136423b822f0a96 0x8ac23a8507013e)) (q (w 0x1e0a117c25508ae 0xb7c23b4337870a 0x8ac117845708ea 0x11d43c784728457) (w 0x8ac12c8876845f 0x98c01b849c8457 0x27cc1868c1e84b3 0x416c637825e85bf)))) (q (w 0x103c7ba874f061b 0x18bc82a8f65093a 0x1b8c37386cd0b4e 0xe4c003809f209e) (w 0x11cc1d38c6904aa 0x26dc22b08ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004302458756177961),(60,92369178460297),(61,1031423831812808851),(63,8412530502476195242009),(66,1121523314164293729),(72,981896878684758151),(78,549707644132965457773498335366),(79,50779349004306307181355049),(82,71333560125763489279221905),(83,810733700538114069),(84,1475820599486753849348),(97,30528587061574419704127508),(99,85222151471236),(103,79172421296209),(104,116010960257179),(113,1823973793681547270),(125,131947905228825),(193,6752183933051188600926),(197,3837386693623106936873),(206,66800826099900788803485832),(215,8228238735114278961292),(218,68725651120160),(220,8412688192243149996164),(277,4464580495180378578985),(279,30226540096645993136242764),(281,2089231806845254059076751080964100),(284,76473265944723364631928903),(300,257517825333517021816880939015),(304,1085497268072390852),(318,563003834994483255),(337,8744747577974843482260),(344,30239925592079),(346,8191061518541202309262),(347,468430992672546863),(356,549711874266452900061037904020),(359,8781474434586324025489),(362,17281140446292341691412265411371122692),(363,1783487578738401321),(366,139103052759068),(367,556722723944793528878353846225607089094674),(368,277325772619590373231051546670),(390,1159778963442092909080234852192434948856422436),(396,14967038156),(410,104465886920839),(411,1819488887966720044),(425,232759931020817705305165422610),(426,30829748429675369062522886),(427,824242854582960260),(432,9224227824150620070045),(433,981889732597473426),(435,124258908332187),(436,14966907031),(437,9335097462319832473764),(457,50779349004302458756079641),(459,14610258207224705490976),(462,62126567981073),(468,3099395315889445421062),(491,224306412503116),(508,1153060606586691772),(512,9335178524913900683425),(521,4058707082415199346758),(524,224854020571180),(525,1013430876867567764),(535,1085494518219399313),(578,66801010733996155004666020),(592,62128916865049),(594,454910295165706265),(596,192970331111500),(612,614085967227608350223638904980),(620,52232909922324),(621,2535600813381431767769752675778581),(626,1008928926440472731),(627,67103352950413652806238343),(635,3431477246561202905094),(644,468396903785209861),(669,1026939476591943827),(690,2751701009),(696,9335178533710866424028),(709,9445746397715736690841),(713,222108194734179),(719,2109620691987370612849340470935556),(721,4021863141561068068946),(751,4868332964280174423327107244474504),(788,309519165997544756920166334510),(794,626466576951970530033482834068),(837,563003284902903825),(875,1017933926403367090),(882,7583752233),(886,1026867447841759257),(912,213856219611140),(913,55528894341140),(914,216055242866692),(915,1992356458997280194564),(916,4169464113549619372064),(917,117661771554950),(918,213858904293420),(919,222652312633348),(920,3318039),(921,224851335888900),(922,959366236768223379),(925,3318025),(928,3252501),(930,3318037),(931,3350805),(933,3252503),(935,3320765255823988736044),(936,3350807),(937,3219739),(939,3318043),(940,16617317571325542482079106699482030086),(944,3763563682484472832006),(945,9335083946570597949613),(948,3252517),(951,3350821),(952,232760837715182410777206243332),(954,3252519),(956,3350823),(957,216057927548972),(958,14646976032994075500562),(959,136903762026582),(960,14905230450026009223186),(961,222105241501740),(962,990910679707459732),(964,14351828127814722674706),(965,213861052039244),(966,216060075294796),(968,1040435979809554582),(970,3219781),(971,3252549),(972,3318085),(973,8560329705973257527431),(974,14646958002100945174534),(976,3252551),(977,3318087),(979,222657145061452),(980,218259904036963),(981,217709342736460),(982,257520243369691249655026991108),(984,3285329),(987,3318097),(988,3318109),(990,807165016497073259030002417670),(991,3318111),(992,1837520330114523198),(994,9445872508950864920789),(996,7674552683927042113669),(998,636377351706831180215142916232),(999,3984965149811403989012),(1001,69218973125751843936706610),(1002,468429891147571241),(1004,125352446599209),(1008,7969714099905478312068),(1009,1955562061586669551620),(1012,1955562061588078952454),(1013,8412530547011919970441),(1014,8560329705973257527465),(1026,8154420226473410658320),(1111,463924093772251215),(1112,8855473083358559150134),(1113,84122774151305),(1114,84122438606985),(1115,99517413433477),(1116,104465887043734),(1117,846776247090651269),(1118,8389378110),(1119,51682885672982),(1120,68726255427661),(1121,6308913214),(1122,46733204037657),(1123,46732935602201),(1124,382835107532316694),(1125,136903760986196),(1126,143617669242663352779558404100),(1127,1071984270166614182),(1128,391843406298685460),(1129,67077793439806),(1130,55313890779555337018843230),(1131,60477300727830),(1132,6308683798),(1133,123710025089228),(1134,8301953676907440742550),(1135,51682885394454),(1136,959353042293014660),(1137,1130524467246309524),(1138,77380587570808037050065044),(1139,34088551882774),(1140,50583374045204),(1141,815235655194001542),(1142,99516071190662),(1143,84122774159492),(1144,10268893316),(1145,45633289560089),(1146,1013428673683046536),(1147,495453140528439366),(1148,119307280253012),(1149,119305065365528),(1150,119307280253024),(1151,119305065463832),(1152,8117540287063797440665),(1153,761192459464155270),(1154,119307280056404),(1155,119307280056406),(1156,1013428677844287638),(1157,60479448473622),(1158,60479448473670),(1159,837769048171552933),(1160,8188051511),(1161,1040449722765156487),(1162,8412724170455587283040),(1163,9261116804849248575636),(1164,7010469897823791005838),(1165,689132662241525788),(1166,9335178522163913654413),(1167,30240126828564),(1168,7382745139),(1169,117108257234996),(1170,84122639433780),(1171,9445872508951536042172),(1172,17181638776),(1173,824256599686299783),(1174,103366241001619),(1175,117110606307475),(1176,959366236432547972),(1177,855784545856962695),(1178,59848580340445931772117127),(1179,77380587633869427754893516),(1180,1153060607526084765),(1181,9445872497403912134830),(1182,108307600261140),(1183,9335025395928627650708),(1184,121510330744989),(1185,15089679859869974413318),(1186,105015844151461),(1187,9445872508950931939516),(1188,9445872508949925167261),(1189,136903761535062),(1190,8781695141206178586793),(1191,1139510223473713300),(1192,855784546259771542),(1193,9297843613625530097688),(1194,7969745628951496278162),(1195,1153060605445120093),(1196,47834460618772),(1197,68010047053911997807755400),(1198,1013428677844189334),(1199,6510305342),(1200,116010759012502),(1201,1139534415481462938),(1202,77380587521269540660576461),(1203,139103053660317),(1204,46733808001044),(1205,9335178533710127866013),(1206,563003286043754525),(1207,534855084593347409656545460358),(1208,77380587593332631719485609),(1209,51682885484566),(1210,118207768879236),(1211,1139511323186667668),(1212,100615582834820),(1213,1121517267924459668),(1214,3691421716),(1215,8389402653),(1216,55528894308372),(1217,117110136283270),(1218,117107988676660),(1219,136904768675993),(1220,959350843269759108),(1221,117108257235078),(1222,62126568054816),(1223,62126098292768),(1224,1024092),(1225,3691380768),(1226,3691397158),(1227,707149264137011332),(1228,86321931657350),(1229,7969754636151019479173),(1230,1135039063399112876),(1231,67707742001203571661652110),(1232,5570469908),(1233,83023128215684),(1234,1810557),(1235,201766424133708),(1236,33854018585810625662386222),(1237,33854018585810625662386239),(1238,563003286044188704),(1239,463924093772029993),(1240,3320765255821304053764),(1241,2140029502323630850052),(1242,76171182117838041390874820),(1243,76171182140357687318487176),(1244,139104932995304),(1245,139100905971886),(1246,76471236595698683505442950),(1247,110621214004751794283593791),(1248,7748456756011550802067),(1249,1130504123730542686),(1250,100615448477828),(1251,3691421732),(1252,3689754181594427990020),(1253,100617461989524),(1254,53332153090118),(1255,6308741171),(1256,139102919516317),(1257,9335097462319832735908),(1258,141304224751728),(1259,34088551882790),(1260,139100905914525),(1261,8191174119527472611470),(1262,633901773527709959895014596805),(1263,468429892288651341),(1264,100617461874836),(1265,99516339626118),(1266,6308741179),(1267,71335183677961888196108370),(1268,3837377660034230853670),(1269,4169419053361002782758),(1270,855784546058444950),(1271,1139511323186667653),(1272,53332153114694),(1273,8389492828),(1274,3691421734),(1275,1139534965237235890),(1276,53332018634781),(1277,53332622934041),(1278,8855464076159572877366),(1279,8389402709),(1280,1153058409375523029),(1281,6510067737),(1282,12818587673),(1283,6235706647277745545350),(1284,117112149426308),(1285,11275214897),(1286,11275214880),(1287,68727664943149),(1288,92366560829465),(1289,1450016),(1290,9445818464106941382688),(1291,563017031214415921),(1292,120411020517526),(1293,508960090515308561),(1294,51681207705638),(1295,113260906021007),(1296,218254266122244),(1297,50583239548948),(1298,414377898519330841),(1299,75868175800576053846638739),(1300,53327991832584),(1301,8191210155471317213334),(1302,131956697178221),(1303,103366375415941),(1304,116562259910788),(1305,1017933926738911410),(1306,584377824689863841435209760933),(1307,201764276387884),(1308,83015275585556),(1309,563017029805252677),(1310,127005875298344),(1311,855784546192687254),(1312,633901773527669425848832401556),(1313,127004800630824),(1314,103366375415972),(1315,98961750958101),(1316,69823804956922690162450582),(1317,99517815898244),(1318,1040433780048076967),(1319,16040583290),(1320,382836208453320729),(1321,95669055627419),(1322,125350030385157),(1323,1031424932129906845),(1324,130306356584580),(1325,130306356584585),(1326,1044961022798503973),(1327,8254824468),(1328,563000536660877337),(1329,563003285439946777),(1330,217707194990636),(1331,563009333559468052),(1332,68726725247027),(1333,563009334029361220),(1334,103915996954781),(1335,8560320698775009263749),(1336,8389361747),(1337,68725651447876),(1338,16107503665),(1339,9224371956933029675165),(1340,436895897662758932),(1341,116561924366501),(1342,508962286787174438),(1343,53332421550148),(1344,100063141765152),(1345,85767611424789),(1346,382835108740366361),(1347,756695457309204614),(1348,99517749108884),(1349,468400752277233669),(1350,436895898602283028),(1351,9187523506980572004504),(1352,436900846605959197),(1353,391858252256043033),(1354,60151070112832410555760727),(1355,391859901523484697),(1356,122602056810528),(1357,7583637536),(1358,68725986992148),(1359,108308070047826),(1360,247720521641435143),(1361,113263389155483),(1362,4501510013224797978668),(1363,238708374114467845),(1364,14362091615),(1365,139103053717710),(1366,76473450434678256271859860),(1367,47833453846550),(1368,999917878962200726),(1369,16106463264),(1370,108312969494662),(1371,8117414157133615890579),(1372,62870636653085369849487502),(1373,8389361715),(1374,68725651185684),(1375,1044931881580167208),(1376,117110270566547),(1377,104465886789683),(1378,72845455256526777146785932),(1379,8449599696438547349637),(1380,959367336481177747),(1381,136904768659609),(1382,71335183677961894102401192),(1383,1126024165952250003),(1384,594278926303732231058777817224),(1385,46732801359901),(1386,999887088206897294),(1387,33854018585804027250196524),(1388,68725987065885),(1389,109411541114962),(1390,2751725585),(1391,9298019300196190748820),(1392,6678527591935158329478),(1393,136904768168020),(1394,104465887019161),(1395,15905824860),(1396,8389378103),(1397,68725987008567),(1398,1153058409375604889),(1399,68727664943205),(1400,67625669918740),(1401,5111761501465225093726588064071848),(1402,136904768757913),(1403,990910679572062229),(1404,68010194893611054185111712),(1405,972895731307806868),(1406,3221463065),(1407,68727664713757),(1408,2109620692289712716710386317246500),(1409,136904768676053),(1410,4058752127208035762198),(1411,6715317451105014849557),(1412,562997787881611284),(1413,140754200305879),(1414,1153060604975915181),(1415,7674633757517434462344),(1416,67077793439838),(1417,562996688168656916),(1418,140754200305877),(1419,136905372786913),(1420,1044962122512515238),(1421,1121523316177813670),(1422,1013430327178879174),(1423,972895730301067411),(1424,118209782145156),(1425,8302003222551192674454),(1426,98531217857769513719308294),(1427,495453140528439334),(1428,8389304349),(1429,9445872508951535780027),(1430,109413689344135),(1431,131957435981998),(1432,4095641104608263618604),(1433,8781695141208258961583),(1434,972869339471618183),(1435,62129320009766),(1436,7969808689242353901701),(1437,508963939410296894),(1438,633901771608996330661837840452),(1439,8389509214),(1440,77380144799411771631329440),(1441,9445746394417134698656),(1442,77380144799408473029337248),(1443,77379554463061318959366301),(1444,1040455769877504071),(1445,576949881743031782161245421718),(1446,972865490711134341),(1447,136904701681880),(1448,1153058409979633880),(1449,1121528813870391512),(1450,846776246755106969),(1451,138001327235220),(1452,77380587354613805667205188),(1453,1040435979809603759),(1454,1013431976379195575),(1455,103366240837765),(1456,8117414171977224265876),(1457,126451958226985),(1458,9445872513900143747260),(1459,1044962122310688903),(1460,7969952822025031950489),(1461,124807187701924),(1462,124806717800596),(1463,968391031027835033),(1464,1080989263015518249),(1465,1040432131183132807),(1466,8191210148874247389329),(1467,1135011021691650204),(1468,68726725189661),(1469,1031423832416747653),(1470,9445746397715736297553),(1471,131403921899695),(1472,100617462079638),(1473,9335183005420965167254),(1474,4021858607171692167176),(1475,959366238378991749),(1476,508966138500931632),(1477,131951059410985),(1478,77681785940487368946647176),(1479,999899734335553686),(1480,544992186539229222),(1481,1139540462862303355),(1482,1080961229026295973),(1483,6494006103054195196039),(1484,954848893111279751),(1485,104465887043719),(1486,9335065929974743187604),(1487,9445746396616224669791),(1488,562996688168853533),(1489,1071984270167023814),(1490,7969952822021810364549),(1491,972878135564640404),(1492,77380587633865579531305157),(1493,8389509182),(1494,131949516365865),(1495,1130533264211607716),(1496,77380587570812985120686244),(1497,9445872497403912110252),(1498,125355601207437),(1499,824258248953725061),(1500,125352446664809),(1501,9298240002412830990441),(1502,1080990362527146085),(1503,824251651749724292),(1504,77380144799411771899838671),(1505,66498890031610683836121220),(1506,42540427933789595742189732397735125202),(1507,55528894382121),(1508,9445872506201682968733),(1509,121502545199136),(1510,990909030103941189),(1511,563012082606710825),(1512,1121514510957051925),(1513,6308716599),(1514,103366241173637),(1515,76472970819332340091953300),(1516,4612172464368527310884),(1517,3136320334185749331972),(1518,55314923963856646805159944),(1519,508960089911697440),(1520,1080994217999302821),(1521,46733808017428),(1522,140754200223957),(1523,31131979875570177766735876),(1524,77380587534779238151790760),(1525,752158315597078564),(1526,1787959290313760772),(1527,1837530776884428881),(1528,15053052131384536842321),(1529,1130533264413204676),(1530,4169459613798752714829),(1531,1130522268155822230),(1532,144131132672245765),(1533,495452590638030889),(1534,3173083187703512612868),(1535,118209647976595),(1536,37480722248671019093557292),(1537,10470006881),(1538,15053052124237241425952),(1539,8254840870),(1540,81919321194564),(1541,47832917008403),(1542,34088551653395),(1543,1117018059497611305),(1544,8560329690577946525758),(1545,53332421115933),(1546,53332421550112),(1547,100617462005910),(1548,4501460462632102674469),(1549,1080994217999442092),(1550,45633893752854),(1551,4501496501875354673202),(1552,25389360799403214108672004),(1553,1026918033095172228),(1554,887303695062114436),(1555,770107),(1556,125358017388709),(1557,9445872501803636400285),(1558,139103053717532),(1559,3837386691973973729321),(1560,8117540287063797440669),(1561,8412562074958963245224),(1562,8117540287063797440645),(1563,9335137994716411764893),(1564,62129320009798),(1565,34155991781788153232621605),(1566,3691388975),(1567,247725470047715335),(1568,121501739794452),(1569,53199119357155448965939336),(1570,53199119357155448965890183),(1571,508966138500931664),(1572,8389533797),(1573,68727060865116),(1574,990910679573217301),(1575,972895730905170070),(1576,8389361723),(1577,14429642884),(1578,8187682863),(1579,6308634671),(1580,8523251546600273993878),(1581,16783410223570450732354050534322413591),(1582,4132476041012858945552),(1583,468430990793433129),(1584,19042574141505591390339090),(1585,1139542110049312935),(1586,807173781578177826368549961734),(1588,563007134804648013),(1589,14942367147398458343440),(1590,468430992672219143),(1591,468430992873758767),(1592,382828510462550021),(1593,486445941273698340),(1594,30528771529027799841030148),(1595,727940178934492589958258294790),(1596,3837386691975785865248),(1597,217709812637772),(1598,486445941273698372),(1599,1513271053555212304),(1600,468429892825489444),(1601,2515249074903823188992562502352900),(1602,77380587498732848476881044),(1603,37480832969669508069965873),(1604,307042983687456031321362907180),(1605,3837377684775725842509),(1606,544992186538844167),(1607,990910129817288852),(1608,1564704),(1609,67076719501344),(1610,68727664844845),(1611,483360),(1612,36875816571962240474120224),(1613,7305658333200229924999),(1614,4501496501875354517541),(1615,37782953708079925550268453),(1616,122405252013124181435760646),(1617,414377896640176147),(1618,1126026915805282482),(1619,3837377657284981891077),(1620,8523220018652223955007),(1621,8117535783463230546077),(1622,12818792542),(1623,968378385771675814),(1624,972895727079120967),(1625,77380144848943668064821359),(1626,563005484933095461),(1627,7382483003),(1628,68725181653069),(1629,33853944789827131569438764),(1630,32946549363266367393218604),(1631,222105241526313),(1632,1139527815861141661),(1633,3221610528),(1634,8892375605650314944687),(1635,70126220933327874010955926),(1636,9297978721614351212598),(1637,752158315127275528),(1638,3468393252709913182252),(1639,1139540462862303419),(1640,1085494517078286505),(1641,468430992873914404),(1642,139105066926284),(1643,16040018014),(1644,72845455265533976401526924),(1645,549710667369743584149977751590),(1646,999917878961037335),(1647,633901773564580931693564182716),(1648,70126220951332925597876358),(1649,222657614962764),(1650,9335178522162772680869),(1651,8523395679932774531204),(1652,66498484090639526938181777),(1653,8892267488468502978700),(1654,127005875388591),(1655,959366238379032733),(1656,6493974569610130817159),(1657,131957436063918),(1658,3837386693622704234528),(1659,132503634845865),(1660,130307430326404),(1661,1468220762757849127),(1662,33853944789819434383802372),(1663,8560081976655523119113),(1665,468430992672694351),(1666,7674638256168252850309),(1667,3020161041),(1668,855784546461147305),(1669,10773389459995748507652),(1670,454914145603756037),(1671,123709890928846),(1672,140754200223897),(1673,33853944789819433645621292),(1674,515044718053547161499015979150),(1675,53332622876701),(1676,100616454529047),(1677,846776247694631065),(1678,67102983767830900373586054),(1679,68727060881502),(1680,139104932864216),(1681,139104932864153),(1682,9335065929974743072916),(1683,9445872513900143747292),(1684,1035923583082487945),(1685,4665489063924366846413394807013524),(1686,69521536635570077949935753),(1687,123709488251033),(1688,8560320698775009042565),(1689,7969817696441138839687),(1690,8191327264458147291289),(1691,8855464068462723014696),(1692,855784546259615879),(1693,131404995559591),(1694,7969808679346279424133),(1695,689131017068421252),(1696,139104932995288),(1697,7969961814377993674887),(1698,69521204589670402033369222),(1699,1035946675980648595),(1700,972865490711019655),(1701,118757524643975),(1702,62129319952446),(1703,7969961801733609947271),(1704,1049447026616762533),(1705,972865490711117959),(1706,972895727750684820),(1707,8560320682280187363476),(1709,68916630855267512113897604),(1710,8412530547011919970436),(1711,170159794680888893517279396277448190820380),(1712,9335178527112722612397),(1713,8892375604550803300525),(1714,140754200436967),(1715,9187550532977523703905),(1716,1062977070912282788),(1717,140754200436965),(1718,5903665252851260727429),(1719,1121526065091354820),(1720,6457112614906776092808),(1721,100615448576132),(1722,12282159236),(1723,972895731307823254),(1724,9187519006128649724039),(1725,139104932995301),(1726,1121527164602982497),(1727,140754200355045),(1728,508958440778506319),(1729,9445872506202488479932),(1730,1031423832416821381),(1731,7969961830873688367239),(1732,100617260679303),(1733,508966138433806372),(1734,990910679573217413),(1735,1135037410910355612),(1736,887312492832915590),(1737,238708374383042582),(1738,53327991848980),(1739,66498779337639292866560134),(1740,436895897662758937),(1741,53332153114653),(1742,8818543570815791923350),(1743,8302025742199402438809),(1744,76473450434700800018350225),(1745,1031427680908943508),(1746,8302034753247350358097),(1747,8191295734861366821014),(1748,9445872502353392214173),(1749,9335178530960543547549),(1750,544758906216522944908151144581),(1751,9335178538108174377117),(1752,972895731106570390),(1753,1121518367436087446),(1754,3210116305032505958425),(1755,761192459732680849),(1756,972894631594926228),(1757,34087612186641),(1758,8188182583),(1759,1153058409308528856),(1760,8302007727800557535380),(1761,999917878962176135),(1762,8302007728900203028615),(1763,999917878962151559),(1764,1121518367436087431),(1765,1121528813937500376),(1766,1121528813937500375),(1767,9335137996365948010660),(1768,9445746397716005191837),(1769,3691397142),(1770,3691421718),(1771,5192923331458787924176897320853652),(1772,1139543212782297220),(1773,9999654962),(1774,8191322758109539254407),(1775,1139548704904274066),(1776,1139528917520195737),(1777,1130525566757953671),(1778,549493036112338997),(1779,4160987161),(1780,990910679572709523),(1781,1044962122512498852),(1782,15944596504596),(1783,450608),(1784,1153060608667254995),(1785,9445872495206566863053),(1786,8302034751047790600349),(1787,47832447229977),(1788,1135039063399170237),(1789,999919528296767623),(1790,136904701575337),(1791,508967238012370985),(1792,636377653938286083874718392489),(1793,9187469458837173674137),(1794,72845344589573134576918664),(1795,126455112474729),(1796,9999671349),(1797,1062977070777794597),(1798,77380144848956864486310063),(1799,6509953053),(1800,6510067741),(1802,990910129817165977),(1803,972895727280881800),(1804,824256599484973119),(1805,999919528296767638),(1806,100616455241875),(1807,8560329682331811217544),(1808,29140078370836),(1809,9335137994716412084412),(1810,140754200207513),(1811,126457663250599),(1812,9335065929974743187652),(1813,1040432131183288470),(1814,959366238378950809),(1815,1013428673683046548),(1816,972885831676248197),(1817,12012920852),(1818,139104932995303),(1819,76473745654667421699965096),(1820,30829748465705265861550086),(1821,1031424932129874068),(1822,423386197419933721),(1823,707149264137109638),(1824,1121528813736091801),(1825,131957436039345),(1826,1031427681311695017),(1827,633901773564598946092073427101),(1828,1085494515534733448),(1829,47834460635158),(1831,3320765255824324354092),(1832,1153058409375604949),(1833,1035953266741813289),(1834,727940178971584252433408524294),(1835,1040457421293019305),(1836,959367338091905181),(1837,9335115471767049961629),(1838,1842018980395655174),(1839,68725986992196),(1840,76473782494107423842164917),(1841,84023517582450822507331602),(1842,9445872513898734149806),(1843,6973648475517619445893),(1844,549711270947254737214635131022),(1845,28110661563310171893194758),(1846,8560068465856640852101),(1847,8302034750497363517593),(1848,8449626711987856973988),(1850,9482765964655509372982),(1851,391858251249369095),(1852,1468229559052197894),(1853,53332152868886),(1854,100617260572735),(1855,100617059377302),(1856,1067410293070250020),(1857,3006791),(1858,184665178586120209),(1859,116010624778388),(1860,9335097462319832539309),(1861,25691666153874806527926278),(1862,68726859505751),(1863,563003285574426644),(1865,70126220951341722831732870),(1866,6752269527285920596103),(1867,574474002033391384641664237702),(1868,1121528813870293145),(1869,594282856124500891624589729940),(1870,75264340174670879870623957),(1871,1130524467044843668),(1872,7674633757517434527889),(1873,9445746396616225054880),(1874,53882177339442),(1875,307037240588872628475169177628),(1876,53332488675353),(1877,436896998047211552),(1878,8523251546599468048471),(1879,9335047913376136339613),(1880,77380587593332632860598448),(1881,1139534415213011092),(1882,544996034964398118),(1883,544994935452770340),(1884,34087612129297),(1885,454893802491289620),(1886,1837521980522930254),(1887,83572547723273),(1888,4464575992129231691817),(1889,5192923328738667914020240177209492),(1890,454892702778163205),(1891,3837386660635610390535),(1892,564568668108900889777277214868),(1893,139104932995241),(1894,454892702778335252),(1895,5192923325111484595281535060820136),(1896,121510263562405),(1897,47833453633555),(1898,140754200436905),(1899,5192910944804581875748044407046296),(1900,128106796458149),(1901,391843405828882440),(1902,131957436063921),(1903,9445872508950931742893),(1904,139103322218702),(1905,423386199231766547),(1906,8560113501852780404871),(1907,954862087519248519),(1908,255042852133805447216663412740),(1909,17115717215089039464917264092310323204),(1910,4169432590551519699012),(1911,67103426665348848495566983),(1912,47832447107091),(1913,563017029335531597),(1914,15717068780756244143063044),(1916,7969961813278951940243),(1917,131956697145449),(1918,84122774061188),(1919,131947905556497),(1920,26296165952668867930267652),(1921,9335178530961348853917),(1922,77380144799411770892746909),(1923,508963937866604583),(1924,1139534415213011140),(1925,103366375415956),(1926,3020103697),(1927,9298280541413258731673),(1928,999917878961823879),(1929,8191327264458348617881),(1930,7382720599),(1931,8302034716959037333646),(1932,3763487110841554223108),(1933,3505273228957730586668),(1934,1013429776953213073),(1935,123709689569425),(1936,1022438075987951764),(1937,53332622811168),(1938,1139547611097530584),(1939,136904567357609),(1940,977398225181523992),(1941,8560113505701406646407),(1942,1121524411662123108),(1943,76473044561290229835415580),(1944,1121515609998917656),(1945,30829305680793252013326340),(1946,8486529194685113376822),(1947,191870819483724),(1948,2271870064389685977445135959834656),(1949,8781695141205171814550),(1950,1071983720276615337),(1951,9335183005420361162902),(1952,885524789128048197636),(1953,30224768984008543076139012),(1954,7969754634501483577489),(1955,17531416839961858464342022),(1956,60478978646078),(1957,139104932864215),(1958,222105040134176),(1959,4058752127205888016406),(1960,999917878961954963),(1961,1044931881915957381),(1962,1153060608667254963),(1963,7822122094977765023765),(1964,71939646596761015184359593),(1965,29017651170518961356374044),(1966,67103352950438941372235908),(1967,30225101070441715888963590),(1968,103915929854108),(1969,8560329705974398263431),(1970,15717068780757343856017412),(1971,1783478785128718412),(1972,13503521126143398363185),(1973,68725181423645),(1974,1031423832416788613),(1975,8744770122914773704864),(1976,117661570228361),(1977,1071984270166999175),(1978,3763541157889266212870),(1979,972865490711109768),(1980,463904850171043881),(1981,222855504085979446974875844612),(1982,68727060881470),(1983,382835107062530056),(1984,240188478356786131135161884676),(1985,499951789131743254),(1986,7969952794534355206277),(1987,3837377660034230853640),(1988,1071984270166507591),(1989,4827785482278566801817606686490711),(1990,16845226078),(1991,6235720159176139391109),(1992,423386199232012307),(1993,7896134314484615553175),(1994,123709488275609),(1995,8191174119526801457185),(1996,8191250685120124027015),(1997,53330005327897),(1998,27112374316),(1999,391851654649405465),(2000,9187491977934352736390),(2001,9335065929974877429893),(2002,8191327264456335212694),(2003,1013428675696337032),(2004,104465886920857),(2005,104465887043750),(2006,468430991934283817),(2007,10805035056),(2008,33551012259561783922475052),(2009,31131795439656287464644612),(2010,3763500621640436334596),(2011,3837161484502867968005),(2012,824256599484260375),(2013,53330475089945),(2014,161082346160172),(2015,68726725238869),(2016,122599707697190),(2017,25692293347692855265779733),(2018,1024108),(2019,60479649800247),(2020,68727060881463),(2021,309518561313305554164793163820),(2022,11073396756),(2023,34156176249234388490338350),(2024,8523409194030259167385),(2025,126457663250575),(2026,569519521424225365397653946518),(2027,810742502202318997),(2028,3959857188),(2029,67077122302031),(2030,8302003224201131196573),(2031,2109625644049131898388847865774084),(2032,1139511323186667673),(2033,468429889603969032),(2034,382819713698390024),(2035,37936708091909),(2036,3837377684775725506565),(2037,4464575992130506661895),(2038,46733808017433),(2039,901179),(2040,143617668984422448746939432964),(2041,508966138500743209),(2042,7583809577),(2043,1842020078028251140),(2044,8389492795),(2045,13429788191944442781740),(2046,7583809581),(2047,108307734503444),(2048,423386199433338905),(2049,123615875099830626728206356),(2050,698235057715145910116499554322),(2052,79790764481689888984449028),(2053,4612235519711716900941),(2054,27112497196),(2055,4464575992130507022343),(2056,563017029469773901),(2057,7969880736940317376645),(2058,123615875158381819930509316),(2059,8449599696438547423365),(2060,91813382119446),(2061,5030592243528567699611490844876950),(2062,554003234286264358),(2063,508963939410493478),(2064,279253417023840293),(2065,212944427136656475319624056836),(2066,116561924366473),(2067,55529028624425),(2068,53330475032593),(2069,34155991781796400778092585),(2070,83817850789221441967277426798612770620928540790718482),(2071,391835709247488007),(2073,722988418703555085364703068164),(2074,1159777600983295795204178598695408033406820370),(2075,508963938873499696),(2076,252566972055261712116812529670),(2077,62126567923729),(2078,30831187487404843432730630),(2079,307038147430851821684124008476),(2080,3837377657284981858309),(2081,2535551292757471994022945009885188),(2082,26389956976661),(2083,30226281806164425760096260),(2084,463918595878076423),(2085,123616465476733266517180420),(2086,3689691126247949672454),(2087,8389353557),(2088,37480242601799905253621788),(2089,68725785616455),(2090,3837314625581896466439),(2091,68725315878991),(2092,123710025187532),(2093,2089311044680134223620899460161575),(2094,4095636590559383044100),(2095,2515271359638251137185177799819268),(2096,12839492374438441771036),(2097,27112341536),(2098,9335115471767988977758),(2099,563017030409166885),(2100,62128715710511),(2101,17531416866987303042596868),(2102,117270416693095596282044460),(2103,14631403599),(2104,3556933651),(2105,3763586205431351590988),(2106,16617276999079299553541270503644381204),(2107,222104637480992),(2108,310765968152494085),(2109,76473302878739515617616004),(2110,3689740674640413638676),(2111,463909798443147286),(2112,1837537373819953237),(2113,1783494178157273166),(2114,222105241460768),(2115,51131451678741),(2116,1992356458997481521156),(2117,980479945325401194999694303268),(2120,633901773564567414845756317716),(2121,119860458823823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695898,get4 s2695898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c7f4859118ed 0x1b3607b80010026 0x1aa4185830d0f05 0x16442d586dd0c5e) (w 0x1cf636e8c1e861b 0x32fc207822704b1 0x1cfc3a2878b0e5a 0x23a2113c0f71dea)) (q (w 0x1a74370425989b6 0x327c2d444db8b56 0x1b32396c591061a 0x3dd2366c7410eea) (w 0xc3600287a7061a 0x127405f873d0dc1 0x40e2186c6c9061a 0x1c3418580bf1662))) (q (q (w 0x7d42d0900d0d52 0x1e9c3648457061a 0x134c1158c690a96 0xc2e0028255013e) (w 0x2ec24e872d1ee9 0x1418584770172 0x31a42a587a708ae 0x964185c4d30456)) (q (w 0x4152186c255013e 0x11dc1d38a2120ce 0x1b243d5830d0d9a 0x115c12c84d30a96) (w 0x31a41c98007013e 0x2992186c2550456 0x28841cc825f055e 0x169c317905505aa)))) (q (q (q (w 0x11cc37380df01e2 0xc342858c511612 0x954115839308ae 0x954185809e855f) (w 0x115c727902c8617 0xc3611582af18d2 0x18bc13e82d52115 0x2f6416aca210b3a)) (q (w 0x37c0788cb520aa 0x115c23a847304b2 0x8ac15782550726 0x169c82a82d484b3) (w 0x8941c282b885ab 0x299465f8417082a 0xae6510872f2106 0x9f415c81310f59))) (q (q (w 0xb5426d81f50b42 0xabc1c98457074e 0xc2c12a809f0456 0x40143bd41f584b2) (w 0xe6c0ec875d0ea6 0xc34207849d0672 0x410428482d305ca 0x415435285911dea)) (q (w 0x13f41c980070b5a 0x142c12a809f09a6 0x115c0fa84770616 0x188431786dd055e) (w 0x89a13ec2590456 0x9f400d8c9f060e 0x31a400383930c5e 0x142c12a809f09a6))))) (q (q (q (q (w 0x7d423b82590616 0x29ac11582af08ae 0x27a0fac22b03ea 0xb3a113c2550a8a) (w 0x92417882598cc6 0x3fcc4dd881b04fb 0x7c42d388190662 0x10fc3f790551fd6)) (q (w 0x201c06f85651442 0x202c40a880d17ae 0x1ecc3d583a70b32 0x11cc1d2854b0f16) (w 0x11d406a88770a92 0x7d4113822b08ae 0x9541c9809f000e 0x5cc0f087fe855f))) (q (q (w 0x50441687eb0aca 0x95442e830f1fc2 0x288406f88268573 0x3f8419681f120aa) (w 0x1eac1d38857061e 0x152423983a50a96 0x115c23a80d510ee 0x95404f81f50456)) (q (w 0x954003884d055e 0xabe0fa887681bf 0x201c1d28c0917ad 0xb5640a859920a2) (w 0x7946d0902b1035 0x205416a85650fde 0x8ac29e839308ae 0x134c276822703ea)))) (q (q (q (w 0x95404f854b01be 0x190438f42d5855e 0x26ec14286ff0e02 0x6f41c8838f1bbe) (w 0x3c0f0808f0382 0x159407f810f0ffe 0x3f840a0882d0572 0xae627686b910ba)) (q (w 0xc2e4128aad10c5 0x11dc7f980d51396 0xe944ef83ed03e2 0x27a186d0511902) (w 0xce612a822b2056 0xce44398da10ff1 0xae4186856503c6 0x166429e845705aa))) (q (q (w 0x13b411381f50456 0x27c2a580df09a6 0x1c42682af04aa 0x3dec3d640df84aa) (w 0x152411583a7074a 0xe1c605809f0a96 0x3202157c0df04aa 0x421c8288f010036)) (q (w 0xabc2398477206a 0x152c1c38fad1816 0x115c11380df0a92 0x9541c98007013e) (w 0xf5a003c1f50456 0x11cc06d83a52096 0x27e22b8d0d08ea 0x39da06fc0ed08e9)))))) (q (q (q (q (q (w 0x89e72e81f58602 0x8ae10886111aad 0x1844106863d0b79 0x26473481c0855f) (w 0x3b440642b9827e 0x89a186c84b05ab 0x1a8418f422788ae 0xe4e371881e8673)) (q (w 0x1fe220bc0071079 0x37aa26dc17300e6 0xa241cc46cd8c0e 0x8da36ec31f1ebe) (w 0x3b4428472d8b9e 0xce4371473d902a 0x184431c85c28e83 0x1d1632283de8e87))) (q (q (w 0x202a3a9c6470df9 0x1d6e053880701e6 0xfd43aec1df0b11 0x19323b3c6fb126e) (w 0x6a438080810106 0x1db64fc88268ed7 0x1e3e42680f3104d 0x1eb60ed81e31059)) (q (w 0x1ebe0ed81e10fe1 0x5040b98a070591 0x1f0e008800e8f67 0x1b322d8c6210b61) (w 0x48c72547e58422 0x281e45d800e93bf 0x6cc4ec82ed0155 0x29ae03e81a10352)))) (q (q (q (w 0x59a556c0930155 0x514499405780ae 0x30c096907c9267 0x68c0408a528187) (w 0x1aa2529c9d90352 0x844522472d8e5a 0xe441c7828497af 0x3952604ca5717b3)) (q (w 0xfa423b4c1f8b22 0x1abc108876a98cf 0x1dae1bb832b0662 0x406a634c2091489) (w 0xa8c3804c8183b6 0x327e0eb8a1a8547 0x1c0a65acfc30931 0x38ec4494d018532))) (q (q (w 0x2c1c4064d5790a2 0xb260c282c8960f 0x201a6acc9bb0dfd 0x169c8234da193c6) (w 0x1a84182801f0dc2 0x115c190832508ee 0x384e0ff831e9bbf 0xfc726c0ed1d15)) (q (w 0x762739c4991c9f 0xe9c4d840a38146 0x26c61878e2a83b3 0x2d864ec8b610509) (w 0x1acc3f64e77854e 0x10241eb4e919c56 0x15ac60a8f231fee 0x3bd62a2815b01d6))))) (q (q (q (q (w 0x82404586af1239 0xcc40d4832b0ed6 0x3fdc840476b9176 0x3bde00380c2923b) (w 0x1cb27bdc2410669 0xcf419f8707071a 0x26ec5ec8950871b 0x5ca7e1c3750e5b)) (q (w 0xb22802c06b027e 0xacc11b42c98272 0x235c1a085d1200f 0x1e8c1e1501b870e) (w 0x104815c2370eee 0x235c1a085d10566 0xe1c2a58457093a 0xacc815502d800e))) (q (q (w 0x1c4450e84110ba2 0x126401f8007070e 0x4052815c8bf08ae 0x1c22b8471074e) (w 0x3ac3178202a063 0x40c423b85a90b5a 0x26c444a809f0b22 0x42043b78bb71aea)) (q (w 0x152c2a4800708ae 0x80e2a284171aae 0x3c2c5448d750e59 0x40d6187872d976e) (w 0x105c81a82031135 0x1dcc80d42038a8a 0xd0407580410e4a 0x4b477b8a97181a)))) (q (q (q (w 0x2054101885d070e 0x1cca101c545000e 0x41d280dc0db01d6 0x15244749035a062) (w 0x1b2480884572102 0x272462882dea073 0x40e406d80eb08e2 0x115c840854b0a92)) (q (w 0x1e0216fc6c92022 0x27cc2ce86a90176 0x7423889c918a2 0x3a2cec7a70d92) (w 0x52c20b8781976e 0x342a5dbc85702a2 0x16442d685a90036 0x29b2685c8171032))) (q (q (w 0x6140ef81a3171e 0xd41df87811062 0x13b42858d0b2036 0x1c22b859d08e6) (w 0x80c2a585490a7a 0x42043b786c92022 0x410620b89b11c76 0x1ccc05b892b0f01)) (q (w 0x205c40c83a7077e 0xb7c4d88e3b061e 0x420420b904108ee 0x215c5db8457093a) (w 0x1dac38b8b5885bf 0x25423c0c3770a5e 0x207a495cf7b138a 0x20c2396c30f0e5a))))))) (q (q (q (q (q (q (w 0x26c45acc8a712ee 0x228c4bb882e976f 0x209c4bb8876a083 0xf5a833c72d01ce) (w 0x11dc47483e9206a 0x40d622b854b0a92 0x1cb481a9067082d 0xb7e20b82df10ae)) (q (w 0x414480a81c920f1 0x23a423b83e907ae 0x16743b78d0aa06b 0x152400384572102) (w 0x1dbe36490110a96 0x38ec3b780eb1239 0x215c16f81231362 0x323460f476f882e))) (q (q (w 0x243a60fc8171032 0x29b40d18331030e 0x38ec41781df171e 0x307c48e83a7030f) (w 0x2c2427690810ef2 0x115c3b788e908ee 0x125c101853d000e 0xb7c09189b11c76)) (q (w 0xe6a0d1c41710ae 0x41045ac88f70e12 0x40d424b815b01ce 0x38ec4d881a30e5a) (w 0x115c16f812310ae 0x15242a28417000e 0x19746af41a38a96 0x29b419742039efa)))) (q (q (q (w 0x40b4096880e85bf 0x9046c441a38346 0x1dbe4068da1061e 0x247622b903908ed) (w 0x17042c78e5510e1 0x295410886e10c3e 0x215c7fb830f1c56 0x247409184970256)) (q (w 0x1c3648b090ede 0x1e9c3bb83d70746 0x152c2a488e907d2 0x1dbe22b80d508ee) (w 0x205c0628fc317ad 0x11bc00883a7023e 0x7248018162923b 0x15143b79051101e))) (q (q (w 0x152447483e907ae 0x115c06a84770a96 0x1dbc77b880e8edf 0x68e20b81a301aa) (w 0x16723b7c6590e19 0x1676364901108ae 0x2ee00280bb18c9 0x400d8cd30785)) (q (w 0x38ec43780bb01ee 0x26c205dc15910ae 0x2ec24e4c1f8282 0x152c3c6879f0d92) (w 0x407b40bb8a92 0x142c05d80b90266 0x105c22b859d08e6 0x1b24808854b0a92))))) (q (q (q (q (w 0x56484087510e8e 0x5040c340bb8346 0x307c43841879aae 0x240e48181728b3b) (w 0xefc39980b70282 0x3a540c383a70b3a 0x1eb422b849d10ae 0x209c164800e830f)) (q (w 0x5cc0388c1f80d6 0x13b43d681870246 0x2ec47484771612 0x151429e84572102) (w 0x3ea205dc1a3082e 0x26ec11d818797b2 0x215c1878f0b1512 0x68c05d8c6590ee))) (q (q (w 0x2c2441340bb882e 0x229c4dd8bd69613 0x8245ec4cd3913a 0x342e4dd8933148a) (w 0x355e122860704e5 0x3c49983911a15 0x43c584885710ee 0x2c2606a810b01fe)) (q (w 0x2ee0d184170176 0x1eb42768c1f02e5 0x115c00e80f108e6 0x40144814c1f8022) (w 0x21bc03d839b038a 0xf5c27b8473074a 0x115c60f87331e02 0x3a27bc1310246)))) (q (q (q (w 0x1ec1cd81c5200a 0x1ccc00883a710de 0x23a423b83e907ae 0x151429e845709ee) (w 0x4c41c38c0b082e 0x152c0d180bb205a 0x2cec43844f78a92 0x8443a18d5710e6)) (q (w 0x1ac1d1887714aa 0x1ccc413850b001e 0x23a423b83e907ae 0x35408580ff021e) (w 0x302c24b813109ee 0x68c05d8387205a 0x105c22b85490a96 0x1d2c84186e28177))) (q (q (w 0x126401f86c90266 0xef40d1c8bf08ae 0x215c3c0859d10ee 0x3c441387ad0992) (w 0x12442378727003a 0x126401f81230d72 0x22fc05c815908ae 0x167671d885689ef)) (q (w 0x13dc20b478190de 0x1e741cb44f78176 0x13dc2af84c9038a 0x1ae4248846f0172) (w 0x115c24c803f0246 0xe5e0ac80bb117e 0xe9c63284f52085 0xfa422b84990f02)))))) (q (q (q (q (q (w 0x115c1cb88e908ee 0x2c2420b80bb117e 0x3ac7fb4397882e 0x40440d184f507ae) (w 0x11dc05c84730d92 0x2cfc20888bf08ae 0x16a20d1c4570932 0x23542c887bd190e)) (q (w 0x41043d283bd208a 0x39c80d8b5920d6 0x38ec39689b101d6 0x126401f8123184e) (w 0x11dc05c80d508e6 0x322a27bc8bf08ae 0x311c18545a98b22 0xf942d4885f0422))) (q (q (w 0x41842898f1907da 0x41ac3d287c70f7a 0x219c07580e72036 0x35422b880d10ba) (w 0xfc613841709ee 0x2e423983970932 0x68c45f845708ee 0x25dc40f430b8176)) (q (w 0x366c77a880d100e 0x11dc06a81a30616 0x115c05d8499117e 0x11c437141a3872e) (w 0x1aa405f83528617 0x23a427a8f750b9a 0x2cfc80884110616 0x115c24c803f0d92)))) (q (q (q (w 0x3a9404f430b917e 0x2edc82083bd0b22 0x25aa04fc4571c76 0x14bc3b5832b0d5e) (w 0x219c58381df06ee 0x4224073809f10ba 0x11c406a803f0246 0x22fc22b8499003a)) (q (w 0x11c483590891d52 0x309c20b80b9003a 0x22fc22b8499007e 0x2ec0d1830b072e) (w 0xdfc4a889ba813f 0x40c43e08f0b06a7 0x115c24c889d114e 0x48c4d88e3b07d2))) (q (q (w 0x72482044f7917e 0x1dae00b83a702d2 0x41ac77587a50f79 0x1cb427b876b202a) (w 0x309c20b80071c76 0x22fc22b8499007e 0xfa405d830b072e 0x13de0d1809f11d2)) (q (w 0x215a396c2111bd5 0x39844a844f789ee 0x26c444e88a719a6 0x24741bb8bd68ed7) (w 0x1e061d3881f102e 0x31843eb8631051d 0x2c442e686a90f12 0xe241ca86cf1e2a))))) (q (q (q (q (w 0x5a40e4903f20a2 0x643b583bd0f02 0x115c00b83a7003e 0x270c1f484ed184e) (w 0x402482f4019861e 0x1e9439c87bd1dd6 0x1c9483587710e4e 0x126401f8c270e66)) (q (w 0x6442b428f88ae 0x115c24c841709ee 0xfa414783970246 0x22fc185809f11d2) (w 0x660d180070176 0x22fc00c8127101d 0x1c9a00cc0bb072e 0xa3e22b90470b3e))) (q (q (w 0xa3c00b8a29101d 0x27c00c880f024e 0x126401f83970346 0x40ac05d88bf08ae) (w 0x3cf200cc84d0176 0x17a204fce57165e 0x1ecc41340bb8cfa 0x3cc3d681a39d2a)) (q (w 0x115c23b828f81aa 0x13b42a2853d0032 0xc7a185c45708e6 0x19bc1cc4397851a) (w 0x1b84507900d0e1a 0x40345d544178d92 0x1c347b4839889ef 0x11dc076880e8b3f)))) (q (q (q (w 0x215c185801908ae 0x1c5c22185888617 0x1c185883c8c63 0x2f6451582848617) (w 0xc942d382028ed7 0x105c386859f0dc2 0x9040c3837f050e 0x42407e800f1266)) (q (w 0x1b2428588270346 0x78c1f4847109da 0x288480788708347 0xc1400f8e2b1392) (w 0x64569832505fe 0x41441f487ab08e2 0x14f400c81410346 0x1e343ef87a70a8a))) (q (q (w 0x1524185854b07d2 0x80e62a83988347 0x1dc6391900d1e36 0x23a407982dd051d) (w 0x14f400c899110ee 0x377a0d1c1a30a8a 0x132406a8999006a 0x11bc5d087ad105a)) (q (w 0x6435c84570922 0xa3e2a281a30282 0x1ccc4e4900f1129 0xbfc182801f1c56) (w 0x5041eb8ad3064a 0x11c41f490510032 0x1e062a2854b0a92 0x35407987ad0991)))))))) (q (q (q (q (q (q (q (w 0x504147878111d2 0x1ae4248846f0346 0x68e18585450032 0xc942d3828d0c65) (w 0x6423884170dc2 0x1b2480887a70fb6 0xa3e18585490a96 0x19d20d1c1a310ad)) (q (w 0x37c1c944c98cb2 0x1b2436d81a3051e 0xeaa147c4570032 0x1a84181801f0ee2) (w 0x11c400c8ad3064a 0xfa43c587930f4e 0xfa482885490a96 0xc2c2a585490a8a))) (q (q (w 0x2764151428f851e 0x1acc1a8839117b2 0xe446ce42a38d56 0xc2e3f685e5165e) (w 0xa3c22b80df101d 0x1c41e80190346 0x3d451090828347 0xa3e23b847301c2)) (q (w 0x11da1c9c60b1d21 0x6422b88bf1ce6 0x18e45f947718346 0x411a3c0cd270c22) (w 0x316c09387899fce 0x39ac01f847108ae 0x115c24c8019007e 0x1dc63b881a3117e)))) (q (q (q (w 0x3a3c9ca5f0e15 0x1dd43d5479d80d6 0x32d445f47b3846a 0x115c23a80df0346) (w 0xf0a06fc0190ee2 0x1c1c3d186a90b9e 0xe3419f833d0eee 0xe7a0d1c54b092e)) (q (w 0xe1c61e82b10146 0x8dc2d486dc8147 0x1cdc3b980650146 0x1c941f283ef0ebe) (w 0x3d48288a210e42 0xe1c4fa8477051e 0x1524735830115a6 0x68c24e812f0a96))) (q (q (w 0x64003830103ea 0x1c42032c0df08ae 0x192051c9d7200e 0x1c2a281a3152e) (w 0x6422b81f50602 0x19606f902b01be 0xe9418083870db9 0x1c2a4854b07ae)) (q (w 0x3840fa822708e6 0x37c22b806508ea 0x1e06f902b0032 0x278200cc1411c5d) (w 0x2f6468440658282 0xc3c1958a8914da 0x68e5ec88b881bf 0xa3e3068e930bcd))))) (q (q (q (q (w 0x5da158cb2f0bc9 0x21d21c6c1e9098e 0x39c40a43e5800e 0xe441a443ef905a) (w 0x173e09188be8b53 0x1cde1a782cb165d 0x115c45f8ef50931 0x1adc066800e8ebf)) (q (w 0xfa482847718b2e 0x2f645368c688eef 0x4546b947bd8722 0x22e206fc0df0206) (w 0x2f6206fc0df0f7a 0x1dc23dec30f1512 0xd2411d8243122e 0xcac10787bd1736))) (q (q (w 0x1dc61878e3b1396 0x1ef6062814511d5 0xd1e1a38e6717b1 0x1f7e43b8b29104d) (w 0xd1c1a4823b1376 0x3143de811f145e 0x37c187846f0ee2 0x1dc607f800e868f)) (q (w 0x1ada3dec7191da9 0x8242cb80c91706 0x28bc5228bd7023e 0x278447687df1376) (w 0x26c45c0834d0482 0x37c187846f068e 0x1c5426540df909a 0x1f7e0ed8e94868f)))) (q (q (q (w 0xbd446acf7104e9 0xb2c5978427050a 0xd3c30688cf0fda 0x23ae1a683150d66) (w 0xdaa481c60d0d7d 0x151445f4917841a 0x25ae33185e4923b 0x18c2514c3a520a1)) (q (w 0x2a5e1ef8a2b8aae 0x1be417786650d2d 0x1a46224b099376 0x2e8638b8d2696b3) (w 0x2ede31c86110b79 0xa125aac37716a9 0xaf40e04bf38c8e 0x2dac1b58284983f))) (q (q (w 0x9dc15d89bb1c8a 0x401477e4c4584e6 0x266c0f1810b071a 0x292a62dc4c703c6) (w 0x42c4cd832d1aa6 0x23d2525c4c703d2 0x372a630c06b027e 0x28b45bc4c658c2a)) (q (w 0x131c6328599104e 0x3186630800e98d3 0x21da643c0ff021e 0x3bf2525ca4b18d2) (w 0x322e0bb8c699aa6 0x78c3f0d0050fc1 0x131c525820f190e 0x75c2b44a4b87ca)))))) (q (q (q (q (q (w 0x24740918db70ff2 0x292c43684fd0a8a 0x28b43734c878216 0x2b840b94cb589fa) (w 0x21b2570c32d200a 0x321c669c8271b36 0x1c43ce4a4b9496 0xa141888d1a990f)) (q (w 0x292c43b4d0994da 0x1c43e686be9497 0x1ec8028b6d001e 0x224c0ed86130422) (w 0x76c5704d0b8216 0x247443781230422 0x16f2570c10b1a16 0x316c570499d933a))) (q (q (w 0x363a570ca4b07ca 0x2db419685bd0622 0x21bc10886131b46 0x342e594882e98b7) (w 0x2bd26abca590b79 0x11d2685cd0b0c26 0x354685886d09fa 0x292c570845718b6)) (q (w 0x29b41984a4b87ca 0x292c43b4ae18216 0x316e1c38d4c9497 0x342e2a2887310e2) (w 0x18346afc85710da 0xa3a6c7cd230c2a 0x357c11f827300d6 0x26ec6918d8f1372)))) (q (q (q (w 0x363e248833116da 0x21b2630c4c718c1 0x35422b8827151a 0x3fc0878c6116aa) (w 0x1ac13a4a8d9b1e 0x1acc2f2828f0582 0xddc6848d1b047e 0x3b2c6918d5e98c3)) (q (w 0x342606f83e51496 0x3186306820918c1 0x334a68dc5450ad1 0x12446918d0918c2) (w 0x37c1f28a4b151a 0x2a361df87329497 0x334e4188d9b1129 0xcc45b686f50b79))) (q (q (w 0x31161088c449a13 0x357e03d8c87990e 0x21ca6c7c6531b79 0x215c43888771f92) (w 0x36726d1c7191b3b 0x36766d186bf0c2a 0x9ba6d1c3e501be 0x21ca6efc23f05da)) (q (w 0x1fe26f5c8771892 0x2c5c6f54e4583a2 0x368e43783e51b46 0x21b26f5c12d1239) (w 0x1b0c30a8877196a 0x12442378da30996 0x3c6265aca4b07ca 0x368e1a08a930082))))) (q (q (q (q (w 0x2d5a59ec3771679 0x39c4138daf06ee 0x7244684b5781aa 0x362a733c8271cc3) (w 0x1c0c194861f03e2 0xb746d783770d5e 0x398438a855f104e 0x2d5c38a890310e2)) (q (w 0x36be42b8ecb10e6 0x4b46d7891d10d9 0xf9406f8857101e 0x32d64378cb51496) (w 0x240c3e68a5b0b79 0x84430985950e5a 0xfec3de864e8e5b 0xcc42df85bd0542))) (q (q (w 0x296e108861316da 0x16fc2de803114b1 0x11bc3968d9c94b3 0x1b0c35f84cb0e2a) (w 0x12442378cb50c26 0x37e52583e501be 0x9ba396c2a70509 0x359c4dd8c630582)) (q (w 0x22f2525cb6d0662 0xc444874c638712 0x29b4487c32b0662 0x2d661798b58996b) (w 0x18a26cec3bd093d 0x2411046298c4e 0x147429683de9b5f 0x37e06f884c9cc3)))) (q (q (q (w 0x36d2045c4450115 0x103433a4db58392 0xed44da4e6b8cf2 0x37462978dd09ce7) (w 0x2c22748c4c718c9 0x184c35f4b098886 0x1ec3088c869d27 0x2cf60858b3c80f7)) (q (w 0x233c2138cf711a9 0x90c7158393062a 0x80e1c482028727 0x3b446aca5f0dc1) (w 0x35400c4c8781be 0x131c634838c9d4b 0x3c0358d48871b 0x20cc4cd838d01fa))) (q (q (w 0x131c2af8aff0f5a 0x132616c84c8871b 0xe363648aef0719 0x2bfe624871910e5) (w 0x31a640d88c710c5 0x2bfe1f28aff10ed 0x23aa6a4c6510bd1 0x152c6ce48eb8486)) (q (w 0x3f43ce88f49b3b 0x7a44cd87e10282 0x1f86594882f098e 0x21ba4cdc37f1ef9) (w 0x90c1474aff95fe 0x1b0a77ac5951dd7 0x3c063098ef791fe 0x88c1eb8a8d0bb1))))))) (q (q (q (q (q (q (w 0xbfc18283491b3a 0x21c4329899b0642 0x5440078ef50022 0x48c24888730296) (w 0x298427a850701da 0x157c0038f0101be 0x2a346ea8856951b 0x16fa546c12301be)) (q (w 0x7c5f14ef5927a 0x36741eb904b1e03 0x7c477a859510c2 0x13d41908325060a) (w 0x20341868a610a0e 0x27b65ec89ec9f87 0x8341a586b31de9 0x3b422b876b1336))) (q (q (w 0x27c4388b8f01be 0x23fc5948827171e 0x184c361800710e6 0x157c36185810ae6) (w 0x21c277ac6130e32 0x215c4398fe79f92 0x3f0a801c4c7169e 0x3f0e18d84571baa)) (q (w 0xc041c381310db9 0x401e18d80e1061a 0x401c804c97d10ad 0x166412a90031f86) (w 0x2a3477a80df0c26 0x21dc1f2871915fe 0x11060eb8440951b 0x21b257fc60d10e1)))) (q (q (q (w 0x2a365468ef593fe 0x21da7e1cb2d001d 0x76c7c74a8d951a 0x94e15d8252a007) (w 0x1d3a13bc27704e6 0x11da807c50709ea 0x109c7b845a18b42 0x2c965928566a02b)) (q (w 0x27c815c39106a1 0x110c7b8502d8486 0x40d6224858ca063 0x3b52775c1511dd5) (w 0x206a76ac3e5151a 0x205a81cc38d1892 0x3a4c76a90390fc2 0xd323f0ca8d07ca))) (q (q (w 0x3f2479650398276 0x184c1c6889f10be 0xf9454684c70d8a 0x37546249006871b) (w 0x37c12a881b101a 0x37c1c6880d12fa 0xe3643b8ed50fc2 0x3a4c76a8a2d190d)) (q (w 0xe361c68a8d07ca 0x6823f0c12d10ad 0xe3443b4a8d8312 0x3ba21c6c8771dea) (w 0xeec6a44c87877e 0x3b5621e86769a93 0xc8c823801f08ed 0x3bd60eb839c9dd3))))) (q (q (q (q (w 0x2b4c23b8a2908e9 0x7661d281d89453 0x28a796c3a708ed 0x27d44f887110ba2) (w 0x8167de82048147 0x28a418281d908ed 0xe3436d845703b3 0x11d2514c0df01da)) (q (w 0x40323bbc4770eee 0xe9c7c04fbd8e5e 0x3e0622b847708ea 0x3fdc3e38ad30a25) (w 0x115c23b8475074e 0x4ac0ec83d101da 0xe3436d80ed117e 0x195c490845701be))) (q (q (w 0xe3436d845703b2 0x22fc09580df01da 0x1c8c806870e83b3 0x115c23b83a70e5e) (w 0x1b3c095812701da 0x76606f88bf03b2 0x15aa569c0ed1f01 0x75456990078866)) (q (w 0x40fe4ec8ec295a7 0x3d22821c3cd0bd5 0x1ccc1c38ebd0cae 0xcde1c083368e67) (w 0x3d265d086ab176d 0x15c47a4820d1e7d 0x13346e84f3f8c72 0x1336266858ca08b)))) (q (q (q (w 0x7542a28ad302c5 0x25ac1424ad381da 0x2f641a886b3062a 0x414622483dea097) (w 0xc923c4c78917c5 0x1c54436505f802a 0x419e1c683e520c3 0x27541f2506b8a8a)) (q (w 0x23ac43849d5871a 0x420683588bea0eb 0x1aec79582911dc9 0x41d2772c06b02f6) (w 0x1c42795c3e50922 0x1f7c00783171cfa 0x3b9400747dfa006 0x76c80187df01fa))) (q (q (w 0x3cac329882713da 0xf948338d9b20d6 0x1c4c4398857101e 0x4204091838d07ca) (w 0x8845978d7c8fbf 0x9cc02982f305da 0x21c4047824504ea 0x1aec62d9003001e)) (q (w 0x1fe407e80731e8a 0x3bd43d784db104e 0xf94389831b13aa 0x4204091906b071a) (w 0xe1c06f90671b36 0x411a110c80f0fbe 0x115c569847720f2 0x58c093812b13aa)))))) (q (q (q (q (q (w 0x419c11080ed03aa 0x276466f422181be 0x374440347df99a2 0x348c44a473d8e7a) (w 0x21b416e858693ab 0x151447f873d0f5a 0xe3418d80070a7a 0x37c07980ed0442)) (q (w 0x2b4e47f86c08e7b 0x3b411083e5000e 0x3b2c4394c5b81be 0x136a1c6c38d07ca) (w 0x327c3fc81e70b9e 0x37c07980d5104e 0x203c1c68c5b0e7a 0x1afa2e7c0df01da))) (q (q (w 0x4ac824473d95fe 0x115c749886f1452 0x15242a5822107ca 0x2bfe1718f469453) (w 0x2b4a62dc3830712 0x88439e80071452 0x764437473d87ca 0xe3411083e51d26)) (q (w 0xf940038ad30e7a 0x23c49a41d98442 0x136c7c780fd001e 0x27c403981e70776) (w 0x209c0918c9f0ff2 0x215c36084cb117e 0x8841f2849108de 0x366c2a2855f071a)))) (q (q (q (w 0x1ccc47443e583b2 0x4c40978ee91e5a 0xf9418081d9123a 0x37c22b85cf071a) (w 0xe3629b83de83b3 0x23321f2c1dd0155 0x35fc44945cf83ee 0xe1c7bc4733912a)) (q (w 0x233602583cc8e7b 0x199c215842d13b5 0xb344cf8b1a91d3 0x24d633482c70596) (w 0x28a624d81230305 0x16ea49ac8e91269 0x614323836b156a 0x10b421582b50ed6))) (q (q (w 0x5042ca86050cce 0xf341638b1a856b 0x35e215ac2b50cd2 0x50415a824d0e6e) (w 0x74e0e98e84856b 0x94439bc0c50699 0x9943ba82d699a3 0x38843f442d798ee)) (q (w 0x31de2a483d68eeb 0x337e2dd907b0b7d 0x1e926e8c04d0bcd 0x115c23a8b251cba) (w 0x210c2ff8892964b 0x2dc65b88d369cfb 0x3ed269bcbad1079 0x159c05c80f1007e))))) (q (q (q (q (w 0x115c23a89cd117e 0x24f2078c4ff0a8a 0x1aac4f3493d81aa 0x18e44938b6509da) (w 0x17c0e3816893cf 0x11d44ab87ce838f 0xac615885e692af 0x2c42742c2ff19d9)) (q (w 0x16944ac4ee58d3a 0x227248fc007123e 0x247a795c89f0bea 0x198c1424f2d81da) (w 0x3de632082849e8b 0x1aac36a8cc50e06 0x182443a4f8f8dfe 0x412c0a883cc9f6b))) (q (q (w 0x77c1248a2b0bd2 0x1afc43a504793b2 0x1c4c43a4fb59f6a 0xaec3494fb59f6a) (w 0xd861b082848d27 0x255a824c63f07bd 0xe44694506788ae 0x76c572834d02e6)) (q (w 0x1abc83380d50282 0x16ac407861f0dfa 0x21c42c881f913f6 0x27ee6cd88270a8a) (w 0x27ec2768e810e05 0x27ee438859103f2 0x348c40780ed12ad 0x17b443789fb10da)))) (q (q (q (w 0x1c4c7da84571372 0x21c439e885692af 0x21347da895713f7 0x31ce2f98c7292af) (w 0x1a4a694c6650d21 0xbfc18f4693858e 0xde45ec8ae520cf 0x7e42528827101e)) (q (w 0x23fa835c86f1b36 0x129440746ed8dda 0x41ac37686c0a0eb 0x3ed44fd89570e26) (w 0x255e1c3839a8ddb 0x4222376c6ed1099 0x1bb443a49fb98da 0x3ed60e4882c8ddb))) (q (q (w 0x16f2376cd7b0dd9 0x1c02835cacd0522 0x3522291c6d30a46 0x1bb443a50798446) (w 0x331414246ed907a 0x411a83dc6ab0daa 0x411e4ec83790cc6 0x29ea840c7ad0b19)) (q (w 0x1aac2dd85bd07f2 0x183c31c871316ca 0x422e5ec81c0a10f 0x35a2846c14102e9) (w 0x1044f54d698c06 0x27ae17389cd1e32 0x164439e89fb117d 0x3d42a288710be6))))))))) (q (q (q (q (q (q (q (q (w 0x21bc0768ad301da 0x2b4e4c0886e93f7 0x19da7c6cf8d0dfd 0xb9c4f584330cae) (w 0x21cc43689eb8bfa 0x3d422b85c510de 0x1bb456989fb01c2 0x423e691880e93f7)) (q (w 0x423a84ac1270f11 0x20f44fd8ad301da 0x2b415f82fc93f7 0x2f643c842bf816a) (w 0x42660a0817aa12f 0x426e02f81d102d1 0x126a84ecd9b104d 0x3b4745c4571d16))) (q (q (w 0xefc745509f8a8a 0x151481389eb139a 0x3b407080f508ae 0x2b4c437887320c2) (w 0x27ae41e89fb0dda 0xd824fdc6d517e5 0xd86380864717b2 0x2fce32285370df5)) (q (w 0x2474098812f1dd1 0x21c2745c4570602 0x1afc2f686051452 0x15144398e8b10ae) (w 0x22fa745c59908ae 0x7243bb4ee98256 0x41c43c447778742 0x1e262cc84571dd2)))) (q (q (q (w 0x1e242a585490eed 0x1b6c22b887305ce 0xefc24c47779d16 0x3ba6847886c8f13) (w 0x1bb44f58e8b0eee 0xfc4e64777907a 0x1e263c4909e9d17 0x21c2490c921063d)) (q (w 0xccc35f86050f12 0x215a3c4c54508ae 0x21cc17387891bde 0x173c18f4789907a) (w 0x428e29e8710a143 0x1ddc07687891dd1 0x35f23bbc9eb0dda 0xad46be4789926a))) (q (q (w 0x35343fc887103ce 0x21cc2a284911dea 0xdfc7198ae4856b 0x203c6cd8827056a) (w 0x21c215ac8730942 0x1cf409181c50f12 0xad442b891d0742 0x124441e887305ce)) (q (w 0xf9c60042b58e2a 0x1c5415a886c926b 0x427c745849a856b 0x3a2e199854508ae) (w 0x48c43881db0f11 0x203c42b891d0e7a 0x1c542488e8b104e 0xad441e80f301da))))) (q (q (q (q (w 0x27ac3bb871510da 0x1640b342b58dda 0x1d7e2a2875e8ddb 0x1d3a15ac2b51099) (w 0xfd449b47778606 0x1bfc4fd87028f13 0xd6c1bd49eb93b2 0x1e263c486fa93f7)) (q (w 0x2764142864b0e05 0x3ba6124902a9d17 0xdaa84fc3b519bd 0x1702680c6471a02) (w 0x79c0b950a58532 0x42a63848676a14f 0xc7a855c52f13d5 0x340484b50ad83e6))) (q (q (w 0x316472d50af8b2a 0xf242f34c5997b2 0x25c16690429cb7 0xb461240978136) (w 0x42c61878b86984b 0x3db2789c4b91e25 0x12d47d14f6d861e 0x62e2f9818a9f47)) (q (w 0x3f72758c7171d61 0xa2c6444fdd83be 0x42ce2fa8b889913 0xae27e8c5551fa1) (w 0xb1404b42b9801a 0x27a62f989e8812f 0xe4a4e1c6af1385 0x1c5c58443938c16)))) (q (q (q (w 0x36062058d809613 0x24b23efc60b0fbd 0x2467c50b586ee 0x1ad424685b91b2e) (w 0x14d419586af0e02 0x365e1bb81190662 0x30aa85bc7151629 0xec8264c2b9b52)) (q (w 0x2d660ee8b589b53 0xae27e8c4bd1fa1 0x3f416442b987ba 0x292e3068a4a8593) (w 0x29aa1b0c9d906c1 0x9346c44a6b83ba 0x35e285cc00f209b 0x33b44dd50bb965a))) (q (q (w 0x42fe5f983dea17b 0x30ca860c4cb0d81 0x15a46be84ed19ca 0x291438889c30ca2) (w 0x2e0445c837f1376 0x15140ea81630246 0x25dc8268da099cb 0x430e1878d9b100e)) (q (w 0x430c862cfe12139 0x25456a4ce599ca 0x71c08f83df0ff2 0x146c29582dd0afa) (w 0xcac5f4856f0a5e 0x430467689bb145e 0x71e0ac830f0d82 0x7c46ba8beb0699)))))) (q (q (q (q (q (w 0x33b44dd8a45145e 0x225c44982e70bfa 0x38d418781c70e2a 0x15be83086be838f) (w 0x124423781c70c0a 0x348443641c799ca 0x33940e38ad591fe 0x270c35b41c7856a)) (q (w 0x30cc14e852308da 0x29142a284910b2e 0x564006811f1376 0x94400489e108de) (w 0x148e5c0830f069a 0x2914291821717b1 0x48c5c088b91376 0x203a291c1d502c6))) (q (q (w 0x2fa2291c523218a 0x33422cbc3770a5e 0x30cc08f827f001a 0x2fae1878a2f0656) (w 0x2fac4dd8a391701 0x1c542cb88270392 0x564291846f10da 0x295c6ba81a297d7)) (q (w 0x2bf441641a393de 0x35ec44b82e70346 0x29142da87028347 0x209a2dac3770a5e) (w 0x21cc17385b515fa 0x35ec0d187150d7e 0x148c56a852317d6 0x2e7a0d1c2b5038e)))) (q (q (q (w 0xfd478e41c7838a 0x22fc3fc853d0b12 0x24e40ef87031d72 0xe1c41382dd06ee) (w 0x4b448e886d0e2a 0x21c2291c8571b6a 0x35022dace35135e 0x148c42b85b511fe)) (q (w 0x5ca2dac2b50346 0x42d40ed87f9116a 0x427477a81230216 0xe1c691886d123a) (w 0x16d44398523101e 0x20f415a81a310ae 0x148e20e85e28347 0xd222dac9350ced))) (q (q (w 0x17b40ec493597b2 0x1c0c36a8f78935f 0x2a3a56ac9d90dfe 0x2a3e4d7849108de) (w 0x245c1424b9f82b2 0x2fae1b086ab0daa 0x26bc5cf87150d7d 0x14dc1da85c2973f)) (q (w 0x21bc5f5820d0c8e 0x27b4438827f0bde 0x21cc0a0900311d6 0x209c4f6c1d91d96) (w 0x26bc248846f101e 0x3bdc42b8d9b173e 0x2e7e0d189af173e 0x1b12668cdf71099))))) (q (q (q (q (w 0x25f45cf4ce5a0c2 0x24742b74db5909a 0x21ca2b7c9af025a 0x318476588710bde) (w 0x124484e886f16aa 0x203c6af831b01be 0x23fc6724eb9935e 0x36d45cf856f1d72)) (q (w 0xd1a0d1c1a3135e 0x3a4c68486c302e2 0xc2a0b8cc450422 0x1abc1a8430b8486) (w 0x68e0d18874868f 0x15be32b86531e31 0x2dd65ec8b750ed5 0x40925cfce830cbd))) (q (q (w 0x8443f28c4513a6 0x75440349d38b2a 0x1d7c4074c45839e 0xad2672c1a310da) (w 0x33940d180d500ca 0xe9c2f68b3c9a13 0x63c7b289b910de 0x35ec389831b02b2)) (q (w 0x247442b909d0262 0xddc4968d3e967b 0x3d9441381730022 0x3bd46cd87f90f5e) (w 0xc6c0ac80d510e6 0xe1c45f81310246 0x21b459e88570a8a 0x68c67282b51a12)))) (q (q (q (w 0x2a0c4074b3d90ea 0x339603681749507 0x14bc1bb8ec91909 0x348c5414d098e2a) (w 0x2cf40d180d51a12 0x11142c44d09856a 0x6a404585889b6b 0x19141ef81df0aae)) (q (w 0x321438182170436 0x1c5429783771272 0x2cf40d180d51506 0x2cf46918d09056a) (w 0x307c4ed408b90ea 0x3ac0968da2856b 0x203a4edcc0b08ae 0x2d42523c1a3148e))) (q (q (w 0x26bc35f4b3d8e26 0x27b442b4b518116 0x11bc248878f135e 0x27b60d18a470116) (w 0x3bd40ed812309b5 0x21b43c78873123a 0x1c4c4f6838701aa 0x291c04581a316a2)) (q (w 0x1c544d78aec89b7 0x136e0458a4709b6 0x42724f6ca8f0115 0x17bc4388a4b18c2) (w 0x37c43789b910e6 0x12444d7886d02e2 0x354045831b08de 0x5c64f684db0346))))))) (q (q (q (q (q (q (w 0x26bc5ab8aed101d 0x5c438a84db0346 0x39c418408b8116 0x8ec13a41719032) (w 0x3c2c1b789bb19ee 0x136e4dd890e8347 0x27d2045c08b10e9 0x199c1e6490f9e66)) (q (w 0x27b63ec883c935f 0x394c42285f1108d 0x22c4f68006908f 0x1c2c7268a5e948f) (w 0x126c4e6803f0822 0x2c92525c4570a8a 0x115c24d803f207a 0x115c2a289cd1496))) (q (q (w 0x287483c871094bf 0x2bb62a289cd151f 0x273483284111549 0x1c0436384570a8a) (w 0x1c042768472964b 0x29741924b518c72 0x1c2f680f312b2 0x2d5e1c38aec94bb)) (q (w 0x3a244dd907b16a1 0x331431c85bb0746 0x1a4c4b54c1f8b2a 0x16544f389bb0d27) (w 0x2c944364c618c72 0x171433682870532 0xe8c23984ed1ad2 0x291c31c85950b76)))) (q (q (q (w 0x22c22b80070bda 0x3dd41bb8238964b 0x13ec24d803f104a 0x27345ab80f114fe) (w 0x171400385ed0a8a 0x22c22b847309da 0x18e42ca85bb0746 0x1c2f68a47183e)) (q (w 0x2b3443684570116 0x1c2f68595164a 0x3c652386390116 0x381a11cc6b30695) (w 0x3c6045800701e2 0x11ce2ca8a351ad1 0x28d631c85ed1c0e 0x279c51a8c611c0d))) (q (q (w 0x115c52380f10e2e 0x3c604580070bda 0x17b422b8b5714bd 0x277c3c849e7800e) (w 0x2ccc2f382cb0776 0x165400385ed0492 0x41f42a589da93bf 0x34da51ad001025a)) (q (w 0x3c6045800701e2 0x1c523c5f110e1 0x245444a4a5f8116 0x17144f3886c922b) (w 0xd441bf871094ff 0x179c2f486b30ca2 0x273424d83bb0246 0x115c4288b258a8a))))) (q (q (q (q (w 0x29fc12180070bda 0x3ccc61e8dee94ff 0x247c0fa8c0b01ea 0x279c42e838713ea) (w 0x21424f3c5c508ae 0x217a425c84b16ae 0x212c4f3889316ae 0x29fc00385ed08ae)) (q (w 0x212e04580f104aa 0x1c4ac85a50649 0x19040c345a58116 0x1e3c16e880f1c8e) (w 0x157c2d280f301da 0x213407882430e2e 0x77c73b45a59096 0xa9c3208b6093cf))) (q (q (w 0x3ccc0f182dd1c8e 0x35407980f50f1e 0x247c0fa8c0b101e 0x215c1c38f2d13ea) (w 0x1714078825508ae 0x169442587170abe 0x297c437884d0116 0xa9c48745a590de)) (q (w 0x18e42978e469097 0xdc84a491f8e2e 0x3b40ea816902c6 0x11da52fc59908ae) (w 0xfc72684750eb2 0x297c4e68a4b0936 0x1d662cc84570a8a 0xe8c19281f10e85)))) (q (q (q (w 0x292e078845708ee 0x21b22e3c5c70931 0x3cca52fc3330eb2 0x27d438885cb0566) (w 0x1d6446c803f070e 0x1c22b8545139a 0x1d6604580f104aa 0xe1c18081f50db9)) (q (w 0x297c3ac885d14ff 0x115c52580e101ea 0x16942cc80f104aa 0x4ec55a4759909a) (w 0x3d2479f87811d2a 0x1e3c38b852f03d2 0x215a52fc0d5101e 0x3840768a5f14fe))) (q (q (w 0x3c412a84571496 0x21343ac85a50b32 0x205c2f888188b4b 0x17b422b8b248eb3) (w 0x3c4121808b000e 0x2d5c42b4a4b90da 0x22c00385ed08ae 0x3e02525ca4b10da)) (q (w 0x27342b58da90812 0x15a409384fb02d2 0x115c0ea895902c6 0x17c44174a5f8a8a) (w 0x297c3ac8fe119a6 0x22c00389151b36 0x39c2f8904094ff 0x61c06a875902e2)))))) (q (q (q (q (q (w 0x2a2419681a304ce 0xc3c53f80d512ee 0x169407885ed0db6 0x5c604580071496) (w 0x366c2e58c811061 0x28743ac8123139a 0x3cd41c38deb123a 0x292c48a854502e2)) (q (w 0x1ae422b846f0922 0x5c62d2808b000e 0xc408f80c51701 0x2f5c71d83771376) (w 0x37ac6cd8806830f 0xddc4ac8b0707de 0x1aac1d1818716a2 0x1ec1088bb70e86))) (q (q (w 0x3c422b846f02e2 0x26ec5d9407b8b4a 0x61e523886e82e3 0x39247ac90310d31) (w 0x68e14182ef0cc6 0x310476f826782e2 0x1c5c2f684570922 0x1c07885a500f6)) (q (w 0x9fc0d143ef8116 0x61c1f780d509b6 0x22c00385ed0922 0x1ec38b85a501e2) (w 0x2d9458483de8347 0x2edc28d852b0d56 0x1c5c0d182111e92 0x1ee07885a500f6)))) (q (q (q (w 0x1bfa0d1cbbd1e55 0x152c78c43ef8d56 0x22c77d80068b4b 0xb2c04f474380f6) (w 0x21542fa8852922b 0x245c4ef809e90a7 0x22c00385ed0b2a 0x2476078874300f6)) (q (w 0x21c24bbc07b10e5 0x25de4bb89df8bea 0x24760458007123a 0x29fe44a85f5112d) (w 0x28a583c27b1ebd 0x1c943b983870a8a 0x7d44be80e101ea 0x214c4588a7f08ae))) (q (q (w 0x22c003891d1496 0x28e03d80f104aa 0x25641d18fcd0d99 0x21ca366c74301e2) (w 0x279c487485393be 0xc343ad81f50a5e 0x2474051825508ae 0x3c42ca89170b8a)) (q (w 0x22c00385ed0e86 0x1b3407a80e101aa 0x1eb44258b60861b 0x215c0fa878f05ba) (w 0x157c12a8457061a 0x3c448b85c50146 0x165448e8a5d0bda 0x3d407080d50e86))))) (q (q (q (q (w 0x213404580070d9a 0x7d60918dd48147 0x1ec00380a310a5 0x3ffc3f2407b8116) (w 0x28e078874300f6 0x276a186c0d50b39 0x4004549840f070e 0x1ec18685c508ae)) (q (w 0x203c05180f10e86 0x22c00385ed1abe 0x25dc03d874301e2 0x20f203dc08b000e) (w 0x28e426808b95a6 0x230c3858c931355 0x21a4728886c81e3 0x411c7c7430d90ea))) (q (q (w 0x14d413e8ad48d9b 0xc8a13ec7ff105a 0x38848064743860a 0x1d0c7dd872f0f1f) (w 0xe7a425c05d00b2 0x49c0b148b1a01a 0x7cc39788b0921f 0xb9c02c805d1096)) (q (w 0x1f8a48ec1d5121e 0x25de39183250402 0x1e9c73c84d50931 0x4ac24d49ab8f46) (w 0x1e9c4d584d513b7 0x26ae38a8e5089ab 0xc3643687150619 0x3a8c6f98cd5126d)))) (q (q (q (w 0x5a24efc5270b1a 0x3a74265491d923a 0x279e59e86391c6e 0x2aca48ec1d51239) (w 0x12442af81d513ce 0x28c302807b061a 0x18e42398e228147 0x1ad467649e78c06)) (q (w 0xecc08b848d16c2 0x1612525d0971aea 0x28c43a4a5d888a 0x29fe29883de8147) (w 0x28e40780a31079 0x2b4e0828465127d 0x29bc584c02f091d 0x32fc4584b518766))) (q (q (w 0x22c63978545184e 0x9761d0825d0649 0x5a25abc5451385 0x1f3c44f425d84ba) (w 0x1cbc83147cf90aa 0x40bc84b82871767 0x48c093816900ba 0xdfc5614bb782c6)) (q (w 0x58c091839b0642 0x2b0e42b8bb71072 0x242a5dbc2ff06a1 0x2ef62a2849f0ade) (w 0x425a561c1d51585 0x307e37f86fb0542 0xc946b481f9102d 0xa6632087010532)))))))) (q (q (q (q (q (q (w 0x1c44169840d1999 0x1e441bf839f12be 0x13b460f871f0532 0x2d5c2b4856b1e46) (w 0x38842af86b90a8a 0xd8467c42999012 0x133c35784871b56 0x3c126834d12c2)) (q (w 0xde456481a9022e 0x1fbc13f80810a6a 0x73c0eb9097100e 0x1ae42488299038a) (w 0xa6603d88110abe 0x117446184111f61 0x3c8c24d849f1216 0xc825abc545184e))) (q (q (w 0x45c0d489d91d0a 0x1fbc007853500fa 0x75c0a8814b100e 0x48c5ab81c5039e) (w 0x202c4088e210532 0xa1214cc07b1012 0xa64406480b8492 0x330a14cc0a31586)) (q (w 0x13244bb4ac385a6 0x191c424884516e2 0x2d5e6c1861f0c82 0x976426825d1079) (w 0x10c45b88ff30f9d 0x29242c486410c8e 0x1abc4e1834d0a7a 0xfbc37f861f0d5a)))) (q (q (q (w 0x1f8a3e7c5271b06 0xd2c1bf839905a6 0xc8419282ff03ee 0xdfc1cc4a499c42) (w 0x48c8178a48983f 0x18745b380aa9493 0x1acc3808361052e 0x23c1a68c418d5e)) (q (w 0x1c5c08b800f049a 0xde404087cf0352 0x1fd4411827f1592 0x7440e48527212e) (w 0x48c524884f10a2 0x28c35c807b0532 0x21a23e7c25d038a 0x33b44ec47f580f6))) (q (q (w 0x237c2d2849c9493 0xc842d2c6a7060a 0x59402e902f0b8a 0x45c0d447cf8f9e) (w 0x1f3c4264c6180fa 0xd3438b8c408f9f 0xd4126808f16ae 0x2040d48117001e)) (q (w 0x425c564827f06f2 0x2b25abc5270d72 0x6ce0c481b31e3e 0x1f408b80550342) (w 0x2d5c0918d7502ca 0x72429387f31042 0x20fc41c884303a2 0x28c03d82990f9e))))) (q (q (q (q (w 0x28e42b825d038a 0x9762ab80950381 0x2540e0841f0165 0x28e051880e8533) (w 0xc841cd837f176d 0x58c0ea81230486 0xd423e7c0a303aa 0x390c13848399922)) (q (w 0xaf615e828496af 0x1f3c44c860d0619 0xc3642680a300f6 0x215a3e7c2d912ed) (w 0x1c54481430d861a 0x1fb47748b2e9207 0x1bfc1f786af0bca 0x240c43a4bb78486))) (q (q (w 0x32061218e969883 0x3a7a642ccf30bc9 0x3a6c0d48701005a 0x330e29381df022e) (w 0xc32669c11714d5 0x2c92186c0a31882 0x33ce43d8c419342 0x20b2427c07b109e)) (q (w 0x342627685351d52 0x7246f68fb90735 0x5a41688cfe9abf 0x74413e4cff8742) (w 0x7c46af8cff03aa 0x90c190832505fe 0x25c451c904a84fb 0x7542a2856b0862)))) (q (q (q (w 0x213c121827d10a2 0x2b6c5db427d8486 0x20b429a83ef0fda 0x7c46af8cff03aa) (w 0xc8419282ff0d4e 0x35d21f7c243109e 0xbb4774827100de 0x74441687ff13b2)) (q (w 0x7c46af8cff03aa 0xfbc190832505fe 0xb8c80643ef8486 0xe841cd84d5109f) (w 0x3aa42b58f230866 0x17144b8c54509ab 0xfbc428885503aa 0x1ec679427d84fa))) (q (q (w 0x28e61218c4087df 0x179256dcfcd19fd 0x1aac3638347149e 0x293e82586410e02) (w 0x74402a8a6b0ffd 0x35d40b18165022e 0x34244168a4f0246 0xfbe51c824307de)) (q (w 0xfbc51cce331abd 0xbe412c43ef8486 0x74441687ff13b2 0xc940f88cff03aa) (w 0x9661218a3907de 0x2c9434f845d01e1 0x21440ea85451e46 0x90c2e2866d04b2)))))) (q (q (q (q (q (w 0x9660378a6a81e3 0xfbe2ca821314dd 0x9f435c80f10e3d 0x2a52078c0a3061a) (w 0xdfc32885e9119e 0x2c9434f88c30e16 0x14bc414427d8a8a 0x1aac1854a4f8a4e)) (q (w 0x6de0d28701036e 0x1fb40f8842716ad 0xbfc35988cf0646 0x90c56d4a958486) (w 0xf7c2a88ed695b7 0x2d5e3558e64964b 0x2d5c2f290150fd9 0xdfc1cc82d104e2))) (q (q (w 0x2ede12183511dd2 0x16242f486851db9 0x15429e83bb04e2 0x1a9c0b288df093a) (w 0x1a140918bb68d0b 0xc8419282ff03e2 0x90c51c8a4f0922 0x1f3c1cc468580f6)) (q (w 0x31c0d247cf8256 0x2047368b590352 0x28e4414835117b2 0x1bc00740c78486) (w 0x1acc18b8a9516ce 0x200a063c7fb018e 0x32125dbc8010f9e 0xa6c38080b50d56)))) (q (q (q (w 0xbcc1218271053a 0x20cc3e7882e9883 0x1a40078ac90f9f 0x90c51c8e6d1882) (w 0xdfc7748bb717b2 0x1ec0638351205a 0xa540db40c78486 0x3f3413841b7852e)) (q (w 0x90c62087f1036e 0x31c0b2805517b2 0x28e452783511dd2 0x3202063c07b0486) (w 0x6de3598a9516ce 0x1540b289d90f9d 0xe640f882d104e2 0x40b4063837f064a))) (q (q (w 0x90c51c83511dd2 0x387a063c491036e 0x52c0078bd90416 0xec78c41b782a2) (w 0x237c24e840f052b 0x4419086a7060a 0x5440a58165001e 0x31e2e280c70246)) (q (w 0x31a3e7c9151e79 0x7140e886850e2e 0x64c24640c795b6 0xb3446e81bb07f6) (w 0x1ad44678f550fda 0x27645ec8ee90d66 0x149c12181df06f2 0x28c063884c8d0b))))) (q (q (q (q (w 0x18fc59240c781e2 0x77c77087171c8e 0x3a2c501882c81e3 0x1ab42438d8d076e) (w 0x3ba41bf838f1cca 0x2f147aa48dd86a2 0x1c7c46e86af0d6a 0x334a46ec6b91a12)) (q (w 0x20b400787ff0a6a 0x5940ea81d100aa 0x48c0a8814b02c6 0x213451c824311ba) (w 0x1ec24884cf10d2 0x6ca46ec2430d72 0x38aa0d9c07d03be 0xe244bb49159c66))) (q (q (w 0x45c53587f8952b 0x7440a58151001e 0x58c0b2882700aa 0x293c43489150246) (w 0x1ec05182431472 0xe6c42783a09473 0x237451c884c909f 0x31c05186070c16)) (q (w 0x1b3c26e40a3861a 0x213a063c54908ba 0x28c42b430d8e5e 0x1a464d40a3901e) (w 0x28e6181832091bb 0xdfc2f586b30691 0x242c46183bb0ca2 0x3e7a535c49b093e)))) (q (q (w 0x4b446b86511f12 0x28a56dc12d2032 0x41455b40a399a2 0x2ede6a4890a956f) (w 0x2f1619282890741 0x203a620d0b710d1 0x230c57640a38146 0x10424f4aed8a8a)) (q (w 0x114a642c131067e 0x334e1f8841d1e3e 0x90c11f8ad51049 0x9c47b885e899e7) (w 0x1624318868f0cfa 0x67d8c16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(12,1013428675696337044),(43,144128933447737351),(50,100617461899412),(60,92369178460297),(61,16979255381),(63,8412530502476195242009),(66,1121523314164293729),(69,125355600289812),(72,981896878684758151),(75,1040455773099253903),(78,549707644132965457773498335366),(79,8855477612800871088297),(81,9335092931777203462164),(82,71333560125763489279221905),(83,810733700538114069),(84,1475820599486753849348),(93,72846525433434467273851046),(97,3210116305033042796564),(99,50583642497050),(103,79172421296209),(104,116010960257179),(111,761165517469425716),(113,1823973793681547270),(120,344406966280491768205171053260929884201112),(125,131947905228825),(184,9445872497403442348204),(193,6752183933051188600926),(195,126459139006569),(197,463926291520200745),(206,66800826099900788803485832),(209,1080990369707925609),(215,8228238735114278961292),(217,68007870329103000978653317),(218,68725651120160),(219,70126220793698691430146184),(220,8412688192243149996164),(227,9445746396616224137249),(233,436871705521192977),(236,92915712581717),(250,10133889077),(257,999471),(258,30225285519868054475153412),(272,1157518019946799189),(275,15089828512194930057237),(277,8892362075606959333524),(279,30226540096645993136242764),(281,2089231806845254059076751080964100),(284,124807321936022),(297,1035927981732978822),(300,626464157034187868781952508037),(302,8301967182756507205777),(304,1085497268072390852),(307,348491185451042873033025278014834819301545),(315,70126183859670450447646854),(318,8560329682331609342039),(327,75264155684703894810968198),(330,3763487110841554247684),(332,62568921720526574835605640),(337,5132011720999380514724550693535892),(343,1085493419445690537),(344,8855482117502895767718),(346,8191174121176740053134),(347,468430992672546863),(348,8191286701821307068551),(350,105015844151468),(351,594274089346039146732810502280),(356,8191345248616529993875),(359,8781474434586324025489),(362,6715299436706505596949),(363,2292169807570558582705734958514182),(366,139103052759068),(367,6678523091085048389780),(368,277325772619590373231051546670),(389,4868352778878434329160778991796374),(390,508924351286919172),(396,14967038156),(410,104465886920839),(411,222105577119788),(412,8254824484),(419,1130507972356915350),(425,76471531784143406464417855),(426,30829748429675369062522886),(427,824242854582960260),(432,76473782494107423305220253),(433,981889732597473426),(435,124258908332187),(436,14966907031),(437,9335097462319832473764),(454,1139532216391024797),(457,8892371092701952942230),(459,59926940893229),(462,62126567981073),(468,3099395315889445421062),(491,224306412503116),(498,6493961058811382956168),(503,8560329707623531487365),(508,1153060606586691772),(512,9335178524913900683425),(521,4058707082415199346758),(523,27113005169),(524,224854020571180),(525,1013430876867567764),(535,1085494518219399313),(544,101553901355195060925857825),(569,596758434119240263244606505128),(578,66801010733996155004666020),(592,62128916865049),(594,454910295165706265),(596,192970331111500),(612,62129655578671),(614,5192910944804508061749052024553624),(618,34155917976805157674156057),(620,52232909922324),(621,1139510223205376148),(626,1008928926440472731),(627,67103352950413652806238343),(635,222109738319916),(644,468396903785209861),(657,8781695141208057848015),(669,1026939476591943827),(690,2751701009),(695,4169464099250867585028),(696,9335178533710866424028),(709,9445746397715736690841),(713,222108194734179),(715,77380587534781986460991645),(718,1031423831812767798),(719,13503566162689427882046),(720,3726688205987186515988),(721,4021863141561068068946),(722,30830818372360688690577412),(724,100617260753062),(728,4612194982366663966756),(730,20605326119331164377508251374140653612),(739,4095650118955552137298),(743,17531453764973553806098438),(751,4868332964280174423327107244474504),(788,37783101318059662709833774),(792,76473450434700800018735264),(794,626466576951970530033482834068),(830,23386847569633645592039927067964724103721971384480),(834,348491185268498708906250082530415284035734),(837,563003284902903825),(841,77380144848956866097332399),(870,42540427911504256962039218507670282397),(875,1017933926403367090),(878,30225433125349140077887494),(882,7583752233),(886,184665178586136583),(912,213856219611140),(913,55528894341140),(914,216055242866692),(915,1992356458997280194564),(916,4169464113549619372064),(917,117661771554950),(918,12483657775),(919,222652312633348),(920,3318039),(921,9445854485198653915232),(922,959366236768223379),(923,824256599484965011),(925,3318025),(926,56628540252201),(928,68725651185700),(929,29139474219027),(930,1139541013222342862),(931,3350805),(933,3252503),(935,3320765255823988736044),(936,3350807),(937,9445872513899338105005),(939,3318043),(940,8486529178192438960152),(941,810733705034899477),(942,9445746397716005126301),(943,436896998315204629),(944,3763563682484472832006),(945,9335083946570597949613),(947,5192923331761425220963724288557213),(948,3252517),(949,67102135280663800793243798),(950,85768417222709),(951,67077793103919),(952,815235655193903236),(954,238716071769702406),(955,27203708975707367282163756),(956,3350823),(957,216057927548972),(958,14646976032994075500562),(959,136903762026582),(960,77380587593330983257538729),(961,222105241501740),(962,990910679707459732),(964,77380587633869427754893521),(965,213861052039244),(966,216060075294796),(967,1819488887631061012),(968,1040435979809554582),(969,60479448195092),(970,3219781),(971,3252549),(972,3318085),(973,8560329705973257527431),(974,761192459464155268),(976,3252551),(977,3318087),(979,222657145061452),(980,218259904036963),(981,217709342736460),(982,88520954478620),(983,88520953921552),(984,3285329),(985,222852783928999253625931096070),(987,3318097),(988,3318109),(990,136905372737705),(991,3318111),(992,1837520330114523198),(993,9798991877),(994,9445872508950864920789),(996,7674552683927042113669),(998,636377351706831180215142916232),(999,8855477612801408032937),(1001,69218973125751843936706610),(1002,468429891147571241),(1004,125352446599209),(1007,633901773564576422045146226845),(1008,100061396803607),(1009,1955562061586669551620),(1010,1040457421158785193),(1012,1955562061588078952454),(1013,8412530547011919970441),(1014,8560329705973257527465),(1018,16980279383),(1026,8154420226473410658320),(1029,1040433780786299047),(1052,824256599484973088),(1059,1035953269896061033),(1061,240176387659545765620721287177),(1063,27112906784),(1065,131956831363177),(1111,463924093772251215),(1112,240186663381438535179536744452),(1113,84122774151305),(1114,84122438606985),(1115,99517413433477),(1116,104465887043734),(1117,846776247090651269),(1118,8389378110),(1119,51682885672982),(1120,68726255427661),(1121,6308913214),(1122,46733204037657),(1123,46732935602201),(1124,382835107532316694),(1125,136903760986196),(1126,117661570228367),(1127,1071984270166614182),(1128,391843406298685460),(1129,67077793439806),(1130,68726724927508),(1131,60477300727830),(1132,6308683798),(1133,123710025089228),(1134,7305671852795540676743),(1135,51682885394454),(1136,959353042293014660),(1137,1130524467246309524),(1138,77380587570808037050065044),(1139,34088551882774),(1140,8818584112558756855958),(1141,9187518997881305768086),(1142,99516071190662),(1143,84122774159492),(1144,10268893316),(1145,45633289560089),(1146,1013428673683046536),(1147,495453140528439366),(1148,119307280253012),(1149,119305065365528),(1150,119307280253024),(1151,119305065463832),(1152,8117540287063797440665),(1153,1139547610426384553),(1154,119307280056404),(1155,119307280056406),(1156,1013428677844287638),(1157,60479448473622),(1158,60479448473670),(1159,391830761445163027),(1160,8188051511),(1161,1040449722765156487),(1162,8523220013704420958228),(1163,9335097462319832473769),(1164,7010469897823791005838),(1165,689132662241525788),(1166,34155733464305881229500436),(1167,76473450461726246408888477),(1168,60479448195108),(1169,117108257234996),(1170,84122639433780),(1171,9445872508951536042172),(1172,17181638776),(1173,855784546259771524),(1174,103366241001619),(1175,117110606307475),(1176,959366236432547972),(1177,855784545856987271),(1178,100617260728486),(1179,77380587633869427754893516),(1180,1153060607526084765),(1181,9445872497403912134830),(1182,108311895253074),(1183,9335025395928627650708),(1184,121510330744989),(1185,15089679859869974413318),(1186,105015844151461),(1187,9445872508950931939516),(1188,9445872508949925167261),(1189,136903761535062),(1190,8781695141206178586793),(1191,1139510223473713300),(1192,855784546259771542),(1193,9297843613625530097688),(1194,7969745628951496278162),(1195,450592),(1196,47834460618772),(1197,68010047053911997807755400),(1198,1013428677844189334),(1199,6510305342),(1200,116010759012502),(1201,1139534415481462938),(1202,77380587521269540660576461),(1203,139103053660317),(1204,46733808001044),(1205,8892375605650314879142),(1206,563003286043754525),(1207,534855084593347409656545460358),(1208,4169423581152503136281),(1209,51682885484566),(1210,118207768879236),(1211,454892702509727750),(1212,100615582834820),(1213,1121517267924459668),(1214,3691421716),(1215,8389402653),(1216,55528894308372),(1217,117110136283270),(1218,117107988676660),(1219,136904768675993),(1220,959350843269759108),(1221,117108257235078),(1222,62126568054816),(1223,62126098292768),(1224,1024092),(1225,3691380768),(1226,3691397158),(1227,707149264137011332),(1228,86321931657350),(1229,105011749986407),(1230,623994323909329235073576566948),(1231,67707742001203571661652110),(1232,5570469908),(1233,83023128215684),(1234,1810557),(1235,201766424133708),(1236,33854018585810625662386222),(1237,1139547610493493461),(1238,563003286044188704),(1239,8818584116408188526726),(1240,1040432131384615062),(1241,2140029502323630850052),(1242,76171182117838041390874820),(1243,76171182140357687318487176),(1244,139104932995304),(1245,139100905971886),(1246,76471236595698683505442950),(1247,110621214004751794283593791),(1248,7748456756011550802067),(1249,138000991436894),(1250,100615448477828),(1251,3691421732),(1252,3689754181594427990020),(1253,100617461989524),(1254,53332153090118),(1255,6308741171),(1256,139102919516317),(1257,76473118420332918764642473),(1258,9335174024058354057312),(1259,34088551882790),(1260,139100905914525),(1261,423386199231766535),(1262,633901773527709959895014596805),(1263,633901773527669425848832401568),(1264,100617461874836),(1265,99516339626118),(1266,6308741179),(1267,626470506182461410585037144232),(1268,3800484171886811750438),(1269,9445872502353861918877),(1270,125355600846953),(1271,1139511323186667653),(1272,53332153114694),(1273,8389492828),(1274,3691421734),(1275,1139534965237235890),(1276,53332018634781),(1277,860291444757594268),(1278,8855464076159572877366),(1279,8389402709),(1280,1153058409375523029),(1281,6510067737),(1282,12818587673),(1283,6936791016166615302278),(1284,117112149426308),(1285,11275214897),(1286,11275214880),(1287,68727664943149),(1288,92366560829465),(1289,1450016),(1290,9445818464106941382688),(1291,563017031214415921),(1292,120411020517526),(1293,508960090515308561),(1294,51681207705638),(1295,113260906021007),(1296,218254266122244),(1297,50583239548948),(1298,414377898519330841),(1299,75868175800576053846638739),(1300,55312525679960935505780818),(1301,9335137992517053178016),(1302,131956697178221),(1303,103366375415941),(1304,116562259910788),(1305,1017933926738911410),(1306,30831298140847686851944473),(1307,201764276387884),(1308,3959857172),(1309,563017029805252677),(1310,127005875298344),(1311,855784546192687254),(1312,633901773527669425848832401556),(1313,127004800630824),(1314,103366375415972),(1315,126451958227045),(1316,9335092936727086907549),(1317,5132021627241143162642947913285789),(1318,1040433780048076967),(1319,1139534415614607388),(1320,382836208453320729),(1321,76472675441732034132869265),(1322,125350030385157),(1323,1031424932129906845),(1324,8560320698774942154901),(1325,76171514145718367237251220),(1326,68010268698602297288294545),(1327,436896998315204628),(1328,563000536660877337),(1329,563003285439946777),(1330,217707194990636),(1331,563009333559468052),(1332,68726725247027),(1333,8523220012051395698710),(1334,103915996954781),(1335,8560320698775009263749),(1336,8389361747),(1337,68725651447876),(1338,16107503665),(1339,9224371956933029675165),(1340,436895897662758932),(1341,116561924366501),(1342,508962286787174438),(1343,1139532216391082190),(1344,100063141765152),(1345,85772108210197),(1346,382835108740366361),(1347,756695457309204614),(1348,99517749108884),(1349,468400752277233669),(1350,8117553768722064375948),(1351,8560329633396966277175),(1352,436900846605959197),(1353,391858252256043033),(1354,454898200537628678),(1355,76473450434699700372865184),(1356,122602056810528),(1357,7583637536),(1358,68725986992148),(1359,108308070047826),(1360,247720521641435143),(1361,113263389155483),(1362,4501510013224797978668),(1363,238708374114467845),(1364,14362091615),(1365,139103053717710),(1366,6494042131851214160008),(1367,47833453846550),(1368,999917878962200726),(1369,16106463264),(1370,108312969494662),(1371,8117526762517664342163),(1372,62870636653085369849487502),(1373,8389361715),(1374,68725651185684),(1375,1044931881580167208),(1376,117110270566547),(1377,3154452512),(1378,72845455256526777146785932),(1379,8449599696438547349637),(1380,959367336481177747),(1381,136904768659609),(1382,71335183677961894102401192),(1383,1126024165952250003),(1384,594278926303732231058777817224),(1385,1139529467276009619),(1386,9445872508950931685533),(1387,33854018585804027250196524),(1388,68725987065885),(1389,8560329629548071542809),(1390,2751725585),(1391,9298019300196190748820),(1392,815247201072816281),(1393,136904768168020),(1394,104465887019161),(1395,15905824860),(1396,8389378103),(1397,68725987008567),(1398,8560329635047307460663),(1399,68727664943205),(1400,67625669918740),(1401,5111761501465225093726588064071848),(1402,136904768757913),(1403,990910679572062229),(1404,68010194893611054185111712),(1405,972895731307806868),(1406,3221463065),(1407,279791980295349415884060155910),(1408,2109620692289712716710386317246500),(1409,136904768676053),(1410,4058752127208035762198),(1411,30225322444884697820577798),(1412,8117540287062857785477),(1413,140754200305879),(1414,1153060604975915181),(1415,7674633757517434462344),(1416,67077793439838),(1417,562996688168656916),(1418,140754200305877),(1419,136905372786913),(1420,1044962122512515238),(1421,1121523316177813670),(1422,1013430327178879174),(1423,972895730301067411),(1424,118209782145156),(1425,8302003222551192674454),(1426,42540326459838530041848233088584515736),(1427,495453140528439334),(1428,8389304349),(1429,9445872508951535780027),(1430,109413689344135),(1431,131957435981998),(1432,4095641104608263618604),(1433,8781695141208258961583),(1434,972869339471618183),(1435,62129320009766),(1436,7969808689242353901701),(1437,508963939410296894),(1438,1139547611097522392),(1439,8389509214),(1440,77380144799411771631329440),(1441,9445746394417134698656),(1442,77380144799408473029337248),(1443,77379554463061318959366301),(1444,1040455769877504071),(1445,576949881743031782161245421718),(1446,972865490711134341),(1447,136904701681880),(1448,70126147164368727669645445),(1449,1121528813870391512),(1450,1139510222534189209),(1451,9445872501254350430382),(1452,779215654804922503),(1453,1040435979809603759),(1454,1013431976379195575),(1455,103366240837765),(1456,76472675441738631404036244),(1457,126451958226985),(1458,9445872513900143747260),(1459,1044962122310688903),(1460,7969952822025031950489),(1461,124807187701924),(1462,124806717800596),(1463,968391031027835033),(1464,1080989266169765993),(1465,1040432131183132807),(1466,67102135271650004267352209),(1467,1135011021691650204),(1468,68726725189661),(1469,1031423832416747653),(1470,9445746397715736297553),(1471,131403921899695),(1472,100617462079638),(1473,9335183005420965167254),(1474,4021858607171692167176),(1475,959366238378991749),(1476,508966138500931632),(1477,131951059410985),(1478,77681785940487368946647176),(1479,999899734335553686),(1480,544992186539229222),(1481,1139540462862303355),(1482,1080961229026295973),(1483,6494006103054195196039),(1484,954848893111279751),(1485,104465887043719),(1486,9335065929974743187604),(1487,12064675088394053337134),(1488,9335178533710396661980),(1489,1071984270167023814),(1490,7969952822021810364549),(1491,972878135564640404),(1492,77380587633865579531305157),(1493,8389509182),(1494,131949516365865),(1495,1130533264211607716),(1496,77380587570812985120686244),(1497,198175976998354948),(1498,125355601207437),(1499,70126220681059766974865430),(1500,125352446664809),(1501,9298240002412830990441),(1502,34155733464288837255610372),(1503,824251651749724292),(1504,77380144799411771899838671),(1505,66498890031610683836121220),(1506,29140078297108),(1507,55528894382121),(1508,9445872506201682968733),(1509,121502545199136),(1510,990909030103941189),(1511,563012082606710825),(1512,1121514510957051925),(1513,6308716599),(1514,103366241173637),(1515,1031427681043259561),(1516,12819292332),(1517,3136320334185749331972),(1518,55314923963856646805159944),(1519,508960089911697440),(1520,1080994217999302821),(1521,46733808017428),(1522,140754200223957),(1523,31131979875570177766735876),(1524,77380587534779238151790760),(1525,626467786025539745885078233245),(1526,1787959290313760772),(1527,1837530776884428881),(1528,15053052131384536842321),(1529,9445872513899338244253),(1530,4169459613798752714829),(1531,1130522268155822230),(1532,144131132672245765),(1533,495452590638030889),(1534,3173083187703512612868),(1535,118209647976595),(1536,37480722248671019093557292),(1537,10470006881),(1538,15053052124237241425952),(1539,8254840870),(1540,1031429330310701213),(1541,47832917008403),(1542,34088551653395),(1543,1117018059497611305),(1544,8560329690577946525758),(1545,53332421115933),(1546,53332421550112),(1547,100617462005910),(1548,4501460462632102674469),(1549,1080994217999442092),(1550,45633893752854),(1551,1564720),(1552,25389360799403214108672004),(1553,1026918033095172228),(1554,108313439338637),(1555,770107),(1556,125358017388709),(1557,1153060607123431581),(1558,139103053717532),(1559,3837386691973973729321),(1560,8117540287063797440669),(1561,8412562074958963245224),(1562,8117540287063797440645),(1563,9335137994716411764893),(1564,62129320009798),(1565,34155991781788153232621605),(1566,3691388975),(1567,247725470047715335),(1568,139104932864084),(1569,53199119357155448965939336),(1570,85772108308513),(1571,508966138500931664),(1572,8389533797),(1573,68727060865116),(1574,990910679573217301),(1575,972895730905170070),(1576,8389361723),(1577,14429642884),(1578,8187682863),(1579,6308634671),(1580,5132034007245998791142273891672214),(1581,34154478937087882186514438),(1582,4132476041012858945552),(1583,468430990793433129),(1584,66498779238544706290983045),(1585,8389378095),(1586,1121528813467664553),(1587,418881500093194260),(1588,8855256894083166806069),(1589,14942367147398458343440),(1590,468430992672219143),(1591,468430992873758767),(1592,382828510462550021),(1593,486445391383175204),(1594,30528771529027799841030148),(1595,1837520880608591948),(1596,3837386691975785865248),(1597,217709812637772),(1598,486445941273698372),(1599,1513271053555212304),(1600,70126220951341721758015622),(1601,2515249074903823188992562502352900),(1602,423386197420032007),(1603,31133160660864922755940356),(1604,37480832969660160073408558),(1605,972865490711117956),(1606,544992186538844167),(1607,990910129817288852),(1608,1564704),(1609,67076719501344),(1610,68727664844845),(1611,483360),(1612,36875816571962240474120224),(1613,7305658333200229924999),(1614,4501496501875354517541),(1615,62128917299217),(1616,122405252013124181435760646),(1617,414377896640176147),(1618,1126026915805282482),(1619,3837377657284981891077),(1620,8523220018652223955007),(1621,8117535783463230546077),(1622,12818792542),(1623,968378385771675814),(1624,972895727079120967),(1625,77380144848943668064821359),(1626,815247201408360596),(1627,7382483003),(1628,68725181653069),(1629,33853944789827131569438764),(1630,32946549363266367393218604),(1631,222105241526313),(1632,1139527815861141661),(1633,626470203840308021487759237253),(1634,8892375605650314944687),(1635,70126220933327874010955926),(1636,9297978721614351212598),(1637,752158315127275528),(1638,3468393252709913182252),(1639,1139540462862303419),(1640,98961885421593),(1641,8855450585157537947845),(1642,139105066926284),(1643,16040018014),(1644,72845455265533976401526924),(1645,549710667369743584149977751590),(1646,999917878961037335),(1647,626467786025566774630070681732),(1648,70126220951332925597876358),(1649,222657614962764),(1650,65287897906426778783719557),(1651,8523395679932774531204),(1652,66498484090639526938181777),(1653,8892267488468502978700),(1654,127005875388591),(1655,959366238379032733),(1656,6493974569610130817159),(1657,5192923329041010049377894836650012),(1658,3837386693622704234528),(1659,132503634845865),(1660,130307430326404),(1661,1468220762757849127),(1662,33853944789819434383802372),(1664,77380587552798587014054061),(1665,468430992672694351),(1666,7674638256168252850309),(1667,3020161041),(1669,1080990360916385847),(1670,454914145603756037),(1671,123709890928846),(1672,140754200223897),(1673,33853944789819433645621292),(1674,515044718053547161499015979150),(1675,53332622876701),(1676,100616454529047),(1677,53332488675360),(1678,67102983767830900373586054),(1679,68727060881502),(1680,139104932864216),(1681,139104932864153),(1682,9335065929974743072916),(1683,9445872513900143747292),(1684,77380144848956864553672879),(1685,4665489063924366846413394807013524),(1686,69521536635570077949935753),(1687,123709488251033),(1688,8560320698775009042565),(1689,7969817696441138839687),(1690,8191327264458147291289),(1691,131952670613609),(1692,855784546259615879),(1693,131404995559591),(1694,7969808679346279424133),(1695,689131017068421252),(1696,139104932995288),(1697,7969961814377993674887),(1698,69521204589670402033369222),(1699,1035946675980648595),(1700,1044962118283944007),(1701,118757524643975),(1702,62129319952446),(1703,7969961801733609947271),(1704,1049447026616762533),(1705,972865490711117959),(1706,972895727750684820),(1707,70126147164364328347664516),(1708,9445872513898734067886),(1709,68916630855267512113897604),(1710,8412530547011919970436),(1711,6752310062972779307028),(1712,9335178527112722612397),(1713,8892375604550803300525),(1714,140754200436967),(1715,9187550532977523703905),(1716,1085497268072390820),(1717,140754200436965),(1718,5903665252851260727429),(1719,1121526065091354820),(1720,6457112614906776092808),(1721,100615448576132),(1722,12282159236),(1723,972895731307823254),(1724,9187519006128649724039),(1725,139104932995301),(1726,1121527164602982497),(1727,140754200355045),(1728,62128246104143),(1729,9445872506202488479932),(1730,1031423832416821381),(1731,7969961830873688367239),(1732,100617260679303),(1733,508966138433806372),(1734,990910679573217413),(1735,67077793439799),(1736,887312492832915590),(1737,238708374383042582),(1738,53327991848980),(1739,139102516584605),(1740,436895897662758937),(1742,56630687948822),(1743,8302025742199402438809),(1744,6678405983748827086872),(1746,8302034753247350358097),(1747,8191295734861366821014),(1748,3689691127350883926025),(1749,9335178530960543547549),(1750,544758906216522944908151144581),(1751,1026919682631049351),(1752,972895731106570390),(1753,1121518367436087446),(1754,77379554490089513927573649),(1755,761192459732680849),(1756,972894631594926228),(1757,34087612186641),(1758,8188182583),(1759,1153058409308528856),(1760,8302007727800557535380),(1761,999917878962176135),(1762,8302007728900203028615),(1763,999917878962151559),(1764,1121518367436087431),(1765,1121528813937500376),(1766,1121528813937500375),(1767,9335137996365948010660),(1768,8560329705973257265287),(1769,3691397142),(1770,3691421718),(1771,5192923331458787924176897320853652),(1772,1139543212782297220),(1773,9999654962),(1774,8191322758109539254407),(1775,8560329677933764706449),(1776,1139528917520195737),(1777,1130525566757953671),(1778,549493036112338997),(1779,4160987161),(1780,990910679572709523),(1782,15944596504596),(1783,450608),(1784,1153060608667254995),(1785,9445872495206566863053),(1786,8302034751047790600349),(1787,47832447229977),(1788,1135039063399170237),(1789,999919528296767623),(1790,136904701575337),(1791,508967238012370985),(1792,636377653938286083874718392489),(1793,9187469458837173674137),(1794,72845344589573134576918664),(1795,126455112474729),(1796,9999671349),(1797,1062977070777794597),(1798,77380144848956864486310063),(1799,6509953053),(1800,6510067741),(1801,55528894382125),(1802,990910129817165977),(1803,972895727280881800),(1804,824256599484973119),(1805,999919528296767638),(1806,100616455241875),(1808,29140078370836),(1809,9335137994716412084412),(1810,140754200207513),(1811,126457663250599),(1812,9335065929974743187652),(1813,1040432131183288470),(1814,959366238378950809),(1815,1013428673683046548),(1816,972885831676248197),(1817,12012920852),(1818,139104932995303),(1820,30829748465705265861550086),(1821,1031424932129874068),(1822,423386197419933721),(1823,707149264137109638),(1824,1121528813736091801),(1825,131957436039345),(1826,9663946777),(1829,47834460635158),(1831,3136266277794537988117),(1832,1153058409375604949),(1834,727940178971584252433408524294),(1835,1040457421293019305),(1836,959367338091905181),(1837,8560329705973861367943),(1838,1842018980395655174),(1839,68725986992196),(1840,123709890871453),(1841,84023517582450822507331602),(1842,9445872513898734149806),(1843,702609374316797972),(1844,549711270947254737214635131022),(1845,508966138500735024),(1847,8302034750497363517593),(1848,8449626711987856973988),(1849,623994323909329235074583462020),(1850,9482765964655509372982),(1853,53332152868886),(1854,8412724196295184293984),(1855,100617059377302),(1856,1067410293070250020),(1859,116010624778388),(1862,68726859505751),(1863,563003285574426644),(1864,1121528813467279513),(1868,1121528813870293145),(1869,594282856124500891624589729940),(1871,1130524467044843668),(1872,7674633757517434527889),(1873,9445746396616225054880),(1874,1013428675696336917),(1875,307037240588872628475169177628),(1876,53332488675353),(1877,436896998047211552),(1878,8523251546599468048471),(1879,9335047913376136339613),(1880,9335137996365679403184),(1881,1139534415213011092),(1882,544996034964398118),(1883,544994935452770340),(1885,454893802491289620),(1886,1837521980522930254),(1887,83572547723273),(1888,4464575992129231691817),(1889,5192923328738667914020240177209492),(1890,454892702778163205),(1891,3837386660635610390535),(1893,139104932995241),(1894,454892702778335252),(1895,5192923325111484595281535060820136),(1896,121510263562405),(1897,47833453633555),(1898,4169459613798484017169),(1899,5192910944804581875748044407046296),(1900,128106796458149),(1901,391843405828882440),(1903,9445872508950931742893),(1904,139103322218702),(1905,423386199231766547),(1906,62129319993438),(1907,954862087519248519),(1908,1040432131183337622),(1909,75264155684703895750516887),(1910,4169432590551519699012),(1911,67103426665348848495566983),(1912,47832447107091),(1913,563017029335531597),(1914,62128917037073),(1916,7969961813278951940243),(1917,131956697145449),(1918,84122774061188),(1919,131947905556497),(1920,382835107867820037),(1921,9335178530961348853917),(1922,77380144799411770892746909),(1923,508963937866604583),(1924,1139534415213011140),(1925,103366375415956),(1926,3020103697),(1927,9298280541413258731673),(1928,999917878961823879),(1929,999917329071923353),(1930,7382720599),(1931,8302034716959037333646),(1933,3505273228957730586668),(1935,123709689569425),(1936,1022438075987951764),(1937,53332622811168),(1938,1139547611097530584),(1939,136904567357609),(1940,977398225181523992),(1943,76473044561290229835415580),(1944,1121515609998917656),(1945,30829305680793252013326340),(1947,191870819483724),(1948,2271870064389685977445135959834656),(1949,8781695141205171814550),(1950,1071983720276615337),(1952,885524789128048197636),(1953,30224768984008543076139012),(1954,1085498917339480236),(1955,17531416839961858464342022),(1957,139104932864215),(1958,222105040134176),(1959,4058752127205888016406),(1960,999917878961954963),(1961,1044931881915957381),(1962,1153060608667254963),(1963,7822122094977765023765),(1965,29017651170518961356374044),(1966,67103352950438941372235908),(1967,30225101070441715888963590),(1968,103915929854108),(1969,8560329705974398263431),(1971,1783478785128718412),(1972,13503521126143398363185),(1973,68725181423645),(1974,1031424932129742981),(1975,8744770122914773704864),(1976,117661570228361),(1977,1071984270166999175),(1978,3763541157889266212870),(1979,972865490711109768),(1981,104465886945415),(1982,68727060881470),(1983,382835107062530056),(1985,499951789131743254),(1986,7969952794534355206277),(1987,3837377660034230853640),(1989,4827785482278566801817606686490711),(1990,9445872497403911585886),(1991,633901773564580931693564100791),(1992,423386199232012307),(1993,7896134314484615553175),(1994,123709488275609),(1995,8191174119526801457185),(1996,8191250685120124027015),(1997,53330005327897),(1998,27112374316),(1999,391851654649405465),(2000,9187491977934352736390),(2001,1139534415213011077),(2002,8191327264456335212694),(2003,1013428675696337032),(2004,104465886920857),(2005,104465887043750),(2006,468430991934283817),(2007,10805035056),(2009,31131795439656287464644612),(2010,1008892084880678937),(2011,3837161484502867968005),(2013,53330475089945),(2014,283750966988161028),(2015,68726725238869),(2016,122599707697190),(2017,896316943107244164),(2018,1024108),(2019,60479649800247),(2020,68727060881463),(2021,309518561313305554164793163820),(2023,34156176249234388490338350),(2024,127008694263961),(2025,126457663250575),(2026,569519521424225365397653946518),(2027,810742502202318997),(2028,3959857188),(2029,67077122302031),(2030,1013428127954239645),(2031,2109625644049131898388847865774084),(2032,1139511323186667673),(2033,468429889603969032),(2034,382819713698390024),(2035,126452226727991),(2036,3837377684775725506565),(2037,4464575992130506661895),(2038,46733808017433),(2039,901179),(2040,143617668984422448746939432964),(2041,508966138500743209),(2042,7583809577),(2043,1842020078028251140),(2044,8389492795),(2045,13429788191944442781740),(2046,7583809581),(2047,108307734503444),(2050,761196308224704647),(2051,508960090515693600),(2052,12214247444),(2053,4612235519711716900941),(2054,27112497196),(2055,37782363340203724858834988),(2056,563017029469773901),(2057,7969880736940317376645),(2059,8449599696438547423365),(2061,1842018978516606982),(2062,554003234286264358),(2063,508963939410493478),(2064,279253417023840293),(2065,212944427136656475319624056836),(2067,55529028624425),(2068,53330475032593),(2069,824256600089084054),(2070,72544072604064736223764630),(2071,391835709247488007),(2073,722988418703555085364703068164),(2074,77380144799410672119685280),(2075,508963938873499696),(2076,824256599484997779),(2077,62126567923729),(2079,5192923328738667914012543595815060),(2081,71939609680763667063554182),(2082,5192923331156408881806552664875160),(2083,42041724001886446529680004704707731613),(2084,1139543212782469326),(2085,72846340961463739788607638),(2086,127005875388551),(2087,8389353557),(2088,1085491219885859022),(2089,68725785616455),(2090,3837314625581896466439),(2091,68725315878991),(2092,123710025187532),(2093,2089311044680134223620899460161575),(2094,4095636590559383044100),(2095,29138400387077),(2097,27112341536),(2099,12012920868),(2100,62128715710511),(2101,71335183677961894102442152),(2102,117270416693095596282044460),(2103,14631403599),(2104,3556933651),(2105,3763586205431351590988),(2106,684602674402205737),(2107,222104637480992),(2111,463909798443147286),(2112,633893310309008307950621294620),(2113,1783494178157273166),(2114,222105241460768),(2115,9335174030110769184956),(2116,1992356458997481521156),(2117,8191178622027588354190),(2118,7969817686545534189704),(2119,139104932864024),(2120,633901773564567414845756317716),(2121,119860458823823),(2123,127005875339414),(2124,972878135564640392),(2125,22541666254865),(2127,5132024103121443089840328007811204),(2128,17531453764978501876858886),(2129,14966177854),(2130,8707894651363545030829),(2131,5792966772361092276360),(2132,4169432587251776741424),(2133,9445872502354197463197),(2134,29140413947945),(2135,633901773232535033667653132438),(2136,959367338091946117),(2137,544997684567400496),(2138,139100368904339),(2139,139104932864213),(2140,1040432131183100036),(2141,9187519006127643050119),(2142,9335092936727086932146),(2143,77380587633863379769737373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19841ef8cf71d61 0x1aac36a86d30bca 0x10842f5468f8c16 0xfc46698a4d07be) (w 0x33fe761858906f2 0x18c433e8daf0799 0x2ee30585890176 0x1ab43698cff0919)) (q (w 0x3b0c3c483710d56 0x209c0ef85270b12 0x209c82386fe86e3 0x182c679868f10ae) (w 0x354248859906e2 0x19f6293853d01ca 0x27e4128f61013d 0x395c640804f0615))) (q (q (w 0xf7a185c6070b2a 0xeb42f385e5084e 0x1b54369848d149a 0x33fe30385950d5a) (w 0x1b3642f86cd105d 0x215c41381df0615 0x247c413437186e2 0x19f41b8860b0d9a)) (q (w 0x39406a84910a4e 0x239233ec53d0146 0x14d449f848f13ba 0x1caa4eec491099e) (w 0x198c825869902a2 0x1f7c56a837905de 0x14d4121860b1f1e 0xfbc6ba90ae8d33)))) (q (q (q (w 0x14d434c89dd0c0e 0x124433e885d105a 0x19f605180e501aa 0x1abc3638cd71f15) (w 0xc547c5472b8d56 0xfec1bd86691e42 0x24dc1508f6107b2 0x1f7e39586ff0df6)) (q (w 0xe4438786c71cc9 0x209412187df06fe 0x1b1c656872a8fbf 0x6bc35a83508e57) (w 0x1bec1fd8403091a 0xf7c1bc872b17b2 0x15d42ab85511d86 0x12441b888571486))) (q (q (w 0x2904293825501ca 0x16643ef8cad81aa 0x1f7e29380e501aa 0x32b60728cad105d) (w 0x340404f8cff0dfd 0x27e30385270b2a 0x3cf41dd86511219 0x149c67f490d9cae)) (q (w 0x395c1b4868499af 0x27c1b8860710ae 0x340466b86ff01ca 0x32b424886070b2a) (w 0x28c06a85270fbe 0x48c5db849e813f 0x1cac37d86412096 0x236c05d4369904a))))) (q (q (q (q (w 0x1bfc1bc81df1456 0x149c34786fb0c7e 0x33cc1b4891f0922 0x394293809f0c16) (w 0x24344ee409f8146 0x27c42e882d0d32 0x28c07280d50922 0x394413409f8cfa)) (q (w 0x149c0ef8ec28177 0x1f54524883a86d3 0x77c81f436986d2 0xe8c1b4885f19da) (w 0x1d9c35686af091a 0x33b21b8c52716e2 0x16244ec87890d5e 0xdc443281df1d86))) (q (q (w 0x33b485543718a4e 0x21ca33ec6af10ae 0x10c441e86859fe6 0x1bec30f81df0b12) (w 0x149c29e8d370cfa 0x77c13f8a4a8d1f 0xdc434788652156 0x14f429380d50176)) (q (w 0x1a66823883a8d1f 0xc7c35285ff0b55 0x1a24366869903f2 0x335437f86fb0c3e) (w 0x77c7828a2b0b12 0x1a6629389e70a4e 0x16247aa8689119d 0x77c124866319da)))) (q (q (q (w 0x209c34c886515aa 0x394248853d0d1e 0x29aa347c5270146 0x276484b82490246) (w 0x217a366c3791076 0xff41b481af18b2 0x3354378848d0746 0x3b0c1bc86ad0d5e)) (q (w 0x155c2938a410aea 0x309c0fc82d686d3 0x218c42f812b02ba 0x6bc22a90970936) (w 0x24dc1fd8403091a 0x171436683690df6 0x15d4761837916e2 0xdc406a85271482))) (q (q (w 0xb5e43a80d50176 0x1b342c484310d09 0x187c69b852703be 0x149c33e86ff0df6) (w 0xdc61d683de86d3 0xdc424686ad217d 0xda429385570aa2 0x77c525436981aa)) (q (w 0x2194855827f0a4e 0xb5e05d82d706d2 0xda61ef86cd1291 0x270c24683fd035d) (w 0x1f52201c6ad19aa 0x100c246885f0746 0xf7c31f86fb0d5a 0x155c2a883690fb2)))))) (q (q (q (q (q (w 0x35424886990a4e 0x149c4f380a301ca 0x100e1248ad486d3 0x28ac35981512085) (w 0x9fc0ef8ced212e 0x219456a86630492 0x209c293849106d2 0x28c072868f05ae)) (q (w 0x57c02c830c85af 0x21b21b4c0d901d2 0x3ba204fc09f05ae 0xfd41fb8f55035e) (w 0x2fcc76189d9099a 0x155c2a8872b07be 0x77c24890450a7a 0x28ac07841af8486))) (q (q (w 0x3c60ef8491035e 0x56c535853d1dad 0xda413182230742 0x77c24882e70c02) (w 0x6be07288291106 0x18fc4a48f551491 0x6bc4408a2b164a 0x293c0ef80f1107e)) (q (w 0x27c42c887b1052 0x39406a807b0922 0x1354419409f8146 0x1352078c54503aa) (w 0x9f20d7c86303aa 0x3544ee42d78486 0x33b41b043698abe 0x14d449f86ad0d6a)))) (q (q (q (w 0x133612489ea87ef 0x12441b484cf07ed 0x394078855f01aa 0x15142e281af0b8a) (w 0x6be0ea897081e3 0xda62018a051d59 0x3c4413853510ae 0x3c604f80a301ca)) (q (w 0xda21fbc60b05ad 0x6bc440856909da 0x3c442c882903aa 0x171403d809f0a8a) (w 0xc3204fc0a301ca 0x364074812b02b6 0x3c0c1db8e9e81e3 0x330c74d81a90112))) (q (q (w 0x6be0ef89d916c2 0x5440a58259001d 0x1fe40d7827f16ea 0x3540e8825983be) (w 0xc2c03d80e5149e 0xc3624881df0a7a 0x213c07880570e5d 0x36407480d504b2)) (q (w 0x14f403d80e5149e 0x14f4185830d10e6 0x15e05d849103be 0x2e7472b857304b1) (w 0x126c24f84550776 0x394527815b03a2 0x127a12cc0d500f6 0x3c439781670076))))) (q (q (q (q (w 0x21cc42780d901d2 0x215c05d805704b2 0x15e051809f0e3e 0x233c0a889af0bcd) (w 0x9246768b8f0d66 0x9340a8805284b3 0x3c03c83c90132 0x1234043808106e2)) (q (w 0x1ab436981a9156e 0x1e61b089d916c2 0x54424683b3001d 0x33b45c786b5062e) (w 0x9640d7407980f2 0x1e60ef80790c3a 0x1ad41b88ced035d 0x155c2a8893f091e))) (q (q (w 0x124405d80790ae6 0x1ec0728a4f01aa 0x27c42b80a30e3e 0x21b202bc7f500ae) (w 0x15e04f80570e2e 0x127c48584110529 0x151406c80e902ba 0x1c7c1fb885680f3)) (q (w 0xdfc3e040878abe 0x56c7fb834b1e46 0x11544e6849b0246 0x133c413893f0d6a) (w 0x3a407280d50922 0x26642b85450abe 0x4ac84b82871161 0x75403c81670246)))) (q (q (q (w 0x21c04c8859107e 0x171403d809f00ae 0x213405180d901d2 0x242c02c905c80af) (w 0x1bb203cc167093e 0x118c53b40878256 0x39ea04cc5350da6 0x334402b409f825a)) (q (w 0x209416b882c80af 0xd2401381b68177 0x54414786b31e42 0x217447582431aea) (w 0x6be30689ab0922 0xeec3288a430bd1 0x6bc2a2849f1216 0x215a0d7c60d04aa))) (q (q (w 0x12440d7812311d6 0x6be02b80a301aa 0x26ac0d785350175 0x15c30680a301ca) (w 0x90c13e887a8177 0x1ec05d88591206 0x290205dc0570c1a 0x21b438a84c11b7e)) (q (w 0x6be02b80a301aa 0x2cf40dbc4c110d9 0x1e20d7c057035e 0x151406c80e903aa) (w 0x21cc2fe886e84b3 0x171412c883c84fb 0x964078887284b3 0x38d40d780bb0146))))))) (q (q (q (q (q (q (w 0x15e6fb87f500ae 0x2132051d0770741 0x118c1b8405780ae 0xb9c16c8f328177) (w 0x37546f789f50262 0x152422e849a81e3 0x15e02b880e835f 0xc7c61e8257046d)) (q (w 0xc0439287730732 0x3e212cc9f5070e 0x2ef207cc7210e7e 0x117c7c8428fa112) (w 0xc2e0ee8a52852b 0x3e4844845f0935 0xda61738e0e861b 0x1262201c9791229))) (q (q (w 0x29d41cc44d59692 0x514126835106fe 0x100c19082ff001e 0x15c06a81010222) (w 0x15d6013908c8807 0x19f617382e90fe5 0x1bfc4f58391068d 0x10ac2ae46859d86)) (q (w 0x24640e085eb0312 0x27645ec8097133e 0xa8e151868506f2 0x15a342ca0b0731) (w 0x10b4029468f8032 0x2414201868e80a7 0x100e436805700f6 0x14e1e480530bd5)))) (q (q (q (w 0x135646184d50e21 0x2b2201c4031099 0x35480440ad811e 0x130c2018e2f0d1f) (w 0x23ba34cc84d00ae 0x3a366c1010222 0x119469281e32026 0x15c26186cd173a)) (q (w 0x1a6634c8057027e 0x25f418f801b01e1 0x17146ea812f0602 0x4c461f40f1912e) (w 0x2144078885c825f 0x4142078c4030d32 0x149c2c68ea30f8a 0x78c201c7170986))) (q (q (w 0x1b3602b80f10d33 0x26043ea80d51799 0x15c03d89048ddb 0x1f5457b83248e7f) (w 0x224c73e876783f2 0x1ab462647c19086 0x11cc0f88701064a 0x1f0431c86031ad2)) (q (w 0x415439385a488e7 0xc943538305003a 0x16960fc8bc70faa 0x1c9e42188931cfa) (w 0x180c83585230d29 0x198439385950c72 0x11cc28f853107be 0x171424883930e7e))))) (q (q (q (q (w 0x15c0a0833302b2 0xc7c00d82588727 0x302c098830112fa 0x21742e283871baa) (w 0x3c436688990726 0x214434c805684b3 0x38a2078c0f104b2 0x42dc4364259876e)) (q (w 0x1692078c7f501e2 0x133439543938bfe 0x151441385350dfe 0x50412482a288e7) (w 0xe414742a393d6 0x99412f83051516 0xb9c300831f064a 0x147c2318486851f))) (q (q (w 0x148e0e58d92899b 0xa640dd84e50381 0x12142e042998126 0x19041498696890b) (w 0x16963558b6489cb 0x5a2366d06706a1 0x1b4c1b8472781ca 0x349a395cd270f02)) (q (w 0x198423f83710da6 0x2cf431c8d7d1ade 0x1abc5f086fc88ff 0x3a042b8473f8662) (w 0x1bb45e386ad0d4a 0x121a376c1f90a4e 0x35484847818d5a 0x10ac34b47c1891a)))) (q (q (q (w 0x1fce22186310fbf 0x20b62e08fd70919 0x356c69280331c59 0x22c608984c3061e) (w 0x1ad431f8c290659 0x149c5ce88e51a4a 0x33dc7068284919f 0x18e435586d5122e)) (q (w 0x412447248db8c22 0x149c26181130f8a 0x1ad45c383b68f8b 0x130c6cf81131a4a) (w 0x363412c48ef8a4e 0x19041bd42598a4e 0x13ac2b886ff06ba 0x13ae29386d308c6))) (q (q (w 0x17aa395c8db0e55 0xf26333824b0792 0x1c9a46dc0c50239 0x1ab412c47278392) (w 0x240e3568e2884b3 0x24366c186ff19f2 0x99248ac6ed1079 0x96248bcb8b1d7e)) (q (w 0x1e2629387891be6 0x246626085271bad 0x13363698ba90999 0x360c37f85b31205) (w 0x37c471445b38a4e 0x240e29383710e8a 0x16ce26085b31355 0x247e43985f710e1)))))) (q (q (q (q (q (w 0xed249bcedf02e1 0x20f249fccdf07b2 0x41543974971a04e 0xc0c182801d197e) (w 0x2f1c3ea83250d4e 0x3d1a4d7c5ff03f2 0x279e35389dd9c26 0x26be0e789af0741)) (q (w 0xea400e80d90619 0x3adc1f589af1302 0x20f40fc8ec11fd6 0xe4a00ec07b0a8a) (w 0x20f4438805702b2 0x21b418d8971003a 0xbc468a401d90de 0x140c2b6430d84fe))) (q (q (w 0x304c3d390848727 0x73c791856b1d56 0x30ac2a28c27104e 0x7600e883d109a) (w 0x95c75a43a990da 0xf0a281cc7304af 0x17441598411173e 0x1c444e7833b139a)) (q (w 0x39ec1c381311186 0xc7475b44118a8a 0xc761d089771912 0x25c6071890f1941) (w 0x47f5812b00f1 0x309c8428971000a 0x1c2412b8b0080f3 0x16441d0839b0706)))) (q (q (q (w 0x1e603c85490a96 0x4bc14a838b2141 0x27942e742578602 0xa5412b831f025e) (w 0xa7c68a412f8602 0xd740dd42578162 0xa14659870a853f 0xd765b28b2b0d8e)) (q (w 0xe8421882d10d2d 0x23c40e045cf8ad6 0x108c20f84470fde 0x1fdc478835092e3) (w 0x27ac15d82f10fde 0x25c4272869706f6 0x173c0e281d503ae 0x1c2c488837f0ca2))) (q (q (w 0xecc1b885450e1e 0x18e47aa831b0f82 0x1b4c36a86c70d5a 0x12323e0c9271a4e) (w 0x2132193cbb1064e 0x2e0449b47c18f82 0x73c412880711e2 0x244432885cf03aa)) (q (w 0xc9c1d985450e16 0x1ab436387c11856 0x173e31c8d27124e 0xdec4fd8141053d) (w 0x95c09782f7104a 0x254186835d0636 0x20845558807100a 0x10c40e281cf03ae))))) (q (q (q (q (w 0x151475485670ad2 0x14d427686390db6 0x95a097c5cf0a62 0x26ec04d844705e2) (w 0x75c4118aab100a 0x1b6c68d81c5039e 0x26e298853509da 0x25410b830d0509)) (q (w 0x2aac4028485088e 0x7140e781d71046 0x2cac35586af1a36 0x14c4097809b16ca) (w 0x1b6c2e784ed0a6a 0xa1204dc3a90c72 0x26c436412f85e2 0x95e6ba83508137))) (q (q (w 0xa7e85986530a05 0x28a2186c10d104d 0x1bfa1aecb110d3e 0x26c439437b8f02) (w 0x40347558c6a8753 0xb941cd856b1e46 0x12162a283a105b6 0x19da281ca0d0751)) (q (w 0x173e32990b31ff6 0x124443882a310ad 0x173c4138535021a 0xa3c0f984190fba) (w 0x151461385990db6 0xe6400e83891bde 0x73c41e82e70c02 0x26c28181c503aa)))) (q (q (q (w 0x407a04dc84d0752 0x3ba41a788310446 0x20944dd830f0282 0xe641bf809b1856) (w 0xb9c3008def0a8a 0xea428181cf107a 0x15c1ae88188137 0x26c403880d1856)) (q (w 0xb9c30085451bde 0x140c0ea81cf107a 0x11cc438409b8752 0x1b1c329891110ae) (w 0x73c2a286ff1f1a 0x2a6c0e78c2d1536 0x7404d83a9107a 0xb8c19b401d90da))) (q (q (w 0xe4a04dc3a10736 0x22d414c428f886e 0xcde79b85148547 0x2fe21d4c06702e5) (w 0x174553447380ba 0x19541de88f68a07 0x173e755856a8a2b 0x159a32ac44707bd)) (q (w 0x173a220c5690882 0xb6c1d0469f8a8a 0x126c01f8f748f03 0x2fc35447c18932) (w 0x14fc2798568900b 0x2834242883c8a7f 0x201e1788298890b 0x5045648bd90545)))))))) (q (q (q (q (q (q (q (w 0xc2c42b827f05e2 0x1fe42088535021a 0x73c0e28491104e 0x21cc2af848503ae) (w 0x1ae4336871e8547 0x76151855f003a 0x203a151c1d5101d 0x7624281d5003a)) (q (w 0x26ca242c19112f9 0x6c15582890702 0x25f418f83a10736 0xa541808c850602) (w 0x4347508a52852b 0x104633684109047 0xb824b8cc910695 0x26be1d0839b0556))) (q (q (w 0x341c63f49e59826 0x1d243a6877b0f62 0x1aa42e68aa48e93 0x4cc05c80bf178a) (w 0x12641c4803f0e92 0x1b3c4af8f150936 0x309c4f2833708ba 0x15ac2e7866d02b2)) (q (w 0xe82099cf230ad2 0x44c26d82a705c2 0x173c3368c13109a 0x4cc613856b1e46) (w 0x7420886db00f6 0x2094091895085c3 0x365c26d849b06fe 0xcdc426845d12be)))) (q (q (q (w 0x3c8c09982e11236 0x1ec36d85cf0ad2 0x36da099c411003a 0x5043fc8827021a) (w 0xb860e781d710ae 0x4ce00e84110266 0x173e3fc8823104d 0x21340398b0f09b5)) (q (w 0x1e9c04d44db8ff2 0x14fc43984330137 0x136a3a4cf230ad6 0x246c439843d0f5e) (w 0x7403d82950e92 0xa562b584310266 0x1fe44138073214d 0xcdc22e849b0246))) (q (q (w 0x21cc219843d061a 0xc362b48f230ad6 0x215c3fc81411b6d 0x136e3bb8320866f) (w 0xaac171833701aa 0xcda3a6c3a10736 0x10cc21e874d124a 0xa54186853f10e6)) (q (w 0x1ec36d856b1e46 0x1d22099c133003a 0x173a14ac1cf0822 0x104477f87f903ce) (w 0x15a421884ed104e 0x2372186c01d0ad6 0xb24007813f047a 0x2ac20f841d00fa))))) (q (q (q (q (w 0xc2c04982ed0bbe 0x4342e787f900e6 0x104461681d7104e 0x157c14a830d038a) (w 0x39fc5f54295803a 0xb84099430d8282 0x4ce2a2801d052a 0x127c20484f31905)) (q (w 0xa562b585691e46 0xa547b384390725 0x2884392873900c6 0x203a06bc01301ae) (w 0xb8604f82958266 0xcde35184930ba5 0x2a21c9cf7b1261 0x58c0b3845f01d2))) (q (q (w 0x104624f83bf0936 0x58c22e80e91905 0x107e79185690936 0x107a170c2e110ad) (w 0x59c24f84350076 0x321a208c56b0822 0x14fc0b48c5d00b6 0x3a9a20fc3bd01ca)) (q (w 0x1a8c22e88f318f2 0x35c22f8c208927 0x126c24f80130076 0x1a52009c16702c6) (w 0xc7443786110c72 0x17341d086a905a2 0x257c78a83890ca2 0x12540958431184e)))) (q (q (q (w 0x49c20f8ea709ae 0x15ac79182550822 0x15a436d807b077a 0x35e4398295003a) (w 0xe8407286710f25 0x135c58844118ad6 0x126406b84111d4e 0x1ec36d8493115e)) (q (w 0xa542b4856b1e46 0x4cc02b8871109a 0xd4c50140d78a8a 0x1a345df82748267) (w 0x1c0402a871f0d0e 0x8245c181690dfe 0x3c2c52280d5020e 0x157c35c90b10266))) (q (q (w 0x4c276812305c2 0x95403d86db0ad2 0x35c18d8295003a 0x4e14a81d50a8a) (w 0x3bec00940d790a6 0xfd41f885ba8267 0x171c78a429588a2 0x61c009435388ba)) (q (w 0x309c1a98f388823 0x1a7c43883a118ae 0x107e2a2866d039e 0x107c41385350619) (w 0x7417084110bda 0x1944490430d8026 0xb4480686950512 0xe841cd87a70862)))))) (q (q (q (q (q (w 0x14fc34f856b1e46 0x21c220fc545039e 0x15ac7918ea706a6 0xa8c2a2869f0ad2) (w 0x1b6c426830d083e 0x18e400985ed00f6 0x8ec13742a38822 0x2f5c1b789bb19ee)) (q (w 0x7420882a30422 0xa8e17080130bda 0xa8c00985ed05ad 0x3d0a009c01d05c2) (w 0x2f1419283050256 0xa8e072832102c6 0xa8c16bd05f02d1 0x4c06b42a381ca))) (q (q (w 0x4ce009813281af 0x26c402b87cf1265 0x395c21383cd009e 0x4c06b81331e7a) (w 0x4e248801d05c2 0x2174449902710a1 0x1bb4437401d9086 0x7406bc84d107a)) (q (w 0x21b200ec8470026 0x71450a41338026 0x1f1420184430cca 0x379c41842e18e2e) (w 0xd4e7d68387061b 0x20940e4807910bd 0x203c41e835310c2 0x4cc38b8c2b05c2)))) (q (q (q (w 0x24dc153801d108e 0x7409985270e2e 0xe6a00ec6b90c32 0x41442c442e1838a) (w 0x2444168853d0fe6 0xe1c1cd81c51bde 0x15c436986c70e2e 0x7442b85270c72)) (q (w 0x243c397401d8266 0xe841c18cbf01c6 0x23921a9c1c90736 0x38b469288cf0b72) (w 0x1c5c29381130986 0xe0c5f34403861e 0x4cc70380d68823 0x107e17287f881af))) (q (q (w 0x28ac0e281e50742 0x149c5d086d306e2 0x124c852882c8927 0x2e8435586ad107a) (w 0x149c06b86391c46 0x100c40740d78266 0x100e099801d01ae 0x24dc0e482a700f1)) (q (w 0x100c438886f104e 0x1c5c6158527107a 0x1e6703813301ae 0xd1c33282bb0d2d) (w 0x3b7c6ba893717b2 0xc9c1d983710886 0x388c5d086ad0da6 0x7406b80790c72))))) (q (q (q (q (w 0x7609987170a4e 0x2bf203cc1e50b11 0x21cc41380d785ce 0x3c547f7905a864f) (w 0x18943118c390baa 0x21bc2c88653053e 0x7469b883d10e6 0xe840508264853f)) (q (w 0x30043da828d087e 0x37fc1f38d810f1a 0x194c1738f152166 0xa7c2cc883d10e6) (w 0x7469b80130db6 0x40ec21f401d90e2 0x1e9c3c6900d0f6a 0x19d433b86250c46))) (q (q (w 0xa7e0a883508143 0x1aa43b983050e49 0x100e15b8707046a 0x19cc78386230f65) (w 0x353424b88d68927 0xe1c43986531872 0x174a26bc1330d32 0x1c44279c69d092e)) (q (w 0x194c1c388d70e1a 0x4cc26b8699113e 0x26427544d7901e 0x1a6440740998e2e) (w 0x4043ce44eb8266 0x50400c8b4d02f6 0x130c2efc1e30b9f 0x2d344c481768ccb)))) (q (q (q (w 0x215c0f181411266 0x124a338c37f0986 0x3c541df853d1b4a 0x353428a81e3164e) (w 0x199443186531872 0x149c26182550ce2 0x124c2ef885e8927 0xb8c85944938986)) (q (w 0x3c541df8f471f9e 0x194c61c8515164e 0x203a2efc3890706 0x7426b84eb0926) (w 0x1a643ac44938266 0x124e09984930346 0xe1c26bd07f1f3d 0x1a844ee44eb825a))) (q (q (w 0x2c9c47b870b077e 0x279a332c3890706 0x174424f8499191a 0x3d1c07487228ce3) (w 0x23dc19b83bf0806 0xe0c2c88709164e 0x49c4d943378712 0x25cc32e8e13191a)) (q (w 0x100e3888c27139e 0x273c20180e91d89 0x117c7098fbc8807 0xc7233ac49b11be) (w 0x56c2d68eb707d6 0x1aa4806897703fe 0x19d409384950e5e 0x1c1433885d7077e))))))) (q (q (q (q (q (q (w 0xe0c2c884eb0cca 0x3a454a431d8712 0x13ac19b831d0002 0xf7a19bc66d063b) (w 0x18c42c484490132 0x100c29e839b038a 0xcdc18d87170a4e 0x24ac0b840998db6)) (q (w 0x215c5ec88572162 0x149c38b884d1dbe 0x4cc27582550132 0x61c437801d0926) (w 0x4ac1df849e8133 0xcde22f8ee282e3 0x125618280d90641 0xc7627585df0639))) (q (q (w 0x384c0508c6f1e8d 0x2c9c65b83bf0d42 0x21cc3298c3911a6 0xc74201854b0a92) (w 0x13ac12a80130db6 0x9542ef8872863b 0x379c419440389d6 0x2bfa2c4c8551b2e)) (q (w 0x32dc1df80a118de 0x145461c8f15164e 0xc7420185890ca6 0x28627582550026) (w 0x21ba151c1c90545 0x124c04c81a30142 0xefc5824099803a 0x1cac5d040a18256)))) (q (q (q (w 0x35320d1c7170a4e 0x21cc32988d309e6 0x215a18ec3871baa 0x130c18e81e30b9e) (w 0x7404c81330346 0x1e3431590b2863b 0x8d47a3877305c6 0xc7618e880e846b)) (q (w 0x100e42981a310d9 0x24941088e871b3d 0x100c18e807b109a 0x26409985270026) (w 0x2c1a18ec80f003a 0xe5c85943038606 0x17543528f5f05c6 0xe5e3298303046a))) (q (q (w 0x9e416c85b50991 0x12541cbc39704f3 0x9542cc8b05077a 0x194c78a80a11bee) (w 0x3c541de83968807 0xe2411a43978ca6 0x3b94469854b0927 0xe5c2ec85d30d3a)) (q (w 0x3c5420181270606 0x37dc43986530142 0x68c2cc82550db6 0xc7400e80990266) (w 0xe5e2ce884c8607 0xdfc85883931c75 0xe4e2c4886310aa 0x37b44268119104d))))) (q (q (q (q (w 0x309c11a440381aa 0xef424b8279203e 0x124a11ac6531e2a 0x3b94469854b0706) (w 0x8d42ec85d30d3a 0x28478a83970806 0xc0c27583930ca6 0x68c2cc82550db6)) (q (w 0xc7400e80990266 0x26409981a310a6 0x266438801d803a 0xe62050c38715b5) (w 0x4c07841a38712 0x1a6409940138132 0x10941708584846b 0xebc67083df19a6))) (q (q (w 0x118c35884c30012 0xe1c35c861d1b3e 0x14f4547849884f3 0xe1c1cd81c50b0a) (w 0x26413c83b707e2 0x130c0898d251162 0x4c2938d9f08aa 0x1ae411a861d0266)) (q (w 0x4cc00988b110ae 0x9e60e48826846b 0x8d41c3839b101e 0x4c09987171856) (w 0xc0e11a880e85c3 0x215c49b830f19d9 0x149c04c871705c2 0xc9a170c1330026)))) (q (q (q (w 0x7ac31a431d86ee 0xcc40f88917064e 0x4c181883d063a 0x7ae1708133046a) (w 0x3c187824d1abd 0x203c7338857104e 0x354083811b0232 0x8d4009809903d6)) (q (w 0x8d6126829e83d7 0x149c76f860b04cd 0x4cc04c84910e2e 0x78c6a942678026) (w 0x14ec69283af001e 0x203c261811311de 0xa7e0f580130266 0x197a170c1511361))) (q (q (w 0x37bc3bd87e705c6 0xacc11b87730ef2 0x235c2a58041060e 0x23647cf8341067a) (w 0x2642e2812d070e 0x8de14f81eb04aa 0x293442b8bd91f55 0x215a171c37506de)) (q (w 0x26411b82e31e16 0x215a11bc1eb0026 0xb8e6f681231362 0xb8c4c182e11049) (w 0x8dc06a81191cce 0x7ac0098099053e 0x27b41338efa83d7 0x2e407c41eb83d6)))))) (q (q (q (q (q (w 0x3e62dc832e8173 0xecc2e042378e02 0x3c1e489ba84cf 0x118c1d98371046e) (w 0x349435686b508ca 0x165426181131b3e 0x18e434942378a4e 0xa7e38b85950c06)) (q (w 0xc9a133c21b04cd 0xa7e41e89bb053e 0xa7c711898f10e5 0x149c6cb88270392) (w 0xb8611b880f107a 0x95a14fc377053d 0x86c12f8bd90446 0x95e18781f1042e))) (q (q (w 0x3c1cf81231951 0x41c08d81c91bda 0x3304198882701aa 0x34dc43982e704ae) (w 0x215c187829f1c46 0x8dc41e880f05c2 0x149c0f580990026 0x91472d42378266)) (q (w 0x1194231800f06e2 0xfbc2ca8b9d1a4a 0x95e26181130c0e 0x95c40780a1072d) (w 0x4c30381330636 0xa7e04c81eb046e 0x209c0e48a1304dd 0x41c00782450232)))) (q (q (q (w 0x84412b880f053e 0x8dc30383ef0026 0x4e04c81eb0266 0x409c426409990ea) (w 0x262099c86f107a 0x1c4c71241eb9596 0x7ac30c8617046f 0x48c66586cc83d7)) (q (w 0x17cc0fc839102ce 0x209c29a8ad503aa 0x1f400742578e4e 0xa64055814b02a2) (w 0xbc41c881dd0126 0x394413853515aa 0x1d0c16d8bb28533 0x17475f82991096))) (q (q (w 0x7e4248825700aa 0x21c436880f03aa 0x95e436880f03aa 0x36407486250821) (w 0x24746c5839f13d2 0x215c12b80fa8533 0x21bc41e88710266 0x4ce43681eb101e)) (q (w 0x1c4c43982e70531 0x203c0fc81d50266 0x21c4436886f107a 0x21340f5801310ea) (w 0x26ac48a86168267 0x21c4437883d0be6 0x2134099801310ea 0x278424089368267))))) (q (q (q (q (w 0x72c0b341eb9702 0x3c8c6ce8c5c84af 0x95c02f8c130ad6 0x215c36081eb0246) (w 0x20f43368545013e 0x203c61588270396 0x21b400988751c4a 0x17c30b86be80bf)) (q (w 0x21c400988750266 0x3e6c1ae885680bf 0x151456582e7101e 0x17c389861710e6) (w 0x21b4437883d0be6 0x17e009887510e2 0x17e02f90b70131 0x4ce04c87131aca))) (q (q (w 0x7ae0e781d70fe1 0x15a12bce0f104d 0xa6602f80991c4a 0xb9c4078f9b10ad) (w 0x389441e829f90e6 0x14c4240873e85c3 0x42f2171cbe91d9e 0x1b0417182e1061e)) (q (w 0x264099829900be 0x36e4614429990da 0xcc419586b516d2 0x38b2170c113098a) (w 0x240424786b51aa2 0x44c17083750dee 0x260c4de42e1898a 0xc3c5cd83490492)))) (q (q (q (w 0xe1c41d42e380ae 0x17c1bf82e3053e 0x20f44c68872853f 0x15c6cb829f188a) (w 0xb84565405f80be 0x1b60368efc853f 0xe8c13e87d510dd 0x13140868535091e)) (q (w 0x213443982e704ae 0x21b402f829f107a 0x42dc04c81330532 0x80418f405f8132) (w 0x302c19e81311e66 0xd3a099c30113ae 0x17e42e942579c4e 0x3e941bf90a28533))) (q (q (w 0x11a4696429f869e 0xb8e3308ba285c3 0x11fa178c9a108e9 0x8947f843038e26) (w 0xc7630f86e0844b 0xc9e2a885190b09 0x16121c9c55714b9 0x307a1cbc5571b4e)) (q (w 0x1a8c24c43c985ce 0xf321f7cd030816 0xd3433084a7165a 0xcfa201c5e50bce) (w 0x364074822517da 0x14412744118602 0x3c92127c5e50bc6 0xf6c1ee84530d12))))))))) (q (q (q (q (q (q (q (q (w 0x21d4369851b0df6 0x146c2c381e50b06 0x124e009886888ff 0x386c435449580f6) (w 0x161c23f84950356 0x258c43541ab8a36 0x6ae23f84950356 0x1c3223fc05106a1)) (q (w 0x109c34b4495a03a 0x165440585ea892f 0x13ce20e83de89d7 0x12620d5c54f0355) (w 0x31d228acb3f1a92 0x34340b18169006e 0x162638f87028a37 0x5dc6a9806d0ff1))) (q (q (w 0x1ad46dc406d82fa 0x86c5b68a6e8b3b 0x16d627883d68b5b 0x11d401b801717b5) (w 0x16e60b1816908f2 0x59c01c803b0bad 0x46420d45cf991a 0x176629e88bc8837)) (q (w 0x177e42d807b10b1 0x186620c87dd0c6d 0x22e230ec43717e9 0x934476462b8282) (w 0xc3c0a0834d13c2 0x18de30285be8c6b 0x9243c882cb1e75 0x1c64360465f84fe)))) (q (q (q (w 0x19c60e88adc8ccb 0x170a33ac027136d 0xc840f886a1063a 0x4c43d431d864a) (w 0x1e84532468780f6 0x18e46b446898782 0x1a4e2258df48d1b 0x153234cc3ed1eb5)) (q (w 0xe1c46b44a98952 0x1b3632285c08d8f 0xc0407080f52045 0x1bb6207874e8da7) (w 0x6f237dc45b08e9 0x1c0e2588d1d0852 0xf3a383c18d0379 0x33ec2e94723883a))) (q (q (w 0x14a424747258baa 0xfce1f985868e4f 0x1cae31085ef1711 0x4742c681991219) (w 0x16362938a410f12 0x153c39fc5190b0d 0x142c5388b128e93 0xba40e883a08e9b)) (q (w 0x106e294841a8eb3 0x1b241c38a171bdd 0x11742a489da8eef 0x39406c850f0e5e) (w 0x1de63dc80e901da 0x16323c4c03902c9 0x5545ba458d896a 0x12f40a1895c8f23))))) (q (q (q (q (w 0x36c075872e8f3b 0x178c16386688f63 0x12dc24542c78bce 0x1ed60f8831e8f67) (w 0xae2393c4c30e4d 0x370a15cc55703c6 0x13a41ef47c58a9e 0x1f3e2ca83c50d6e)) (q (w 0xcc42df86031bf1 0x16541d9821b04ce 0x1cd423283668fab 0x40dc32b8b3e8fe3) (w 0x202e089832a8fe7 0x208e2c882b719e9 0x20b66dc8ed90915 0x2aec5e3483b8662))) (q (q (w 0x211e0eb8adc9087 0x212e26089191481 0x2c22171c3c505c5 0x108c05548518066) (w 0x18ec2dd40ab816a 0x945c688508847 0x18846c548558222 0x22c67a98d74915f)) (q (w 0x1184019802f0f65 0x233e2ad83de8f67 0x234e2f1842b0955 0x2366213842b0961) (w 0x214246ecdd119c1 0x149481a48e59a1e 0x23ce14583a091df 0x1b12164c1db0591)))) (q (q (q (w 0x2422480c7190c1e 0x153c70d490988c2 0x110c38c8582921b 0x18de2ca86369223) (w 0x122213bc02704ed 0x43439349158a42 0x246626281768e4f 0x246e23281070911)) (q (w 0x404a48ec5551eb9 0x122e6c6848b0afe 0x5f424480271411 0x7a429487271aa6) (w 0x32c4168e2c9243 0x15fc0bb8d53001e 0x15fc24740cb8912 0x2a247168d531aa2))) (q (q (w 0x32c35a8465001e 0x2154743848a8197 0x32e42b640cb8196 0x4f4257448b89fa) (w 0x21561d68dc08aff 0x2c42495c3cd19c1 0x1e843c68c7b0d9e 0x113467549318f3e)) (q (w 0x24de25f8dfc9267 0x129c32f8b2f1e75 0x25760aa8e2a92a3 0x4724b1cc5319cd) (w 0x41446d411d8012 0x3e8c484884b0b1a 0x161a2c6c4bb0e2a 0xa246c549098aaa)))))) (q (q (q (q (q (w 0x19d2312c6252166 0x84c2de85bf07f6 0x25ce1e58d868ceb 0x1b62498c9310e49) (w 0xd9e1b386b709d2 0xdc44bbc63b04c1 0x26860aa84b29313 0x26c625f81431c35)) (q (w 0x26ce35a83450965 0x1c3a171c60305c5 0x19c05649b7937e 0x2b60ee879080cf) (w 0xd323c8c3cb095d 0x2e924dec317029e 0x4344ad49bf8222 0x238608b88e092b7))) (q (q (w 0x268e6e489a31b65 0xf7a18cc3ad0631 0x3408e45258a4a 0x276e1c38a02823b) (w 0x2c2290c5211519 0xecc64740b1811e 0x36344d1897a93bb 0x37724f2c461096e)) (q (w 0xe1c81449e782a6 0x27ee329849493d3 0x79c0464a0d870e 0x19a2509c0af0166) (w 0xff41da4a158596 0x42c407402d805a 0xfba1fec84d104e 0xa4c15e43ef8812)))) (q (q (q (w 0xf4c28842bd86b6 0x11ac36b43d38a2e 0x11ae16583508813 0xcaa288c2491666) (w 0x22e21adc30f06b6 0x326064835b019a 0xd9478580c51171 0x165406486b706be)) (q (w 0x41c52c40c9861e 0x85c2de82a1065e 0xc3c2ca8249050a 0xc3c39b40cd8192) (w 0xa8419740cd819a 0x1442150c2170b7a 0x33415082850296 0x32618785950192))) (q (q (w 0x33610d8a5916f5 0x165410b8a590541 0x2cb42f3435b861e 0x3c1878595049a) (w 0xc3c2ca80cd0192 0xdc421183de819b 0xd441b286b708c6 0xc3c2f083cd009e)) (q (w 0x16546628d63050a 0x3a211c661019a 0x86c007451794de 0x93428bc5170bc3) (w 0x32421185e70daf 0x1792211c0cd0b2a 0x33406485950dae 0x13c2888b2e8daf))))) (q (q (q (q (w 0x165428b824d0bce 0x1b5c06680c9061e 0x145a066c6d70846 0x1e6a211c5950192) (w 0x198432745118796 0xcbc2de83df06de 0x3c0188ab50762 0x17842df45178b2a)) (q (w 0xd6c1428a330a2e 0xc3c2f385e30492 0x33428884230192 0x1bc432745178b2a) (w 0xa1435b824912d6 0xcbc1ef8a3308ce 0x16fc2de8a590762 0xc3c1ad800f0436))) (q (q (w 0x165428884230192 0x3260668517078a 0xf6c1b286450db1 0x3243018872819b) (w 0xd9623389f686b7 0x86c1ef83b10d99 0x145e4de800e8847 0xc3c2ca83650846)) (q (w 0xf141e580c90bba 0x1b365ec8cae8bc3 0x1b5e06485dd1f55 0x192636b864917b1) (w 0x145c10d83b10b81 0x3242ee85950c92 0x37e42e046498796 0x86c5bd8bd50062)))) (q (q (q (w 0xc3c2ca89bd1f86 0x192406485dd0c06 0x40e47e145e18bc2 0x21aa324c30f1eda) (w 0x18142f68875000e 0x178643485e10192 0x1bc6064860510e9 0x6260c485511e2d)) (q (w 0x2f641a8804f1389 0x1cde187821b042e 0x3242ee830f0b51 0x20246f388208f37) (w 0x1b5c1bf839905ce 0x1924303879b14da 0x1b5e1ad80c90bba 0xd6c06486071415))) (q (q (w 0x15f404682be8f37 0x133c48b848d0a52 0x7c42db8217150e 0x1074197882d0faa) (w 0xf344c1845507b2 0xc3c091804f093a 0x20f400983bb0c0a 0x178436b86490bda)) (q (w 0x32430386030bba 0x23460f8350811b 0x1e6c06485dd061e 0x21ac064860510ea) (w 0x13841ff83de811b 0x170215fc9dd04ce 0x1f3c1d680cd0e6e 0x3c0a7873506a2))))))) (q (q (q (q (q (q (w 0x11844c186b7057e 0x178404683cb078a 0x32418785950bba 0x123429886d8811b) (w 0x233c2748461075a 0x1cd43f884b309d2 0x118435b808d029e 0x37e2066c595061e)) (q (w 0x99c19786ef07fe 0x285215fc9dd0436 0x12cc2f583510856 0xafa1ffc157049a) (w 0x41c06642bf8236 0x1adc1ff82bf001e 0x180c187859508c2 0xcba066c08d0192))) (q (q (w 0x11aa15fc21706ea 0xc3c14284eb0492 0x1fc454483ff811a 0x11562ca8107061e) (w 0x11ae1428b7f09d5 0x19a222ac14b08a9 0x11aa267c6d907ba 0x39c2235c08d061e)) (q (w 0x19a42f544e1842e 0x2340648603049a 0x1384235828307b2 0x3a274c595075a) (w 0x115418784e916f6 0x13ae141866889d3 0x17ac275815107fd 0x13a408d800f049a)))) (q (q (q (w 0x115404680c90c06 0x16541d684e107b2 0x13ae5d5887689d3 0x13ac2dbc01310d5) (w 0x17ac328837f0de2 0x3340468595049a 0x2dca066c30f046a 0xdbc2354145828a)) (q (w 0x99c3ea832f0c8e 0x334007811b0436 0x1154187859509d2 0x3db40a2800e819b) (w 0x28541a84267861e 0x88c02984558bd6 0x99412f800f00aa 0xc3c2ca81f10436))) (q (q (w 0x23406486030bda 0xdb41b983fe80a7 0x5541878053065e 0x99c4078afd104e) (w 0x17b4003886b05ce 0x53c4f040538192 0x1c1ad886b00a6 0x181c41e80c90bda)) (q (w 0x14e06688690192 0xd44328837f1755 0x454007824d0bd6 0x203c57e88270206) (w 0xdce173830f10ee 0x20f2133c0ff04cd 0xd6c046859506e6 0x14c13380c90c0e))))) (q (q (q (q (w 0xd6e0aa886a80a7 0x17b40298869000e 0x2f72029c0cd0192 0x27821b9c30f03e2) (w 0x99e7b6897904ce 0x324302805310e9 0xd6e3fa835a80a7 0x21a4235c07b10d5)) (q (w 0x20fc03d884089d3 0x14c066835a89d7 0xdd41fc84e086b7 0x15cc2a983ff07be) (w 0x1adc25984d10daa 0x13a41b28469163e 0x234066835b04ce 0xc3c02980c90c0a))) (q (q (w 0x93422a43ff8b2a 0x13a41b28423001e 0x180c04680cd06b6 0x165418780530192) (w 0x15ec380445587fe 0x191c5ec44e18dfa 0x199c1a889bb09c2 0x12cc356830f0bb6)) (q (w 0x13a422a85530962 0x234066805306b6 0x2e2c131457b8192 0x111405745c19d7e) (w 0x170441e45db812a 0xbf401480230bb6 0x138410d8647065e 0x92412689bb001e)))) (q (q (q (w 0x1ab42bd85eb0446 0x13a42a984b30962 0x234066835b04ce 0x3242f686030c0e) (w 0xffc2ca830f00a6 0x278c197402988aa 0x356400785390436 0x17ac124824d1376)) (q (w 0x1c7c2688bf711b2 0xd9422a83d90052 0x3341ad826709d2 0x3243018605011a) (w 0xffc2ca830f00a6 0x14e69b88748053 0x236441807b111d 0x167424385330239))) (q (q (w 0x134c4d440c98d6a 0x1c34156866f082a 0x1b841f683990e1e 0x2512066c9910d92) (w 0xaac65e4267862a 0x31441d0839b0dce 0x3b4434641b5836a 0x269a17ec63904c2)) (q (w 0x2644370859f07da 0x1b2437184d30d92 0xd6e5d588bd082a 0xea2036c8fb00d9) (w 0x172c1a043a9827e 0xe6a1ffc12d1f3e 0x243478f445582b6 0x3da461e8a3689c3)))))) (q (q (q (q (q (w 0xe6414586e08a73 0x78c26390988af7 0x762e2801c8b3f 0x26c22e0c55516b9) (w 0x79412e45e18ab2 0x16ce38a85b284bb 0x1f122d6c11b0b59 0x1c5442545eb88ce)) (q (w 0x15fe234857e8c93 0x1332337c4c312b5 0xf1446944cd8a3e 0x1bbe06c87428daf) (w 0x34aa036c15900d9 0xc42ba46f19b62 0x173e2f885ce8aeb 0xfa40b28da91c95))) (q (q (w 0x1cd64ac845708ea 0x3b418ecfff0639 0xc7239bc0070bda 0x382a18ec0070bda) (w 0x11c437387410c3e 0xaec12744718746 0x1d7234ac6950bca 0x28d228ec51d0aa2)) (q (w 0xffe003838707fe 0x2cc2373c6a11de5 0x1e9c27b878b20da 0x38ec49e85c289ef) (w 0x187c7e247418422 0x2cfa3a0c7410e87 0x1b9c64345c78b8e 0x172c07580db067e)))) (q (q (q (w 0x1c8278e4b0186 0x4032061c12d08ae 0x1b2406686e10c5e 0x8bc2d189f281b7) (w 0x406c1d38958867f 0x1f922d1c12b1fee 0x14c7b5884d153e 0x142c4298efb0d72)) (q (w 0x1d760048e728dcf 0x213410889e305bd 0x1ae402982ff0602 0x5fc06342df9df6) (w 0x1ea43ab87a72106 0xcec354838b0b26 0x88c11f8ef105be 0x1b242e2859908ae))) (q (q (w 0x12446408857104e 0x16542f686b900a6 0x1ec43b88531df6 0x41cc35440c7800e) (w 0x1f94108899c82ff 0xc0416f884d04fe 0x31c28a854902fe 0x17b42488c8110ae)) (q (w 0x3bec2ca859900a6 0x1b9c41388530b8a 0x415c36490110d72 0x115c003807b10ee) (w 0x1f941088d56818f 0x54481642df8b2a 0x5fc17f830110ae 0x14542a482df109a))))) (q (q (q (q (w 0x415c0638009048a 0x16642e286c92022 0x14c77d885310ee 0x115c35c807b08de) (w 0x21da029c0070bda 0x7147cc40c780f6 0x14e42f482a7073e 0x36f42bd865115ae)) (q (w 0x1b2419985c5070e 0x14f42a4817f060e 0x1b2428a90572022 0x171400385ed08ae) (w 0x1ec43b80530cda 0x3e5c1cf42a78b32 0x265429e83070a72 0xe1c5748dbd0af6))) (q (q (w 0x88c02680490496 0x1714029866d054e 0xccc22b90570d92 0x2132153c07b10ee) (w 0x164e42b85398052 0x164c03d831d10ed 0x1f9c63b89b68dcf 0x164c3738e5d0eaf)) (q (w 0x1b248089057054e 0x1714029866d08ae 0xa9e03d8877006a 0x1b9e4f680d52009) (w 0x29542cd88051441 0x203c0ef86e712b2 0x392c28585a3104e 0x3dd419f87ab07ae)))) (q (q (q (w 0x145482b854910de 0x21dc12286c92022 0x1ec01a82a713da 0x171400385ed08ae) (w 0x288405f8e4a806b 0x21ba153c7ab1eea 0x40442e287a701b6 0x21dc82b904f0d92)) (q (w 0x1f0a06dc45700f6 0xa1c3b545158592 0x18cc0a08cc50b37 0x1eb46f28fc510ae) (w 0x1a943eb882701ee 0x1d1c285853d12b2 0x1f044e4817f0f16 0x415c8088757045e))) (q (q (w 0x157c827880f0d92 0x19b400385ed08ae 0x16542cc85c500a6 0x3de000800501b6) (w 0x1cd407683ff0b25 0x166400280f70256 0xc742c9400581b6 0x3dd41eb8a932036)) (q (w 0x413c36490572022 0x1406d85c508ae 0xa9c28a882681ef 0x5fc276850b0a7a) (w 0x415c808833f0f82 0x3dc827880f0d92 0x171422b8007000a 0x21dc06d8599006a)))))))) (q (q (q (q (q (q (w 0x1cdc426400580f6 0x17b406188570e82 0x21c40c38b631c0e 0x1403d887708ae) (w 0x166c27b4035800e 0x14f470381411cfe 0x209c43885c703be 0x1b24808833f0a16)) (q (w 0x19b4523904f20ae 0x1ec43b845700a6 0xd44078007000a 0xc0411383208187) (w 0x401413b800e81b7 0x21341fe82110456 0xb24061885701b6 0x209c0ef8035101e))) (q (q (w 0xf5c276850b0a7a 0x21c4827833f0b8e 0x21dc364901120ae 0x14c0028e07030e) (w 0x1c03d84570bda 0xd613f8b76800b 0x14e36584d30dc5 0x30e444807b10f9)) (q (w 0x6a206dc2890b55 0x3a07bc52f06ee 0xeec3ce417f828e 0x261c309886f1872) (w 0x37f443880df10d6 0x89e38c8873098e 0x89c115c5ed0d85 0x21ba113c4c710d2)))) (q (q (q (w 0x89c0898a5b1892 0x1c5443b871910e6 0x940074227909a 0x1b82117cd5302fa) (w 0x9de3648b4f145a 0x21bc45c8f6d11e1 0x3f24395837f10ae 0xb9c13b88711efa)) (q (w 0x21dc4398227107a 0x213426387150e32 0x360a113c4c70d82 0x4146f442778e2e) (w 0x8445188694820b 0x9846b485950436 0x183c6e642a78c06 0x7360e68dba863b))) (q (q (w 0x4b454987610935 0x374a19fc50709ea 0x172c54943ff825a 0x189c2838a6889a7) (w 0x21cc54980411eea 0x15242698871162e 0xe1c57483410a96 0x1ec43b845701be)) (q (w 0xc040028875025a 0x1ec47a640df87fe 0x5921ffc08711a2 0xd02075c05d01d6) (w 0xfcc5a144f7845a 0x11c48e43f38aaa 0x12f40f18b4d02f6 0x336228ac1430f3a))))) (q (q (q (q (w 0x4c43f459b889e 0x186433945a380f6 0x171e26c84a88b57 0x172e29781df1211) (w 0x414a34ac4bb0e2a 0x102c59f46cb881e 0xabc142440d881a 0x36aa157c6b3062a)) (q (w 0x8ec53646e393b2 0x1b9e1878bd70692 0x76414801d106d 0x219a39ac5510e7d) (w 0x50c0bd47378b82 0x74417489928e7f 0xfcc2798b428e83 0x13ce1168a0c87e7))) (q (q (w 0x2fea3a3cb35001d 0xf3416347578ca6 0x1dae2fb8b888ec3 0x100a3c5c31715c9) (w 0x13c4cf44038486 0x109c04b82cb079a 0xf643ae4097965e 0x1d762ca82c719c2)) (q (w 0x1e6e0bb8d3d11e1 0x2ce23d4c10b00c9 0x367a3d5c9bf0d6a 0x3f0a28cc4630a32) (w 0x1f0e187810f01fe 0x32aa1d4c1e10751 0x18bc7e247c58a6a 0x1f3e2a28c628c5f)))) (q (q (q (w 0xd023eacaaf0679 0xe1c096845709a6 0x4be17b812e89a7 0x160a17bc1df168d) (w 0x76c0be47d78aaa 0x3dc45b38ce08fcf 0x201674c8f0e8fe3 0x3efa410c3871c21)) (q (w 0x1f763ee83d70c66 0x2b1241fc8f31f89 0x154c73748418102 0x424672484b878a) (w 0x6d60da856c919f 0x14042b383e70dbd 0x1b7e20c87dc8acf 0x17e462f8cdd0681))) (q (q (w 0x38f23eec387045a 0x3f4a469c12d1f06 0x103c2e948d98852 0xfa61f48a3a9213) (w 0xe1c1168c070e19 0x24762848c20922f 0x24f62ca86031ac5 0x25923a4c4b50e91)) (q (w 0x28240dc49598e2e 0x259681089c692b7 0x10123e0d0570f81 0x3a202c44d0c7e) (w 0x51c3c849838f22 0x5b40b587aa933b 0x5b61878e2c82d7 0x35723d5c5450f81)))))) (q (q (q (q (q (w 0xe8c0c547718ee2 0x19fe33f906a8f83 0x26b24d3cbed18f5 0x1ec44049a98a8a) (w 0xfac67e49b18026 0x26de205856c87d7 0x26824dfcd9115f5 0x29c7ab49c98ab6)) (q (w 0x1441440a7909a 0x10c1a749ed9056 0xa341924043808a 0x246c428800e851b) (w 0x13f428288289237 0x168e2d1888a8a0b 0x3f2a343c687110d 0x86c56649f78a02))) (q (q (w 0x26d432783b50b7a 0x9fc12583cd07b2 0x165412785e50bc6 0xb3402781c08437) (w 0x109c5978a151f42 0x93e30282de8497 0x181466282af0805 0x419c42642af8b2a)) (q (w 0xd2a166c1f10052 0x42ec007814b140a 0x16ec2de8033059a 0x18142ca8d670cf6) (w 0x11ec5138ace859b 0x52c1da83df0906 0x1a6c0198ab507e2 0xabc33f86610b7a)))) (q (q (q (w 0x18142ca8d670052 0xfc620483de879b 0xecc1ef8a330995 0x18ec14283f1001e) (w 0x33142af83cd0c7a 0x18142ca8d670cc2 0x13c41c43cd82b2 0x7541e6824d1af2)) (q (w 0x1d0c6b742cd859a 0x1ed42de42cd859a 0xbfc18a82850c7a 0x18142ca8cc5059a) (w 0x3cc2166c029109a 0xe8c72f43cd9d1a 0x359c6bf867b0b76 0xb341e685950c0a))) (q (q (w 0x16543028d670ca2 0x138c36c42cd90ee 0xc5c2348ca5095a 0x21ac2888b21156a) (w 0x2b3401982811d1a 0x36fc33d85bb0b7a 0xa443b82cd1e4e 0x18142ca8d670ca2)) (q (w 0x157c38e8d7e859b 0x3bac47542cd859a 0xfc62108450879b 0x3c9c72b89510799) (w 0x100e30285950486 0x425a204cd3b12a1 0x11ee3748ca50946 0x35fc55a85bd06d6))))) (q (q (q (q (w 0x157c5a784cb0a22 0x100c014909f0016 0x128e2ca8605059a 0x128c6b7864708f5) (w 0xb1c1ec842b1366 0x35fc26584090bce 0x16546b3855f169e 0x215c20182cd0c0a)) (q (w 0x19a410c893e8813 0x50484b865f06d6 0x359c01484090806 0x215c16686050b2a) (w 0x2b3c5a8800e8433 0x9fc56686e90de6 0x144423086d70cd2 0xa420184b71402))) (q (q (w 0x21aa204c5950c0a 0xa4166847b80ae 0x359c10c8acb0812 0x215c16686050b2a) (w 0x86642b82cd1af6 0x1d82157c2af1e4d 0xa7410e83d90012 0x16546b78637136a)) (q (w 0x12ec43642cd8c0a 0x1c5425d81aa8813 0x138e2048b4e8947 0x138a1d8c3b107bd) (w 0x16040e044e38432 0xd0e1a283431afe 0xa0423686d90d6e 0x10941da8af30016)))) (w 0xb341ec83dd0852 0x178c01484c11f42 0x165430285e5049a 0x68b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,123703179010133),(3,66527433515093),(9,139102516093015),(12,1013428675696337044),(14,47152682302493003382161436),(20,127008962437301),(22,14228693133),(26,138551150108828),(33,104465886683271),(41,8389386331),(43,1139537711398584407),(47,1139536064345866327),(50,100617461899412),(51,7674566194725924208775),(54,5903647235701958410256),(60,9445746397716005126289),(61,16979255381),(63,8412530502476195242009),(66,1121523314164293729),(67,391835709717291015),(69,125355600289812),(70,1139547059529613432),(72,981896878684758151),(75,594283460698118204774032138400),(76,139104865656919),(77,4169369527510876217376),(78,549707644132965457773498335366),(79,53332152868889),(80,1044962112981884953),(81,27112316960),(82,71333560125763489279221905),(83,954862087518232597),(84,1475820599486753849348),(85,7637744768020833730696),(86,8191322743263783526545),(88,7674638256168252833927),(92,25388475337674377253666820),(93,1031441426817859781),(97,1139536064413335652),(99,8322211925),(100,534854479835226632475915780231),(101,5213156216206833592291517883687060),(102,8389443646),(103,79172421296209),(104,116010960257179),(107,62125158670361),(109,3984965149814423953453),(111,8301795989340784353305),(113,1823973793681547270),(117,382828509992763397),(120,1139537711398125655),(123,76472859940697968619978892),(124,71637304308265030409142420),(125,131947905228825),(130,990910679572783251),(142,810733705035423879),(151,132503634845841),(153,252570296601175567708568535080),(162,1040432131183157383),(181,7859128211055597133957),(182,959367338091905177),(184,463922444504342535),(191,968358042658816132),(193,6752183933051188600926),(195,126459139006569),(196,8302021207809422663822),(197,463926291520200745),(206,66800826099900788803485832),(209,393263),(213,9445872500154771898583),(215,6107619350),(217,68007870329103000978653317),(218,4612122918174818156576),(219,136903762026592),(220,8412688192243149996164),(227,9445746396616224137249),(230,34087612162065),(233,436871705521192977),(236,92915712581717),(245,85771571437601),(250,10133889077),(257,999471),(258,30225285519868054475153412),(268,1121523316176986166),(269,41875550234859311318177533113709019304),(272,1157518019946799189),(274,17531453724441157293981700),(275,136904298405940),(277,16711876713),(279,7969736621752241520786),(281,2089231806845254059076751080964100),(282,1040435979809603719),(283,1139547611097374873),(284,124807321936022),(293,616566683931853353859925205152),(295,75264155698213594986782852),(297,1035927981732978822),(299,8486430124843791212694),(300,76473819383094722090934476),(302,1013423728363749521),(304,1085497268072390852),(307,860288146155643045),(315,9335137998564702724284),(316,10469253145),(318,131956697014313),(326,59926940852244),(327,508960089374457885),(330,72544109497576526230200526),(332,4464607518428148318249),(335,7969961814378866196590),(336,70126147164347284642439316),(337,3689740657049234284569),(339,596759038729724023150413791413),(343,9187564043226515431593),(344,8855482117502895767718),(346,8191174121176740053134),(347,468430992672546863),(348,1013423726082072711),(350,12819341489),(351,9335083925129450070164),(355,8855482117502896029894),(356,999920074092650643),(358,5111783786803857670293386949984424),(359,8781474434586324025489),(362,6715299436706505596949),(363,238708374114566149),(366,139103052759068),(367,70126220964851420994281604),(368,69521536635570073923379337),(369,1085494519158989007),(376,50583239565332),(379,9445746394416664912029),(382,9335137995816192155860),(385,76473745654668521815842913),(389,9335043388883103547537),(390,1035913683047792665),(396,1031446924644491461),(398,1121528813736173783),(403,8302021240249244057760),(410,104465886920839),(411,51682885181459),(412,8254824484),(415,2535553768335208442929491600416774),(417,41376907172468498341388165824657023118),(418,343046002946042410836642183003987221340328),(419,1130507972356915350),(425,3209918132354780545028),(426,30829748429675369062522886),(427,824242854582960260),(429,68726993764414),(430,6752017294917106384983),(432,76473782494107423305220253),(433,981889732597473426),(434,1139534965237276850),(435,1135031365005623451),(436,62128916865053),(437,9335097462319832473764),(440,1031444175731146949),(441,55315034711900376468365320),(445,77380587498748243787415740),(454,1139532216391024797),(457,8302025743848468381841),(459,68010194893606654997430422),(462,62126567981073),(468,84122572824711),(472,1031444175261311109),(484,12818718761),(486,9187519004480456024233),(489,12839492374438441811996),(491,224306412503116),(498,6493961058811382956168),(500,68727664648261),(501,4132561619850535206916),(503,468430991934496847),(504,1080995317242536140),(505,77379554472072916932026528),(507,8892371075658582597719),(508,1153060606586691772),(510,81917106159640),(511,3210116305033109962777),(512,9335178524913900683425),(513,9187559539626888061097),(514,76473450412173454421926028),(516,136903762042976),(518,8389271631),(520,982941922646356913473246666773),(521,4058707082415199346758),(523,27113005169),(524,224854020571180),(525,1013428127954018461),(527,9664077865),(529,76473007717344430653874309),(535,1085494518219399313),(544,101553901355202208690978892),(554,34086538371093),(565,16980295765),(568,70126146709430938404036629),(569,184665178854596613),(573,1139537713680515224),(575,7342659925882862485639),(578,418865005472260125),(581,563003285440143392),(585,139096341798996),(586,495453140528119846),(587,77380144848943670346965168),(592,62128916865049),(593,1139547610023682263),(594,454910295165706265),(596,3542202753600629358668),(612,62129655578671),(614,77380587557302186171629781),(615,9298289548613519884462),(617,3874280174075085512729),(618,8523413666835372630078),(619,3800421126440300519446),(620,52232909922324),(621,27203708975707366946603028),(624,8302007728900337221777),(625,1121523316177952822),(626,77380587593335930254500013),(627,67103352950413652806238343),(628,16980295892),(629,1139528367697362984),(633,508963939410173993),(635,463904850170945558),(641,238713322386694149),(642,954848891298914397),(644,468396903785209861),(648,8560329705974398378119),(650,123709488218265),(651,968374536339767428),(652,1013430326977274009),(653,30528771529027800646492180),(654,1153045214363517085),(656,8080633258976881049740),(657,436878302859436054),(658,1013431426824708302),(668,127008962437172),(669,1026939476591943827),(671,436899197472735261),(690,2751701009),(691,563017030140936269),(695,4169464099250867585028),(696,9335178533710866424028),(698,7969880749585170899077),(701,68727664525357),(703,972895730300821651),(708,76473708756679523212951740),(709,9445746397715736690841),(710,5132066196407398642239044331143320),(713,127008961380404),(715,77380587534781986460991645),(717,72846082454832482526281868),(718,972894631259168916),(719,1121520014555553928),(720,3726688205987186515988),(721,1139537163924217958),(722,9445872508951536099516),(724,100617260753062),(725,20605326119329653072569700807524859948),(726,1044961021927006341),(728,4612194982366663966756),(729,9335174023513430991036),(730,15053106167432971141196),(731,139102583955577),(732,27808430148951556166459412),(736,123709488275639),(739,29017724939481407440912404),(741,9445872500154570563741),(743,36573806527539157284364295),(748,14966300734),(749,8301967175058919096456),(751,1139528367697477686),(752,136903896260761),(757,1013430327178879111),(780,37480722248663321169739820),(782,4169459613798752854093),(786,544997684231839789),(788,37783101318059662709833774),(789,104465887043737),(791,8389435437),(792,76473450434700800018735264),(794,127005875413145),(804,9335174029560744943764),(810,1085487370991141009),(815,1044962119425319062),(818,136905372737752),(823,8301994186211859808392),(824,2751668241),(826,76171182117838041390588037),(830,92368641335345),(834,11275214910),(835,1139533865389334624),(836,25994783133577488414113798),(837,563003284902903825),(838,1139543212379906212),(839,12215033909),(841,8302034751047588880529),(842,1139547610023649437),(844,32946770778245046251143196),(847,53332153065504),(867,7382425622),(869,8389255239),(870,968374537145385126),(873,212951378718396210410770571270),(878,30225433125349140077887494),(879,2535578529251540516355800075452460),(881,9335178530960543432861),(882,7583752233),(883,8449464570305637064861),(886,28715308972093318854197292),(887,29139474259987),(888,569517707998579912017085382804),(893,50583239294995),(897,549710667369788644338594611334),(899,549711270762787296477539614862),(912,213856219611140),(913,126457864577158),(914,98531513050719486512644174),(915,1013427027301343385),(916,4169464113549619372064),(917,563012082741321776),(918,12483657775),(919,222652312633348),(920,3318039),(921,9445854485198653915232),(922,9445746396066469290144),(923,9298172441277567565878),(925,3318025),(926,56628540252201),(927,972895727750684808),(928,62126098161681),(930,1139541013222342862),(931,7969745628951496245380),(932,9445746396066402181280),(933,3252503),(934,68725181227028),(935,3320765255823988736044),(936,3350807),(937,9445872513899338105005),(939,508963389520142377),(940,7583506449),(941,810733705034899477),(942,5111761501465298894218081038942376),(943,436896998315204629),(945,9335083946570597949613),(947,66498890031568349148127273),(948,3252517),(949,508966138433372201),(950,85768417222709),(951,67077793103919),(952,68915450241121648733372548),(954,238716071769702406),(955,8389533751),(956,1002760449472315026431040233493),(957,216057927548972),(958,14646976032994075500562),(959,136903762026582),(960,3020234784),(961,222105241501740),(962,990910679707459732),(964,175654130839355399),(965,104465886814355),(966,216060075294796),(967,1819488887631061012),(968,8523368657784918950023),(969,60479448195092),(970,3219781),(971,3252549),(972,3318085),(973,7969808679346279448721),(974,123709488152729),(976,3252551),(977,3318087),(979,222657145061452),(980,100617461932185),(981,37782695435646846175428684),(982,88520954478620),(983,88520953921552),(984,1824004580007124998),(985,1121514519010779269),(987,3318097),(988,3318109),(990,136905372737705),(991,3318111),(992,887265758219247657),(993,896316943308628117),(994,9335020892328060952733),(996,7674552683927042113669),(998,636377351706831180215142916232),(999,68725987008559),(1001,69218973125751843936706610),(1002,391851654649405462),(1003,9445746396616225120464),(1004,125352446599209),(1006,67103352950392208973291561),(1007,77380144848951916751347888),(1008,100061396803607),(1009,1955562061586669551620),(1010,1040457421158785193),(1011,972863841443676296),(1012,1955562061588078952454),(1013,8412530547011919970441),(1014,8560329705973257527465),(1016,574474002033391397286920388745),(1017,563012082808250416),(1018,16980279383),(1026,9298280536465456406681),(1027,4888615376302194322883018631553160),(1029,959370086871089305),(1040,6510010397),(1041,468430992873742368),(1046,8597155632980245651604),(1053,70427898945374173921714324),(1055,8388976672),(1056,72845455256526777952116878),(1057,563005484932964393),(1059,6509895697),(1061,8523409190181364228249),(1063,27112906784),(1064,990910679572848773),(1065,131956831363177),(1066,8449622214436684669076),(1111,563012082741321764),(1112,8560113505701406752919),(1113,84122774151305),(1114,84122438606985),(1115,99517413433477),(1116,104465887043734),(1117,846776247090651269),(1118,8389378110),(1119,51682885672982),(1120,68726255427661),(1121,6308913214),(1122,46733204037657),(1123,46732935602201),(1124,382835107532316694),(1125,136903760986196),(1126,117661570228367),(1127,65287897924442826694860933),(1128,391843406298685460),(1129,499947391085232153),(1130,68726724927508),(1131,60477300727830),(1132,15436669071),(1133,6641530511650326749316),(1134,70126220951332925597876375),(1135,51682885394454),(1136,117108525670534),(1137,1130524467246309524),(1138,8302007727800624390277),(1139,34088551882774),(1140,8818584112558756855958),(1141,9187518997881305768086),(1142,99516071190662),(1143,77380144799408472895103136),(1144,10268893316),(1145,7315234848),(1146,1013428673683046536),(1147,495453140528439366),(1148,119307280253012),(1149,119305065365528),(1150,119307280253024),(1151,119305065463832),(1152,1121528813736173784),(1153,633901773121827541580049457358),(1154,119307280056404),(1155,119307280056406),(1156,4058752127208774164559),(1157,60479448473622),(1158,1013430327178879126),(1159,391830761445163027),(1160,75264524615086170844102863),(1161,1040449722765156487),(1162,8080646798916378140820),(1163,60480052191273),(1164,9187437903399185727636),(1165,8117540287061851152518),(1166,2109578588423922127133101053329414),(1167,131956831232041),(1168,8302007727797335957652),(1169,117108257234996),(1170,84122639433780),(1171,9445872508951536042172),(1172,17181638776),(1173,574474002033391397286920388742),(1174,103366241001619),(1175,117110606307475),(1176,2292184663457153322232155480899660),(1177,8892253977669620867212),(1178,100617260728486),(1179,1121523315238051993),(1180,1153060607526084765),(1181,9445872497403912134830),(1182,1085494519158710445),(1184,121510330744989),(1185,15089679859869974413318),(1186,105015844151461),(1187,9445872508950931939516),(1188,9445872508949925167261),(1189,136903761535062),(1190,8781695141206178586793),(1191,1139510223473713300),(1193,9297843613625530097688),(1194,7969745628951496278162),(1195,450592),(1196,76473450434700799750308045),(1197,8412688192238989131908),(1198,1040449723704950953),(1199,6510305342),(1200,116010759012502),(1201,1040453574210543748),(1202,34088551882793),(1203,139103053660317),(1204,46733808001044),(1205,8892375605650314879142),(1206,563003286043754525),(1207,534855084593347409656545460358),(1208,100617260548128),(1209,8523368657785120546951),(1210,118207768879236),(1211,1085494519158907076),(1212,100615582834820),(1213,1121517267924459668),(1214,3691421716),(1215,8389402653),(1216,55528894308372),(1217,69823436044574056038678660),(1218,117107988676660),(1219,136904768675993),(1220,72846304058987637320040653),(1221,117108257235078),(1222,62126568054816),(1223,62126098292768),(1224,1024092),(1225,3691380768),(1226,3691397158),(1227,707149264137011332),(1228,86321931657350),(1229,105011749986407),(1230,8523368657784918974599),(1231,67707742001203571661652110),(1232,999917328870719671),(1233,9187478466036428349572),(1234,1810557),(1235,29319956349332572229263364),(1236,563003285574426656),(1237,1139547610493493461),(1238,563003286044188704),(1239,33853243727977340482306080),(1240,1139542655241158743),(1243,436901396831920160),(1244,139104932995304),(1245,139100905971886),(1246,118209782268051),(1247,65289927318511757412171910),(1248,7748456756011550802067),(1249,138000991436894),(1250,100615448477828),(1251,3691421732),(1252,968389382498730167),(1253,100617461989524),(1254,53332153090118),(1255,6308741171),(1256,139102919516317),(1257,76473118420332918764642473),(1258,9335174024058354057312),(1259,34088551882790),(1260,139100905914525),(1261,6510010393),(1262,8449599695888791535749),(1263,633901773527669425848832401568),(1264,100617461874836),(1265,99516339626118),(1266,1121518367771648213),(1267,999917328870793351),(1268,53330005270545),(1269,9445872502353861918877),(1270,8301998720048258031644),(1271,1139511323186667653),(1272,53332153114694),(1273,8389492828),(1274,3691421734),(1275,37783027504065619404734508),(1276,53332018634781),(1277,508963939410231334),(1278,8855464076159572877366),(1279,8389402709),(1280,1153058409375523029),(1281,6510067737),(1283,6936791016166615302278),(1287,68727664943149),(1288,92366560829465),(1289,4219246330294658315468693994274948),(1290,131957436039359),(1292,120411020517526),(1293,508960090515308561),(1294,51681207705638),(1295,113260906021007),(1296,218254266122244),(1297,50583239548948),(1298,414377898519330841),(1302,131956697178221),(1303,103366375415941),(1305,1017933926738911410),(1308,3959857172),(1310,127005875298344),(1311,855784546192687254),(1313,127004800630824),(1314,103366375415972),(1320,382836208453320729),(1323,1031424932129906845),(1324,8560320698774942154901),(1327,436896998315204628),(1328,563000536660877337),(1329,563003285439946777),(1330,217707194990636),(1331,563009333559468052),(1333,8523220012051395698710),(1334,103915996954781),(1335,8560320698775009263749),(1337,68725651447876),(1340,436895897662758932),(1341,116561924366501),(1342,508962286787174438),(1343,1139532216391082190),(1344,100063141765152),(1345,85772108210197),(1346,382835108740366361),(1347,756695457309204614),(1348,99517749108884),(1349,468400752277233669),(1352,436900846605959197),(1355,76473450434699700372865184),(1356,122602056810528),(1357,7583637536),(1358,68725986992148),(1360,247720521641435143),(1361,113263389155483),(1362,4501510013224797978668),(1364,14362091615),(1365,139103053717710),(1366,6494042131851214160008),(1368,999917878962200726),(1369,16106463264),(1370,108312969494662),(1372,62870636653085369849487502),(1374,68725651185684),(1375,1044931881580167208),(1376,117110270566547),(1377,3154452512),(1379,8449599696438547349637),(1381,136904768659609),(1382,71335183677961894102401192),(1383,1126024165952250003),(1384,594278926303732231058777817224),(1385,1139529467276009619),(1386,9445872508950931685533),(1387,33854018585804027250196524),(1388,68725987065885),(1391,9298019300196190748820),(1392,815247201072816281),(1393,136904768168020),(1394,104465887019161),(1395,15905824860),(1396,8389378103),(1397,68725987008567),(1398,8560329635047307460663),(1399,68727664943205),(1400,67625669918740),(1401,5111761501465225093726588064071848),(1402,136904768757913),(1404,68010194893611054185111712),(1405,972895731307806868),(1406,3221463065),(1408,2109620692289712716710386317246500),(1409,136904768676053),(1413,140754200305879),(1414,1153060604975915181),(1418,140754200305877),(1419,136905372786913),(1420,1044962122512515238),(1421,1121523316177813670),(1422,1013430327178879174),(1424,118209782145156),(1425,8302003222551192674454),(1427,495453140528439334),(1428,8389304349),(1429,9445872508951535780027),(1431,131957435981998),(1432,4095641104608263618604),(1434,972869339471618183),(1435,62129320009766),(1436,7969808689242353901701),(1437,508963939410296894),(1438,1139547611097522392),(1439,8389509214),(1440,77380144799411771631329440),(1442,77380144799408473029337248),(1445,576949881743031782161245421718),(1446,972865490711134341),(1447,136904701681880),(1449,1121528813870391512),(1450,1139510222534189209),(1451,9445872501254350430382),(1452,779215654804922503),(1453,1040435979809603759),(1455,103366240837765),(1457,126451958226985),(1458,9445872513900143747260),(1459,1044962122310688903),(1460,7969952822025031950489),(1461,124807187701924),(1462,124806717800596),(1463,968391031027835033),(1468,68726725189661),(1470,9445746397715736297553),(1472,100617462079638),(1473,9335183005420965167254),(1474,4021858607171692167176),(1477,131951059410985),(1480,544992186539229222),(1481,1139540462862303355),(1482,1080961229026295973),(1483,6494006103054195196039),(1484,954848893111279751),(1485,104465887043719),(1486,9335065929974743187604),(1491,972878135564640404),(1493,8389509182),(1494,131949516365865),(1495,1130533264211607716),(1498,125355601207437),(1500,125352446664809),(1501,9298240002412830990441),(1504,77380144799411771899838671),(1505,66498890031610683836121220),(1506,29140078297108),(1507,55528894382121),(1508,9445872506201682968733),(1509,121502545199136),(1511,563012082606710825),(1512,1121514510957051925),(1513,6308716599),(1514,103366241173637),(1515,1031427681043259561),(1516,12819292332),(1519,508960089911697440),(1521,46733808017428),(1522,140754200223957),(1524,77380587534779238151790760),(1526,1787959290313760772),(1527,1837530776884428881),(1528,15053052131384536842321),(1529,9445872513899338244253),(1531,1130522268155822230),(1534,3173083187703512612868),(1535,118209647976595),(1537,10470006881),(1538,15053052124237241425952),(1540,1031429330310701213),(1541,47832917008403),(1542,34088551653395),(1543,1117018059497611305),(1544,8560329690577946525758),(1546,53332421550112),(1547,100617462005910),(1548,4501460462632102674469),(1549,1080994217999442092),(1550,45633893752854),(1551,1564720),(1553,1026918033095172228),(1554,108313439338637),(1555,770107),(1557,1153060607123431581),(1559,3837386691973973729321),(1560,8117540287063797440669),(1561,8412562074958963245224),(1562,8117540287063797440645),(1563,9335137994716411764893),(1564,62129320009798),(1565,34155991781788153232621605),(1566,3691388975),(1568,139104932864084),(1569,53199119357155448965939336),(1570,85772108308513),(1571,508966138500931664),(1572,8389533797),(1573,68727060865116),(1575,972895730905170070),(1576,8389361723),(1578,8187682863),(1581,34154478937087882186514438),(1582,4132476041012858945552),(1583,468430990793433129),(1584,66498779238544706290983045),(1586,1121528813467664553),(1587,418881500093194260),(1588,8855256894083166806069),(1590,468430992672219143),(1592,382828510462550021),(1597,217709812637772),(1598,486445941273698372),(1603,31133160660864922755940356),(1605,972865490711117956),(1606,544992186538844167),(1607,990910129817288852),(1609,67076719501344),(1610,68727664844845),(1611,483360),(1612,36875816571962240474120224),(1613,7305658333200229924999),(1614,4501496501875354517541),(1615,62128917299217),(1617,414377896640176147),(1618,1126026915805282482),(1619,3837377657284981891077),(1623,968378385771675814),(1624,972895727079120967),(1626,815247201408360596),(1627,7382483003),(1628,68725181653069),(1629,33853944789827131569438764),(1631,222105241526313),(1635,70126220933327874010955926),(1636,9297978721614351212598),(1638,3468393252709913182252),(1639,1139540462862303419),(1645,549710667369743584149977751590),(1648,70126220951332925597876358),(1649,222657614962764),(1650,65287897906426778783719557),(1651,8523395679932774531204),(1652,66498484090639526938181777),(1653,8892267488468502978700),(1654,127005875388591),(1655,959366238379032733),(1656,6493974569610130817159),(1664,77380587552798587014054061),(1666,7674638256168252850309),(1669,1080990360916385847),(1670,454914145603756037),(1672,140754200223897),(1673,33853944789819433645621292),(1675,53332622876701),(1676,100616454529047),(1677,53332488675360),(1678,67102983767830900373586054),(1679,68727060881502),(1680,139104932864216),(1681,139104932864153),(1682,9335065929974743072916),(1683,9445872513900143747292),(1684,77380144848956864553672879),(1687,123709488251033),(1688,8560320698775009042565),(1689,7969817696441138839687),(1690,8191327264458147291289),(1692,855784546259615879),(1695,689131017068421252),(1696,139104932995288),(1697,7969961814377993674887),(1698,69521204589670402033369222),(1699,1035946675980648595),(1701,118757524643975),(1702,62129319952446),(1703,7969961801733609947271),(1705,972865490711117959),(1706,972895727750684820),(1712,9335178527112722612397),(1714,140754200436967),(1715,9187550532977523703905),(1716,1085497268072390820),(1717,140754200436965),(1718,5903665252851260727429),(1719,1121526065091354820),(1720,6457112614906776092808),(1721,100615448576132),(1722,12282159236),(1723,972895731307823254),(1725,139104932995301),(1726,1121527164602982497),(1727,140754200355045),(1730,1031423832416821381),(1731,7969961830873688367239),(1732,100617260679303),(1734,990910679573217413),(1735,67077793439799),(1738,53327991848980),(1739,139102516584605),(1740,436895897662758937),(1744,6678405983748827086872),(1749,9335178530960543547549),(1750,544758906216522944908151144581),(1752,972895731106570390),(1754,77379554490089513927573649),(1756,972894631594926228),(1758,8188182583),(1761,999917878962176135),(1762,8302007728900203028615),(1763,999917878962151559),(1764,1121518367436087431),(1765,1121528813937500376),(1766,1121528813937500375),(1767,9335137996365948010660),(1769,3691397142),(1770,3691421718),(1772,1139543212782297220),(1773,9999654962),(1775,8560329677933764706449),(1776,1139528917520195737),(1777,1130525566757953671),(1779,4160987161),(1782,15944596504596),(1783,450608),(1787,47832447229977),(1789,999919528296767623),(1790,136904701575337),(1791,508967238012370985),(1792,636377653938286083874718392489),(1793,9187469458837173674137),(1794,72845344589573134576918664),(1796,9999671349),(1800,6510067741),(1802,990910129817165977),(1803,972895727280881800),(1804,824256599484973119),(1806,100616455241875),(1808,29140078370836),(1809,9335137994716412084412),(1810,140754200207513),(1811,126457663250599),(1813,1040432131183288470),(1816,972885831676248197),(1817,12012920852),(1818,139104932995303),(1820,30829748465705265861550086),(1823,707149264137109638),(1824,1121528813736091801),(1825,131957436039345),(1826,9663946777),(1831,3136266277794537988117),(1832,1153058409375604949),(1834,727940178971584252433408524294),(1836,959367338091905181),(1839,68725986992196),(1840,123709890871453),(1841,84023517582450822507331602),(1842,9445872513898734149806),(1844,549711270947254737214635131022),(1845,508966138500735024),(1847,8302034750497363517593),(1849,623994323909329235074583462020),(1850,9482765964655509372982),(1859,116010624778388),(1862,68726859505751),(1863,563003285574426644),(1864,1121528813467279513),(1868,1121528813870293145),(1873,9445746396616225054880),(1874,1013428675696336917),(1876,53332488675353),(1879,9335047913376136339613),(1880,9335137996365679403184),(1881,1139534415213011092),(1885,454893802491289620),(1886,1837521980522930254),(1887,83572547723273),(1890,454892702778163205),(1891,3837386660635610390535),(1893,139104932995241),(1894,454892702778335252),(1897,47833453633555),(1898,4169459613798484017169),(1901,391843405828882440),(1904,139103322218702),(1907,954862087519248519),(1908,1040432131183337622),(1910,4169432590551519699012),(1911,67103426665348848495566983),(1913,563017029335531597),(1914,62128917037073),(1916,7969961813278951940243),(1919,131947905556497),(1920,382835107867820037),(1921,9335178530961348853917),(1922,77380144799411770892746909),(1923,508963937866604583),(1924,1139534415213011140),(1926,3020103697),(1928,999917878961823879),(1929,999917329071923353),(1933,3505273228957730586668),(1935,123709689569425),(1937,53332622811168),(1938,1139547611097530584),(1939,136904567357609),(1940,977398225181523992),(1943,76473044561290229835415580),(1945,30829305680793252013326340),(1949,8781695141205171814550),(1952,885524789128048197636),(1954,1085498917339480236),(1955,17531416839961858464342022),(1957,139104932864215),(1959,4058752127205888016406),(1960,999917878961954963),(1961,1044931881915957381),(1962,1153060608667254963),(1965,29017651170518961356374044),(1968,103915929854108),(1969,8560329705974398263431),(1973,68725181423645),(1974,1031424932129742981),(1975,8744770122914773704864),(1976,117661570228361),(1977,1071984270166999175),(1979,972865490711109768),(1982,68727060881470),(1983,382835107062530056),(1986,7969952794534355206277),(1987,3837377660034230853640),(1993,7896134314484615553175),(1994,123709488275609),(1997,53330005327897),(1998,27112374316),(1999,391851654649405465),(2001,1139534415213011077),(2002,8191327264456335212694),(2003,1013428675696337032),(2004,104465886920857),(2006,468430991934283817),(2007,10805035056),(2009,31131795439656287464644612),(2010,1008892084880678937),(2011,3837161484502867968005),(2013,53330475089945),(2015,68726725238869),(2016,122599707697190),(2017,896316943107244164),(2018,1024108),(2019,60479649800247),(2020,68727060881463),(2024,127008694263961),(2026,569519521424225365397653946518),(2028,3959857188),(2029,67077122302031),(2030,1013428127954239645),(2031,2109625644049131898388847865774084),(2032,1139511323186667673),(2033,468429889603969032),(2034,382819713698390024),(2035,126452226727991),(2036,3837377684775725506565),(2038,46733808017433),(2039,901179),(2042,7583809577),(2043,1842020078028251140),(2044,8389492795),(2046,7583809581),(2051,508960090515693600),(2052,12214247444),(2053,4612235519711716900941),(2054,27112497196),(2055,37782363340203724858834988),(2059,8449599696438547423365),(2062,554003234286264358),(2063,508963939410493478),(2065,212944427136656475319624056836),(2068,53330475032593),(2069,824256600089084054),(2071,391835709247488007),(2073,722988418703555085364703068164),(2075,508963938873499696),(2077,62126567923729),(2085,72846340961463739788607638),(2086,127005875388551),(2087,8389353557),(2091,68725315878991),(2092,123710025187532),(2097,27112341536),(2100,62128715710511),(2103,14631403599),(2104,3556933651),(2106,684602674402205737),(2112,633893310309008307950621294620),(2113,1783494178157273166),(2115,9335174030110769184956),(2117,8191178622027588354190),(2119,139104932864024),(2121,119860458823823),(2123,127005875339414),(2124,972878135564640392),(2125,22541666254865),(2129,14966177854),(2132,4169432587251776741424),(2134,29140413947945),(2138,139100368904339),(2139,139104932864213),(2140,1040432131183100036),(2142,9335092936727086932146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695898 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd14212c71d0e65 0xd165a785990b8a 0x133c23683431949 0x2bcc73982810016) (w 0xf641ee842b085a 0x16542f382c70492 0x2e26080290c0a 0x9fc56683fb15e5)) (q (w 0x1654166800b165e 0xd1421280290c0a 0x138c5a785990b8a 0x221a005c8570432) (w 0x131c565886900f6 0x138c5a7800b08f6 0x215c10c80290c0a 0xa658b886c8017))) (q (q (w 0x100a005c2190016 0x2e42b800b055e 0x1acc3f684a70799 0x1b0c1218349069e) (w 0xb4460f82198c1a 0x38ac12188b10493 0xb2c59787ed0d66 0x271210cc60d0432)) (q (w 0x183412182491ea6 0x8644a68f3b009e 0x86642b860d0486 0x92685a8377140d) (w 0x32a157cce3109d 0x2f3c41e40cb8226 0xb2e10c883c8227 0x89c40742cd979e)))) (q (q (q (w 0x2c43782cd0687 0x5542708584859b 0x44c43743458aaa 0x278a1e6c2190016) (w 0xf245ad4403a09a 0x100c187832b14da 0xf34426830f107a 0x41321e4c21910ae)) (q (w 0x74454d43cd861e 0x239462485db1002 0x272c3f58b95176a 0x3c517811b006a) (w 0x1b6c260853b079a 0x2de44134035861e 0x2c01a8a2d10d2 0x215c1e482cd0432))) (q (q (w 0x21ba01ac219107a 0x20f442682cd979e 0xd601a82190016 0x26041e4c0ed10d1) (w 0x12ec2e543cd909a 0x1c541e6882f1112 0x203c41e8d2300ae 0x21dc69182190016)) (q (w 0x1ec4154057806a 0x3d2c2cb83cd9052 0x1c5410c800b00ae 0xdca02bc03510ee) (w 0x2a1c06280b51d7e 0x15f42bc8b99023e 0xcac6198bb50522 0x63c5228a2f17d2))))) (q (q (q (q (w 0x1afc2f686c1061e 0x348c7a584eb0e2a 0x22a062c30f217a 0x22e426818f014e) (w 0x205c434875b1301 0x21340c7808b1012 0x8640058057018a 0xd443b88571a46)) (q (w 0xd601a8877216e 0x15e3b384ed1085 0x29b4517892d2171 0x21ca045c30f19da) (w 0x43c0324035806a 0x260a032c1450ee2 0xc5c5a540a79642 0x21da062cb21014e))) (q (q (w 0x14d44bd411f859a 0x1ad404284ae8523 0x52425f8ae5069e 0x15fc04289bc859b) (w 0x3c126896086e7 0x2142584403814e 0x2160a484bf1f4a 0x2d3404281b10599)) (q (w 0x12fc0a483730806 0x11a4062408590ae 0x21440740c58806 0x36346d88a7e810b) (w 0x1b0c062886908c2 0xb3603f884c818b 0x28640628491023e 0x1fc252884c818b)))) (q (q (q (w 0x215c062886f06e7 0x2c042849110e6 0x12441b940c58596 0x21bc165800b010a) (w 0x31425b88690016 0x21a2042c85702aa 0x21ac08f807b00be 0x2c10c8873010a)) (q (w 0x3112062c219107a 0x17c4028a9b0116 0x1bdc48d408b907a 0x5b44058e25100a) (w 0x1fc4098f29028a 0x20f4045830f0d72 0x1fc31a88128117 0x1961878064823f))) (q (q (w 0x132c36087f50e39 0x20f4045811f00ca 0x2c04280c5109a 0x21cc01a88570432) (w 0x19401a886c80cb 0x21da014c029006b 0x359401a406588f6 0x3f646498ad6810b)) (q (w 0x2b0c0fc8e8d192a 0x22e42686c903aa 0x31633083c50bd1 0x47e1878ced19dd) (w 0x14443418f53001d 0xa401a86091ace 0x51642b89bd010a 0x21ac01a8609130d)))))) (q (q (q (q (q (w 0xb2e53182cc8433 0x90c4ae86b30289 0xb2c41e414590ae 0x8644358145101e) (w 0x21a20a2c0290016 0xd4304886b1606 0x1c4c43b4145828a 0x21601a80850433)) (q (w 0xfdc01a4145828a 0x90e0a288570052 0x23ac27e88431079 0x203c74c814110d2) (w 0xd40a2849110ae 0xa4042800b10de 0x90c045883c8597 0x171418d886f0596))) (q (q (w 0xd4014866d0016 0x132a005c085028a 0x1b0c014855f023e 0x1ea401a860910ae) (w 0x15142488ad9104e 0x215c04281450052 0x21da005c00b109a 0x32e43a7402994c6)) (q (w 0x1ec7478876806b 0x380401387cc810b 0x165435f82df0fca 0x233c69f408b8c0a) (w 0x12dc243411f82ea 0x6b40d3414588c2 0x22629980890352 0x18342ca8675049d)))) (q (q (q (w 0x2b4c08b800e834f 0x2b8c40741ad8522 0x23fc6fe42438c1a 0x27fc121424f8d72) (w 0xf43694291849e 0x37544fa83230597 0x37f216fc301070e 0xa4443b807b1296)) (q (w 0x132c6fe42918486 0x93c121846f0abe 0x261c40742438522 0xe1c85184aa849f) (w 0xcf4165833a8523 0x88c66342cb8602 0xdce6ea89f50246 0x90e1218937101d))) (q (q (w 0xe7a1fbc3870015 0xfdc4b244038cfa 0x2d4c42444258016 0x203c43684c7084a) (w 0x5fc67344258486 0x2ce417f833c82ff 0x48c09c813f001e 0x42c5948832827f)) (q (w 0x37ba09fc13f02ee 0x220409f81ed1716 0x1b045a980cb1092 0x2c212884d15ea) (w 0x21b46918877098e 0x1a14121880f07ee 0x2132065c24307ee 0x4f4673413f937e))))) (q (q (q (q (w 0x50c627417f82fe 0x10ae2318914884b 0x2592033c1e100cd 0x7843cd446d870e) (w 0x129627e886888f7 0x32c4358aeb0015 0x12ae38e8d10894f 0x1b6c065855f101e)) (q (w 0x182412744cf894e 0x21f2127c4a7099e 0x2224253c07b00be 0x13867d788e8899f) (w 0x21bc2ca860511ba 0xe1c121833305ce 0x100a271c4270016 0xe1c47481c503c2))) (q (q (w 0xccc2ca88dd101e 0x211430284270016 0xdaa201c4e30486 0x2e2c0578a130536) (w 0x24270829b85a2 0x2c6c46e8ce1008a 0x212444f85950c0a 0x109c21084031156)) (q (w 0x90c1998661085a 0x203c0058387049e 0x1314061436b87b2 0xf142124403897e) (w 0x100c25388890843 0x90c1b58d7d1146 0xdae40780cb049e 0x3bba201c9e90ff5)))) (q (q (q (w 0x19a450a82c70506 0x157449588771c6a 0x93c121855f0666 0x16541b5880f0016) (w 0x32c4378d7d0c0a 0x10b625f8b4e86d7 0xdae437836b101e 0x228c267880f0bc2)) (q (w 0x2d3c253c24f0486 0xe7c0e28096899f 0xb1c1f8804b0536 0x13ac1da8d6f0c72) (w 0x2426784c510ee 0x157c199892b0fe2 0x2c1c3824f0486 0xdac1ed83dd101e))) (q (q (w 0x129c6be86050b2a 0x129c407842d0196 0xa6e1278876812f 0x9435a879100e9) (w 0x5dc0bc832b03ce 0x21ca163c37716aa 0x3e1a1b5c29b167a 0xdac41e827d05ce)) (q (w 0xb1c0ba884d00aa 0x1664121814303b6 0x9f614d8b3d012e 0xdac12183691079) (w 0x9f6065827d104e 0x263c163c1cf104d 0x32e005836b0196 0x32c0858ebb1099))))))) (q (q (q (q (q (q (w 0x25c13e80d50016 0xa6a065c243107a 0x9f6065886b0fea 0x32c13e805f10d5) (w 0x25c2cc82430536 0x21dc3fa894b012f 0x25e1278097098a 0x203a065c7f510ed)) (q (w 0x264443b4097812e 0x46c4288e868487 0x2bac43b424f986a 0x1ad423e80f884fb) (w 0xa6e1e585e881f3 0x20f21b4c1c912ad 0x3fe4112407f80fe 0x3ac7f182631fca))) (q (q (w 0x1b9443940eb825a 0x8966fe883d0016 0x2a8c0d0807d08a5 0xdae36784a88343) (w 0x1b0a1edc4150951 0x132a112c2250c12 0x89404b8159162e 0x1d74125821a87e3)) (q (w 0x1c542c08573034e 0xccc26583f11afe 0x213404b81590016 0x8942048605044a) (w 0x86e1c38c1c834f 0x3c65a820f1bbd 0x92e5ff891313c6 0xffa1f8c4090449)))) (q (q (q (w 0xcfc23a43ff82be 0xb9c075805907fe 0x3ae22b86210bfa 0x89404b81590995) (w 0x37c41e433f87e2 0x2c04b887301d6 0x37e4358b170b8a 0x37c075c46b10ed)) (q (w 0xfc40d3833f10de 0x37e11281b710d2 0xa6a0d3ceff1005 0x6de306800f048a) (w 0x91413a805502d1 0x278c7b184ca8537 0x42d4007433f8232 0x9d47b8871d0796))) (q (q (w 0xb043338f530bce 0xb0619f8cb5047e 0x12dc43b8aeb10d5 0x21a406f82250016) (w 0xc0c02f433f9d96 0x21a425b886b04fa 0x21cc19f80df0016 0x1fc04b405f844a)) (q (w 0x21ca03fc0df109a 0x27fc43b427d9c6a 0x37c02f827d0607 0x25c06f8a1100bf) (w 0xcfe32b862884fb 0x9f4306871d0d7d 0x17c36d866d0abe 0x181403f43ff81be))))) (q (q (q (q (w 0x269c10d407f8c1a 0x11e423a8569074a 0x5646b382c11506 0x1afc02f866d0abe) (w 0x213400580df03aa 0x1ec03f80971a1a 0xb0611283ff10ee 0x92c10d8a8308e9)) (q (w 0x86e0ac8c7b17da 0x16bc06a81f116d9 0x163c31183a508f2 0x3544a78a828497) (w 0x92c10d8568885b 0x343477a87f90582 0x22c43781d5070e 0x213404b800b04fa))) (q (q (w 0x1ec03f805f01be 0x21ac1ff846f10ee 0x1fe1ff887700f6 0x25c03f8ea91195) (w 0x390a03fc0df044a 0x82414d864d07b2 0x1acc5b58701085a 0x22ec7b181b70d56)) (q (w 0x7541bb90b50492 0x25c0ac84cb104e 0x17c276866d0abe 0x1fc06f88cb09fe) (w 0x9f4306877f13a6 0x2c04f884d044a 0xffc43b80df012e 0x1fe638872e80bf)))) (q (q (q (w 0xfc404b83f71405 0x37dc005408b90d6 0x2e045805f012e 0x42b44be841114c9) (w 0x1ae4494405f8602 0x26440c883208117 0x222204bc30112ae 0xaa47a340df8aaa)) (q (w 0x347c43841b78082 0x21cc43b853d0016 0x42dc7a584e88437 0x86e3de821b044b) (w 0x152c7f786291f89 0x13d47be83891a3e 0x21a4124c65314c2 0x9f660486e68497))) (q (q (w 0x215c13e824b1099 0x17bc413886f09a6 0x2c43881d91652 0x21dc3de887310d2) (w 0x21ac0ecc86900f6 0x1ae425d84c111fe 0x1e84841424b8abe 0x312c68f840f0e4a)) (q (w 0x21dc61c86530bde 0x164438c871510e6 0x22c13ec00b10e2 0x22e43481d90496) (w 0x766435827d1a21 0x78c1108b7d188d 0x21dc2f78a2d03b2 0x203c748822510e6)))))) (q (q (q (q (q (w 0x21c410d85990116 0x22e434824b0016 0x22c437824b1e4d 0x3c9c577886e8117) (w 0x170442b41d98d92 0x31940ec88728437 0x22c85b88770496 0x41629481048117)) (q (w 0x536234814d0959 0x24c20ecc3bf18b5 0x16447ed8c4b0a02 0x88632986c90bde) (w 0x2132112c371090d 0x1684542424b97aa 0x9f607686a50d46 0xf7a14dc83f2019))) (q (q (w 0x1f464783af0a42 0x2132160c1dd1282 0x46442643bf8836 0xfc62a989108233) (w 0x21321fbc44912b1 0x22e4426410b8216 0x10460f08ce487ff 0x136a189c3131099)) (q (w 0xe6c1d082ab178a 0x10b627885688837 0x1e2c229c955069d 0x1a4c551446b8282) (w 0xe7a0dfc25d037e 0x3945e2425da152 0xa2419c447d8392 0xce647983a10dc2)))) (q (q (q (w 0x213210ac2151099 0xca442642098412 0xcb6196884c8653 0x2132243c8b71099) (w 0xcbc426432b8656 0xcc6198884c865f 0x48208ac1151099 0x40c42641218636)) (q (w 0x3fe07f884c8207 0x2132083c1071099 0x46c426410f821e 0x83e107884c8237) (w 0x2132187c30f1099 0xdb442643118622 0xdbe1b7884c86db 0x2132108c2111099))) (q (q (w 0xc6c10e4217842e 0xdde1bb884c843b 0x21321bac3751099 0x278442644a7948a) (w 0x12b64f7884c8953 0x2132267ca6d1099 0x2d7c42644d39396 0x13865b4884c89b7)) (q (w 0x2132271cb6f1099 0x2a2442644e9961a 0x14ce56f884c89d7 0x21322aec9bb1099) (w 0x2dac42645739702 0x15f65b6884c8af3 0x21322c0cbff1099 0x14ec42645979786))))) (q (q (q (q (w 0x1686677884c8a77 0x21322d7cb9b1099 0x361442645cb94ae 0x1786476884c8bb7) (w 0x21322f3ce151099 0x30dc42645e99cb2 0x181649c884c8bfb 0x2132304cef91099)) (q (w 0xc6c773460d9856 0x188e7b6884c8c43 0x213231ac31b1ec1 0x3f8442646379706) (w 0x193660b884c8c7b 0x2132330cda11099 0x2f5c4264669925a 0x19ee570884c8ceb))) (q (q (w 0x213233ecb551099 0x42d4426467f9b2e 0x3c618d80f08d07 0x21322d6c5ad1099) (w 0xc6c46d462b8c56 0x1a4e41d884c8d0b 0x163234dc92f1099 0xc6c064458d8636)) (q (w 0x108e211884c8193 0x2132150c2a11099 0x278c42642bf857e 0x47618d811c8d47) (w 0x213228cc5191099 0x3dc42642a7854e 0x1ade3e2884c81ef 0x2132369ce871099)))) (q (q (q (w 0x5b442646d78f86 0x5ae0b5884c82db 0x2132032c31b00c9 0x11ec426431b927a) (w 0x3e607c884c88f7 0x2132127c24f1099 0x25a476246d99862 0x1a9c54243a7874e)) (q (w 0x2c43f46e788ee 0x194c39246e99106 0xf6c45e46f38b22 0xc921edc6c90e1a) (w 0x942399c0f51e02 0x5ec1a68b3504d2 0xc441b6832e8e87 0x12d4230822486db))) (q (q (w 0x1d6e2618920844b 0x2b1a0ffc1ff115d 0x38c487475d8222 0x403453280871442) (w 0x1e0456184730706 0x33323b0c1cf1c22 0x194c36347679e46 0x1dfe0ef8f048ee3)) (q (w 0x30ba3c8c8d31e9d 0x36a19dc33b0d4a 0x376478440db8516 0x224213bc2771f46) (w 0x1cde442889b0e6e 0x3c246d8890d06e1 0x12a23cdc461096a 0x8b419d47a98292)))))))) (q (q (q (q (q (q (q (w 0x1ed64f688348677 0x5dc0bd80fd1169 0x1f0e0f98b848f7b 0x992319c3ed0c65) (w 0x13b40e347c580b2 0x2af42388e5e838f 0xc2409a447189fa 0xcec4ca8341007e)) (q (w 0x2b5c3a5822d0bf2 0x18ca19dc38714ca 0x9ec7ec8ff903f2 0x118e23183de84f7) (w 0x1e4223fc04f08fd 0x18ce09685f9045a 0x27323c8cae70b85 0x34a42ae47cd8ba2))) (q (q (w 0x194c48547e58dee 0xa6c1cd47eb8a8a 0x1fb647783de8537 0x1404278828b1931) (w 0x1b840ea82030742 0x10b2145c6c91322 0x1047a347f18a82 0xa1410b84a68feb)) (q (w 0x1e23fdc5730aba 0xe248344079889e 0x1f408a81a89003 0xa2614489c68353) (w 0x2764774871f1ea9 0x34d22c4c00b0b12 0x7c43734805897a 0x3b42dd85bd0746)))) (q (q (q (w 0xb2e07682ca8dcf 0x12ec58e85eb079d 0x3ce07982f08bd7 0x1dec34e879f0e49) (w 0x4072404ccb70e1a 0x17aa154cc550552 0x7021eec00b07ba 0xf447345eb91b2)) (q (w 0xf8c2dc403d93ae 0x2bac06343e388f2 0x3054076841a8b73 0x3d41d3441b83aa) (w 0xe9e295894681eb 0xd52295c5571b69 0xf47994355807a 0x1bfc1fc82589017))) (q (q (w 0x12a212cc52706f6 0x306c37f437b92f2 0x1cbc05143f98dfa 0x1a400746ff8a06) (w 0xb02409c83d00de 0xe2478d42c1822e 0x3df468f900b1fde 0x20e63648a0f0ca6)) (q (w 0x103432d854b0825 0x55c123902a881b 0x104e0118afa848f 0x33233ac6751079) (w 0x4a4390483b870e 0x332442c4721824a 0x2164002885a907f 0x1740b4484390ba))))) (q (q (q (q (w 0x212676386fe908b 0x10cc3d3878f073d 0x17dc27d84ef1bfe 0x3b432981d505ce) (w 0x16bc4e283fe8f1f 0x4dc0018062909b 0x21462768ca280c7 0x1a2c3f887a70535)) (q (w 0x3bcc36f429b83ae 0x846108883c8d17 0xcb236fc6b50655 0x69a44dc0ff0626) (w 0x13fc41341a7819e 0x5242b948af90d2 0x11c36f84ae9163 0x22f2257c14702f2))) (q (q (w 0x1abc19546df8a8a 0x22e6793883c916f 0x1a45dc5f9000d 0x1ac41e48cf8bea) (w 0x2c09e8d4680d7 0x22c089413d897e 0x44e086875a8117 0x1062139c2731079)) (q (w 0xe6c1d0838305b6 0x105456b475b9586 0x1a844e788d39b7a 0xdae1f3836a8d43) (w 0xe6c23e82ab0fc5 0x5a40b183a1006e 0x39c3a642ab81ca 0x2e600d80b881cf)))) (q (q (q (w 0x11f66228fb51029 0x50418780450699 0x157c00289068e9b 0x23459488ac91b7) (w 0x248c3da892511b6 0x1d340b9817b0b3e 0x5040e282b90a2a 0x157c46d88fc8a2b)) (q (w 0x178400c84c310d2 0x50425445158a2a 0x145643685150216 0x12a40e7815907f9) (w 0x67a1fec1410a2a 0x67e03e84db0366 0x6ce3f781d50ffd 0x136e0e881d71029))) (q (q (w 0x3c2538945172d 0x45408184cf0102 0xd342b98bd9071e 0x71418783ff0952) (w 0x14561fe84db0366 0x133c0128d710691 0xcac196807d17b2 0x14546ba811509d6)) (q (w 0x71418784db0366 0x39840d0451587fa 0x34142cd84450896 0x3c049811500fa) (w 0xd240a581510576 0x67a0d0c30f0722 0x6842678d75022a 0x203a08ac515038a)))))) (q (q (q (q (q (w 0x4540cfce4507fa 0x121c334800e822b 0xffc1c88bd9099e 0x2ae461183288343) (w 0x2f6426785cb16b2 0x62478f83ff0722 0x67c0d08009011e 0x7141878515022a)) (q (w 0x20d40e4881c8013 0x203c0048278822b 0x14435400987fa 0x21ca0cfc8690313) (w 0xee420241a19896 0x3c7d1886c84f3 0xe9a1dcc4611b86 0x4c2ef43a78e2e))) (q (q (w 0x2ebc38043fd90b6 0x112e1f6856c888b 0x145664987f11999 0x6ca2cdc55b1b8d) (w 0x2c6a341b389b6 0x167e00589d489b7 0x35b200ec0c70039 0x52c4e045df83ce)) (q (w 0x19a64d480c68297 0xe4a1ecc3d91311 0x794295439383ca 0x1d3659480c68a57) (w 0x31a3f8c9ad018d 0xab415447ffa09e 0xab632c833e8553 0x80a19fc1e70f79)))) (q (q (q (w 0x79c08f42038d92 0x1be637c87e4823f 0xd721dec3bd0819 0x17bc379440d8bea) (w 0x173e2c885ce8de7 0x20f230ac6151079 0xbd441e42f385e6 0x82e105883c85eb)) (q (w 0x20f2104c2091079 0x184441e46138c26 0x181e303883c8c23 0x20f2305c60b1079) (w 0xbbc41e42f985f2 0xbb6176883c85df 0x20f2039c0731079 0x1bc41e407180e2))) (q (q (w 0x1a6034883c80df 0x20f2107c20f1079 0x8ec41e426984d2 0x8f611e883c8477) (w 0x20f211fc23f1079 0x83441e4245848a 0x84e109883c841b 0x20f2135c26b1079)) (q (w 0x9bc41e42418482 0x9b6136883c84df 0x20f213ac2751079 0x954128427184e2) (w 0x87e12a821e84a3 0xbea10ec2550439 0x95430d42fb84aa 0x185e12a86168c37))))) (q (q (q (q (w 0x1da03ac25500e9 0xc1c19d407784aa 0xcee3e18fc484ab 0x8723dec2110b7d) (w 0x16fe2dd85bf053a 0x1f0e30a84c71b95 0x7443f2cf0d20c5 0x236e04386fe907b)) (q (w 0x1a8246ec7191629 0xcf41a083070566 0x102c02981b48567 0x325415940538ada) (w 0x6d636483871b7a 0x3a40b280150645 0x28f43058270802b 0x1c428b427185f2))) (q (q (w 0x323401c8f7e8567 0x39416b82aa867b 0xb5e120800e8557 0x145e11c834f159e) (w 0x1cba155c1c90555 0xa12350c7b10df6 0xc8217ac2f505de 0x3a472c3010596)) (q (w 0x1c403582691c3a 0x586636816084d3 0x11841d781170919 0x123630a8dcc875f) (w 0x21e21f8c4bb07e1 0x35d41a748e98aaa 0x13e431448eb8482 0x3ddc1ab817a89f3)))) (q (q (q (w 0xd5c021800e86af 0x207c009881091db 0xdfc35984d491e7 0x29ac091834f069a) (w 0x1ac00744d5947a 0x9040ab834e8d67 0x35dc6d882569217 0x350c4cb425788c2)) (q (w 0x2d340a4817b02ee 0xec01f8164921f 0x24462ff80568077 0x261a489cf1104a1) (w 0x52412b49158c26 0x1194699800e84af 0x83c0b6491b8d6a 0x24966a28d769243))) (q (q (w 0x181c2ca821314dd 0x24ae1d98afa9253 0xa7c29e822319b5 0x12c20c1c6530306) (w 0x32c459d429f8bd6 0xecc27145eb9a9a 0xd5e7c28356925b 0x1b1638986150d89)) (q (w 0x24be087820f0661 0x248c0b6891b1059 0x361c007482d8d86 0x1ecc269491b9f86) (w 0xeec61c47b38236 0x5540c149319aee 0x249249bc6c30bda 0xa4442e492588c2))))))) (q (q (q (q (q (q (w 0x9c209404f809e 0xace51e82b28523 0x14ec18982110659 0xd2c16182508627) (w 0x53e18b814f137a 0x20b2209c5f7203d 0x1ac4c549398c46 0x24fe0bb817b127b)) (q (w 0x26624a2c6131595 0x251e0bb817b00d6 0x94e55f825304e5 0xd3c1a6826704e9) (w 0x252e11d828484cf 0x34a4a6c21109a5 0x9d2069c46506ce 0x126a13aca3d0c16))) (q (q (w 0x3a1b3c49d081e 0x1ac038826b1136 0x11961f68d1284d7 0x126e51e86071631) (w 0x26e224ec0091535 0x1a4678494f8c2a 0x2556133827292a3 0x25661a482bd04dd)) (q (w 0x25761c4865d1755 0x3e724b0c05d1f6d 0x25843978e2105ce 0x1bb22fbc2e70bee) (w 0x1c3447b8b3f056e 0xade36485911662 0x12ca20ec41d092d 0x82455f44978fbe)))) (q (q (q (w 0x1bb611e8045050a 0x25aa20ec41d092d 0x29ea24bc60b047e 0xbd42dd8dcf1d62) (w 0x249c693835f0d56 0x2f021afc6110c72 0xbec34b47df8aa6 0x373a17dc66b09ca)) (q (w 0x184410886f90b4a 0xce019821c89cb 0x169631c8539054d 0x170a37cc0f3106d) (w 0x9ba2e1c6110422 0x190c34b46ed8dda 0x1d243f646438892 0x416234bc4b5168a))) (q (q (w 0x8342de47498e6a 0x1c4007420d8c8e 0x2afa41bc06b0fdb 0xb5a14bc297053a) (w 0x5ea105c2670416 0xc5c41b426784d2 0xa7610484a684d3 0x4ee09d80ff0951)) (q (w 0x55e12081570c99 0x216a14ec3750539 0x21a216bc859000e 0x14c2b448f7800e) (w 0x1acc0b9405389fa 0x1bb43f68abe924f 0x42c33d836d05de 0xdb6108889b0c22))))) (q (q (q (q (w 0x2c405980830121 0x2c61748ed48123 0x19ee51c8d1311a9 0x19e21d2c3a51dd9) (w 0xd67df8e6b006a 0x1e4653983a30f21 0x14fa3f6c2ef157d 0x144129453f839e)) (q (w 0x233c443496184e6 0xfd42284887912a 0x20405a80ab054a 0x5f409c88368157) (w 0xa14188832c816b 0xc6c108849714b2 0xca209cc60b0b2a 0xa962ae82850622))) (q (q (w 0x13fc68b89b70135 0x54c64d432997be 0x1a61e5824500d2 0x26c21985430ad5) (w 0x26e0e7853f051e 0x942122c0e10df5 0x79c674428f858a 0x11462bc8a5887eb)) (q (w 0x104224bc3111465 0x1d9481944118286 0x576284872102ba 0x3b6a147c049051d) (w 0xeaa02ec05d1516 0xc1423b8ecd09f6 0xc070845b048a 0xeae1d5847681c3)))) (q (q (q (w 0x17fc44a85391125 0x5241ff45098bf2 0x299c1f584788df7 0xe0402f43eb89fa) (w 0x12bc09f405f870a 0x12e42f389230dee 0xe061798c42827f 0x254212bc4b904ad)) (q (w 0xb041ef800f0106 0x27721c2c1dd0583 0x17c4b24721822e 0x1d9642387f880bf) (w 0x36e20f3c1e71c09 0x211e23084b91246 0xf665b183d90fb1 0x21ca467cbc520c5))) (q (q (w 0x274443b4965855e 0xf7c4b2856909fa 0x213a4b2c87317be 0x259420389698f4e) (w 0x259660a887317be 0x259441382af1521 0x2596434887317be 0x25ae43983e1055d)) (q (w 0x25ac2b5843312d1 0xf844348873182a 0x5240b943e192ca 0x381484980b28867) (w 0x35446740b383ba 0x215a467c1db0866 0x20dc467896592ae 0x13b427d82c919c6)))))) (q (q (q (q (q (w 0x52a164c53d0ada 0x20dc234c46901fa 0xe1c73148cf919e 0x1d2c46788570602) (w 0x203c2488c7b19c6 0x233e17c80b28e97 0x1d2c21c87f900e6 0x10c4029887713a2)) (q (w 0x203c1648561048a 0x15ac79189ae80a7 0xbe40f34245984e 0x10d41ef87f900e6) (w 0x21dc4e88245080e 0x14c2b5856909fa 0x14e60a866d101e 0x151c2b684fb0835))) (q (q (w 0x79c2b083e283cf 0x1fe20f3c0ed0a8e 0x91421a89d1119e 0x21dc2b584310cda) (w 0x5a402a81e7135a 0x21a460a805301da 0x1db4434405387c2 0x1954059405380a6)) (q (w 0x3992059c2f91c0a 0x10ca0f3c90b0722 0xb2603985df132e 0x20dc00781090865) (w 0xf86485834b062e 0x50c16489c303cd 0x215c1c388e483cf 0x1244276856303ce)))) (q (q (q (w 0x21dc4e880b30e3e 0x75c3fc807313fe 0x79e2af86b9038a 0xb245ec808f0701) (w 0xb26039814307c2 0x215c1c382cb05e1 0x75c3fc81e70592 0x14c40781c50922)) (q (w 0xb1c434805303aa 0x2fc190405380a6 0x156c05641e797fa 0x156c14a87c8858f) (w 0x27ac056821d0126 0x16f42dd8eaf1a02 0x1dac6ff861f034e 0x21cc43882e70ca6))) (q (q (w 0x14c30d880f10ae 0x69e2af86b90e3e 0x2d5c5ec81970ea5 0x23640e081bd0722) (w 0x27441ef855b1342 0x206c431814903b6 0x65e3558bf30d62 0xa642ad83bb1341)) (q (w 0x21c44e8865307be 0x163c5f9819710ae 0x14c0d386ab0d62 0x65e2af86b90e3e) (w 0x30543ad8c0510e5 0x65e029819703aa 0x191c4e882c707bd 0x65c43b41a78c8a))))) (q (q (q (q (w 0x3ecc18f419793fe 0x7e431280f5164e 0x21cc438886f0ca6 0x3ca0cbc053032e) (w 0x3ce0cb8827115e 0x65e17f8e19139d 0x87635683790df9 0x327c81487090161)) (q (w 0x2b410e84b28163 0x16244b3855b078a 0x1c7c05887f9034e 0x554439855f0d72) (w 0x3cc42b830300a6 0x1ce43ca80e081e7 0x1bfa030c0611e82 0xe403086ef03aa))) (q (q (w 0xb9c53e80b104ca 0x21cc43780f503f2 0xe63b6805301e6 0x156c0ca893307bd) (w 0xe4404980ad0376 0x7740aa89d906f2 0x156c845406193a2 0x55422380951082)) (q (w 0x1444d0409383ba 0xd3429e839104a2 0x1ab435789c30696 0x158c3ad8ebc80a3) (w 0x19c4cc40b18a8e 0xf7c041844d07ea 0x1864e8809300c2 0x75c2b584350489)))) (q (q (q (w 0x324c1d18af080cf 0x3b40ea8405048a 0x1841ef880f0106 0x274403387f90126) (w 0x13f427788770162 0xf5a033c66d09da 0x75c3ad856d0872 0x182058c5410a8e)) (q (w 0x1864e88093071a 0x1fe40eb80b10ad1 0x19c4ff887700c2 0x186029803910ae) (w 0xf7c29b80830809 0x28641f5809310ee 0x7dc3fc83a302aa 0x74c23c81f303f2))) (q (q (w 0x203c26880ed144a 0x1ae442b806700c2 0xe433680530abe 0xe6029846d0eda) (w 0x1868568bc71a25 0xd3c14383151295 0x192c83740678696 0x276414387010e9e)) (q (w 0x1abc18a823b050a 0xe0c1c4834b069e 0x20dc84c40b186fe 0x38625f813d03b6) (w 0x21c432982af0e21 0x75427d88750016 0x5544e880b081e7 0x13ec27784ed01e6))))))))) (q (q (q (q (q (q (q (q (w 0x21d4070880e8163 0x1cfa058c8730162 0x1ce0ed8073097e 0x25a4070c547200d) (w 0x3ce0ea84fb09de 0x75c40780730ff1 0x3cc43a885712ae 0x2ca039c8730162)) (q (w 0x253c43a40b183ba 0x24c1c2407380e6 0x1af2049cac105f2 0x124438986151196) (w 0x21a2059c87500e6 0x24c4437407380e6 0x2c1d6815310e2 0x184c58140f3896e))) (q (q (w 0x6b443980f3076e 0x11840a284b71b1a 0x13b443a80b300e6 0x2492059c8af00e7) (w 0x4022079c685023a 0x51c0bd81b104ae 0x3cc0808837001e 0x12dc4bd8d8d01aa)) (q (w 0x2c059846113ca 0x1ce276807310ea 0x2f92059c6070b79 0x1afa07ac55f0e3a) (w 0x3d4252411d8c26 0x1cc43b807310ea 0x65630a8b0281eb 0x19e1bf80672019)))) (q (q (q (w 0x3d443a819510d1 0x2f6451f40f589fa 0x1cc07a8876835b 0x3d62f9805680e7) (w 0x15641b8887110de 0x27940a284b70ab6 0x13f443a88690016 0x20620ddc4ed00e6)) (q (w 0x1b9a0e9c831021a 0x75e2ca86030c72 0x7ce1d485df001d 0x21c20fbc4bf121d) (w 0x91643a821d8016 0xc6400586171605 0x21a427689e5028a 0x2c30b8aca84cb))) (q (q (w 0x21d41328072852b 0xa660a481f684cb 0x203a163c85703b6 0x21cc39e82c70f1e) (w 0x1cc13284ff104e 0x16ea132c24510ea 0x349c3558dcf0066 0xb1e3e081448067)) (q (w 0x1cc43a8bd11301 0x279418c81448593 0xc5627688851146 0x350425b8d7b10f9) (w 0x6ec43a8265062a 0x183c79242c98592 0x25ec6c680f2862b 0x3ce0058461096e))))) (q (q (q (q (w 0xca1c0c4bf1a81 0xce389860f0c72 0x1c4c56a827f10de 0xe0483a887709da) (w 0xb2423788af10ee 0x1cc0dd887504ca 0x1a5c0cc827680e7 0x6ee449887d1d66)) (q (w 0xfc41ef88e907ed 0xb1c43d83dd0976 0x9fc01981bb0922 0x21ea0ddc71315aa) (w 0x6ec30a8a011b9a 0x6ee00588710e26 0x224a132c3191125 0x2c8402742c78b1a))) (q (q (w 0xb1c44b86531262 0x363447083190b1a 0x27940a284b712f6 0x21a4005887108c2) (w 0xb1e7a5887a809f 0x13b40dd804f1c06 0xc7406f404f80e6 0x21c206fc49104ca)) (q (w 0x5141d180df0316 0xbda06fc00b13ca 0x1c641ee83df0892 0xb2625d81bb87e2) (w 0x37e06f82f790f6 0x37e06f819505ed 0x65644a818b04c9 0x9964f2855510d9)))) (q (q (q (w 0x77c0aa83971fa9 0x3df442c88e906fe 0x12ec00584911f92 0x994374887b1102) (w 0x13b4027887701be 0x7d42f5404f80e6 0x2aa06fc5ef070e 0x614409800f005e)) (q (w 0x77418581a512a2 0x204179837904fe 0x206039886c805f 0x19ac34840ab8d2a) (w 0x1134041863b19d6 0x340a7418583ba 0x13b40dd400d8016 0x389c7d2414f8976))) (q (q (w 0x2c0aa84b115f2 0x1fda0d2c5550976 0x37bc40682d52136 0x6941ee8f1f1716) (w 0x77c2aa84bb0b0a 0x20402784ed029e 0xf3c34784e6829f 0x2c2aa879d15f2)) (q (w 0x13b40f482990976 0x215a0a7c081029e 0x6941648c691f92 0x231c43041bb83be) (w 0x77c0d281bb1032 0x51c71f41a58016 0x4f441b817b02fa 0x12ec0a781a503d2)))))) (q (q (q (q (q (w 0x13c05588770102 0x3cc163404f89da 0x23a42c1408190ee 0x1c641ee83df0892) (w 0x2ae25d849107e2 0x7240558a9b1101 0x22e4624887c8157 0x12ec055848d1102)) (q (w 0x20443d88291022 0x8ec0d6408181e6 0x2ae11c834f041a 0xa14335812f0c85) (w 0x15c431a82fb0daa 0xf7c31f8449074e 0x128c38a800b07e2 0x21b47a5887681e7))) (q (q (w 0x4bc2858826825f 0x13c03984ed0102 0xe8c00581948103 0x2c4988894825f) (w 0x225c48a8893097e 0x25d40978acb0c2a 0x11844f281451b1a 0x2092097c4bf10f6)) (q (w 0x11243eb414f8e7a 0xfc438c83dd07be 0x62c44f4195897e 0x154c2a783a306e2) (w 0x62e44089e5028a 0x36342bb84db11d9 0x38940a4846113ca 0x21620d2c4bf10d2)))) (q (q (q (w 0x3df41bf81a51f2a 0x62e0ca818b0e7a 0x154c2a783711139 0x22944f28145179e) (w 0x21dc0ca818b10fe 0x516097800b1e96 0x262c2bb88371a9d 0x27944bd8e250202)) (q (w 0x4bc0a28869097e 0x112428590808203 0xf7407983df10ee 0x12fc27683f10e32) (w 0x1eb422940f390da 0x3df40a4837f001a 0x21dc2858833029e 0x3cc43684bf1a46))) (q (q (w 0x142c2cf887681e7 0x3ce00580f31062 0x142c419808b105d 0x1f0c48a8f4b10ee) (w 0x204080886d01e6 0x13e03984ed009e 0x9dc38b81990d2d 0x13c43a40739d66)) (q (w 0x1dfc31883de809f 0x20638b855503be 0xf7a03acb6700e9 0x1c5c1fb81ab0fbe) (w 0x3ce1768aac8117 0x40645584fd1101 0x3a097c9531021 0x165428888e113ba))))) (q (q (q (q (w 0x154c11241458c0e 0x276449d414f8a9e 0x156c160818b85da 0x14d44e8802f015a) (w 0x328c09b402f83ba 0x232442780370e62 0x65607681d502d2 0x3b32049c9d10125)) (q (w 0xf143a241a59446 0x1ad414783508377 0x2b20fac8d91342 0x1c5c1af42258aaa) (w 0x702039c52f00e6 0x194c33b423983ea 0x78c734823884cb 0x12f47a88149121a))) (q (q (w 0x408a13bce6f11b2 0x37618080dd01de 0x21a2077c4bd1b89 0x652147c875096e) (w 0x12444078195918e 0xa3e027828f10e6 0xc0460688c50465 0x12ec147886c8467)) (q (w 0x55411c428f90ea 0x3ee07d880e8473 0x3a14cc6130d79 0x55449842c18b36) (w 0x2c43888b910de 0x21d443981d512ca 0xb1c0ca8868858f 0x203c147804f0922)))) (q (q (q (w 0x21ba07dc0fb10e6 0x348443b8c4b1172 0x21d4027886d10e6 0x268a0cac0fb051e) (w 0xa3e7d18527029e 0xb1e2a98525029d 0x21c4436873d0435 0x1a5441342c98016)) (q (w 0x21b4439880f01ae 0x35e43a819501f6 0x3b406b8abd10ed 0x13c40782c910d2) (w 0x35e43a819501f6 0x37c42b81490305 0x245443785ef097e 0x21d4005887110e6))) (q (q (w 0x51c6d840df81ae 0xfcc3ce40fb801e 0x12fc38a818383c6 0x78c0fb8276832b) (w 0xf740ca41f78aaa 0x52400581f6832b 0x352c5a6800e83ef 0x21b2067c0cf03c2)) (q (w 0x52413280cf03ee 0x4f425f873d10ae 0xb9c0058871123e 0x21d406b80df10e6) (w 0x12dc3628242819f 0x37e4a7887681af 0x21da0fbc60f1605 0x7dc4348a631af6))))))) (q (q (q (q (q (q (w 0x7dc18e886c83ef 0x151c28d41f7901e 0x21bc43480ed0ad2 0x9960fb80d703aa) (w 0x1b12014c02910d1 0x21ea164c2650812 0xb2443b8a61091a 0x35e407826501ae)) (q (w 0x21d425b8d41019d 0x692132c04f0486 0x7dc437886901da 0x13c43a80cf01ae) (w 0x90a06bc80f04ca 0x33c06b84bf1a82 0x2ca027c04f10ea 0x181c2f240b38b2a))) (q (q (w 0x1b82067c595147a 0x35e36489910d32 0x1cba0d2ca3d2095 0x17cc42441f780b6) (w 0x90e0ea80d903f2 0x9964cf84291199 0x25520b9c83702e5 0x182c51e834d04d2)) (q (w 0x76c560817284d3 0x326a0b9c10d0282 0xe44403424d849a 0xb5629a830a8593) (w 0x78c00c893d06ad 0x118c24440198986 0x25e4082811e85db 0x1c9c26181e90aea)))) (q (q (q (w 0x1f84407411f821a 0x39480442f38fd6 0xd7217bc827101e 0x21c42a286bf0bda) (w 0x15141ae42fb8016 0xdfc055886e8617 0x1aec18587110bde 0x21cc32985f705f6)) (q (w 0x48c093812b10e2 0x151400580e50a46 0xbdc41382fb901e 0x21b443a804f10d6) (w 0x2aa44b6882686af 0x7141afc04f10ee 0xc2a1abc86d06ae 0x2c43888730456))) (q (q (w 0x21ac1ab82f70457 0xbde4368875009e 0x21cc0f08c9f0ff1 0xbdc435886d0a8a) (w 0xbec11541e1809e 0x209c438887305e6 0x21d4005804f10d6 0x203a115c35f10da)) (q (w 0x21b4413822b0396 0x3541ce806c8397 0x1b60e7897d070e 0x99c021837f1319) (w 0x2e9c0a090991316 0x21a403688571596 0x73c03d887311f2 0x21d4027886b104e))))) (q (q (q (q (w 0x21b441381cf06be 0x21a2036c1e10396 0x13c435407b9c4a 0x72c46888568397) (w 0x31020f0c1c901ca 0x21d4115c877018e 0x30e2179c1cb04cf 0x2cdc39581ff036e)) (q (w 0x28e426088b910de 0xccc072874d10d2 0x21d40e5800b10e2 0x21cc0e482f31536) (w 0x99a0dbc06d03c2 0x2c43888571f92 0x13c435806d10ea 0x21d4847887683c3))) (q (q (w 0x78c0a0845284cf 0x23fc7be837f0f16 0x7841338871101e 0x1b42af88750016) (w 0x1b64138873036e 0x1faa0dbc8370fcd 0x1c441bf80ab0246 0x27c42b85450ca6)) (q (w 0x15142f7835c8157 0x21bc30980aa83c3 0x21b404f885703c2 0x13c43a886b043a) (w 0x4340db40ab90ee 0x31c47d880f15a6 0x13c055806d10d6 0x76c05a8946836f)))) (q (q (q (w 0x6dc40f810d098a 0x2ae43a806d0156 0x2e9a0dbc86d0942 0x375443081e183b6) (w 0x76c48c42678016 0x74c26282670246 0x63c43a800b1032 0x4340f0418f80da)) (q (w 0x23ec39e880f10ae 0x31c055818f00da 0x2ae0db804f10d6 0x13c0c7c0cb10d5) (w 0x277a055c8730156 0x1c5414c82590332 0x240a0dbc6490982 0x16cc26681991d46))) (q (q (w 0x185c26087150a5e 0x2c32481b71356 0x31c055886910ee 0x1b443a804f10d6) (w 0x6662a281ca8157 0x2ac0cc8d1f0489 0x222a0ccc87310da 0x21d4005804f1f92)) (q (w 0x1fd20dbcdf70156 0x3df459b83890706 0x22e443781ff1872 0x130405581b7043a) (w 0x203a0e9c8750332 0x1b40e981e18226 0x3241a841d38332 0x104c1ef83710446)))))) (q (q (q (q (q (w 0x1fe2064c53d0aa2 0x3240df41ff8eb2 0x77c2948151072e 0x5647be837f03fe) (w 0x405c0078bcf10de 0x2f3c122885710de 0x41429480ab036e 0x74c0cc806d0982)) (q (w 0x1b40cc81e110ea 0xa443640c990e6 0x132c45c88168053 0x326064886882a3) (w 0x21d406482490439 0x11aa064c1cb0156 0x23fc42b880f03d2 0x9147e48f7d06fe))) (q (q (w 0x664055855f00da 0x2c2036c8730192 0x1be037807d0a42 0x2afc164820b0359) (w 0x373a03ec81305f2 0x1afa055cd270d56 0x21d403680b18c2a 0x7546fb885c8193)) (q (w 0x1b4064871912ca 0x3220ccc8750396 0x6de43a806d0432 0x1cbc35780110a2d) (w 0x127a008c0670696 0x365407480d9190e 0x151468d8501085a 0x49c095801080cf)))) (q (q (q (w 0x66410e80670246 0x6dc501837f10ea 0x6dc53188690396 0x21d4064871910da) (w 0x45c037401180da 0xa4560807d1aea 0x440e2847d0366 0x1c4c30a8159009e)) (q (w 0x66403680c90e32 0x2d041ef401190ea 0x130447787350e92 0x1be04f88568053) (w 0x14d45e483790065 0x1b431c88750e26 0x1f610187e88067 0x444378033104d))) (q (q (w 0xf5c32d8e8c8067 0x10b428185011fee 0x75443b80671a36 0x90c4c040678a8a) (w 0x443b082450066 0x91400880670396 0x1c6472840338396 0x19e437860f10da)) (q (w 0xa2064c6ef1091 0x3240e2886d0e32 0x19c00885f303f2 0x21d4019824500da) (w 0x7543f888688053 0xce01481cb0a8a 0x19e0c2851d07bd 0x19a014c02910d1))))) (q (q (q (q (w 0x1c64295844f0c1e 0x21b441387f910de 0x1b443a89810016 0x13b484d8b290066) (w 0x31c00880ed157a 0x203c008c1cb0052 0x1854565880e8053 0x21a4008887500da)) (q (w 0xa4389807a8067 0x19e43b887500da 0x3d4565860f10dd 0x21d40338029043a) (w 0xcc00888fb00da 0x27fc063401190d2 0x44027886b0067 0x11b43e1401190da))) (q (q (w 0x4403688750052 0x21bc7528980809f 0x131c02788571202 0x1b443a80290f86) (w 0x30f41aa40118022 0x7541c389f51326 0x13e22a83208053 0x239c0c08bed0ea9)) (q (w 0x2f4c1c583590a82 0x3944e3801b0da2 0x6e180832101b2 0x229a017cac1005d) (w 0x6ec37340678b46 0x1b62ca86070936 0x425c1a683790ec5 0x2314102832480f7)))) (q (q (q (w 0x174c3fa85d481eb 0x3e8c56980a68303 0x12ca053c4b508c2 0x1ec37386ad0bba) (w 0x14bc0d383791ac2 0x1ee11285950aaa 0x9ec1f687790fb5 0xfb43bc41859ff2)) (q (w 0x264419d8fc5201a 0x2c843cd4199819a 0x274404041b39f46 0xf7c04483468103) (w 0x5544e883790dc6 0xf436e408984fe 0x6de1808387181a 0x6ee008803910fd))) (q (q (w 0x35d20dfc28b10b9 0x325482588931252 0x40343058a3d050e 0xa2c3bc889510f6) (w 0x1b844c883ed019a 0x6fe6fb81bf0d92 0x22a0e2c81304e1 0x3eea045c4b50a4e)) (q (w 0x374a0e5c2a90712 0x13e1808387009e 0x23520e9c3fd10cd 0x155411c41e1851a) (w 0x1aac288800e83ff 0x2b0404486e3022e 0xe1c165408984fe 0x8161448dee822f)))))))) (q (q (q (q (q (q (q (w 0x271c01e81170171 0xe1c6ea809712fa 0x3c1c88d38822f 0x2b0429a872106c2) (w 0x86640589d68417 0xc8a10ec03702d1 0x8740b14243993a 0x286c21e825c843b)) (q (w 0x874031424585d2 0x21ba031c16302d2 0x215c4388249819e 0xbc3fc42598ca2) (w 0x209c43b886910ae 0x9763678bee805f 0x18641578bf10ce5 0x19ca133cfef0832))) (q (q (w 0x96413384370896 0x1fdc16a885884b3 0x28f411f8867104a 0xb540c582ce84cf) (w 0x224441587fd0a6a 0x99c017887910b6 0x15aa0c5c65110e2 0x1064157870b04ba)) (q (w 0x9640c58fef0c3a 0x91403180d501da 0x1c7c427873b0e62 0x1ae42af81d513b6) (w 0x62e00882ab0cda 0x9661c3835513e9 0x1e9a124c24910ad 0x19e41e9843b09ba)))) (q (q (q (w 0x1c14354824304fa 0xc1406080bd0e12 0x18c09b82e92076 0x195c398873b0556) (w 0x21c4124821d02c6 0x29c43640638ca2 0x29e413886910ae 0xc9205ec73710d6)) (q (w 0x1b3c38783951876 0xe943d3843f0b8e 0x92405e8fed04fa 0x194432b806303a2) (w 0x4da031c2ab10e2 0x16aa060c73120e2 0x13642a683d10816 0x144c1784243817a))) (q (q (w 0x2f413e83a509b2 0x96403187930486 0x1e0c3dd87c70fa2 0x62c4388a390832) (w 0xe1c10c40638556 0x62c05e88708433 0x36410c80ed0556 0xdaa031c06301d2)) (q (w 0x19dc81b876f1f76 0x132432c88010712 0x18e03180bd85b2 0x5540d286410111) (w 0x215c5218827018a 0x182c008887700a6 0x21cc438886b0113 0x202062c2ab13b6))))) (q (q (q (q (w 0x21dc436882705ba 0x31443588730556 0x126c42c406380c6 0x215c5608144818b) (w 0x51600889571772 0x21ca00dc01b0051 0x209c0448535028a 0x754008887700a6)) (q (w 0x226062887c8053 0x18c155801b0051 0x38cc1b2401b90e2 0x215c05380ed00da) (w 0x17ec5dc8595036e 0x21ca014c0110556 0xb7441380290102 0xa643b886d0556))) (q (q (w 0xdcc111853d1821 0xa2036c38713ea 0x6e03188710036 0x21aa014c5550115) (w 0x194033401b8036 0x4400d849100c7 0x14c41d7800e8037 0x21b41ef831700a6)) (q (w 0x8944e8855b06a2 0x1a4056815517b2 0xaac78688270ff2 0x290c42b8011050e) (w 0x21dc00d8871040a 0x11b400dc01100c6 0x1a601c886880cb 0x318400783cb0499)))) (q (q (q (w 0x2b040ee909706f2 0x58c0b4812300aa 0xaac413853503aa 0x29e23780a68117) (w 0x22e84d808b0ff1 0x22c06a82d50ec9 0x29c0aa909704fe 0x22e155882710ae)) (q (w 0x443ec81d71759 0x29f43e28e38814f 0x21bc17380bd03f2 0x554040807b10e6) (w 0x1244155882710ae 0x3b484d87f9118a 0xe443682dd014e 0xaac0458869014e))) (q (q (w 0x21c400880650036 0x388404583c880f7 0x1ec032801b10e2 0xcdc46d401b90ee) (w 0x18a032c54503aa 0x4200dc0110036 0xaac017406380d2 0x19b42fa871f048a)) (q (w 0x276c0ea855f0d72 0xbe23780110036 0x58c10e80c10f05 0x1a60ea8a39178a) (w 0x277418c89e7001d 0x1f9203dc46106e2 0x1ec43785cf0e5e 0x24c4e88c8f0ff2)))))) (q (q (q (q (q (w 0x21cc41385350296 0x44155846110ae 0x1a406c80e901aa 0x276c24881d50396) (w 0x1fe402d81e680d3 0x215c43988270126 0x58c0b480370922 0x35403d8c8e806f)) (q (w 0x14d44e88ac1006e 0x1a442b8827030e 0x75400885c50556 0x14c00d802f13b6) (w 0x16dc008402f8022 0x322017c02f031e 0x82a01bc0110bf2 0x209c437815500a2))) (q (q (w 0x7e403185c510ae 0x7542fc82ab006e 0x44017801b0e7a 0xdc032886a806f) (w 0xcf45c8402f805e 0xde00880ed0076 0x197411483890929 0x1a74484405b8bf2)) (q (w 0xe1c6de88090e22 0x395432d83c080d3 0x4dc00a86a50302 0x1e8c39880030002) (w 0x28e43bd87730f06 0x31b43c485d68007 0xc1439780158076 0x1e0c00183210d4a)))) (q (q (q (w 0x2a40b240039472 0xc140fe801517fa 0x74419083250d4a 0x13c001c003178a) (w 0x3acc43440158922 0xbc00a80d510da 0x1e843e540158036 0x174c20787250a9a)) (q (w 0x1c34388869d0d9e 0x230a01dc65d0712 0x1efc23b84590a9a 0x1a43c1801f0cb6) (w 0xe1c1028a510466 0x7e46280ed0076 0xec00a80ed0006 0x5600d802f0922))) (q (q (w 0x5a410e812703ed 0x124c435404f82c6 0xa045c01100f7 0x14076801f0076) (w 0x4400a86870116 0x21ca001c01b005e 0x21b4413886f00e6 0x17d42f8802f0556)) (q (w 0xe00d80110006 0x21ac00ac013031d 0x582001c0110006 0xc843ba86a500b2) (w 0x442fc80e50392 0x215c0d9886e803f 0x1f04784403b90d2 0x1cf443688690076))))) (q (q (q (q (w 0xde4028870080e7 0x21bc1128155034e 0x215c41382dd0ff2 0x1cc076909b10da) (w 0x4439e805b003e 0x1bbc397401f8b8a 0x7e42c88fe9006e 0x23147108783003e)) (q (w 0x17e402d807301da 0x4403d801f8022 0xc00f86870312 0x21dc008801b005e) (w 0x16d200dc28b0007 0xfbc2b5401f8a02 0x18b463e402f8a86 0x4ac1e1403787d2))) (q (q (w 0x152422e81af0932 0x1ccc07a405187aa 0x1ee4028850f01da 0x283c15186270f46) (w 0x26446248fc5082e 0x20e202dc6c90406 0x16c039c0110bea 0x21bc1098d7280b7)) (q (w 0xa1c31781c5034a 0x2b0441e900d0ff2 0x21a430580cd0ef2 0x21c4439882710ae) (w 0x3f141f68df700b6 0x22e00880051322 0x1e943e380510a1d 0x22c51c81e10832)))) (q (q (q (w 0x3f141f68203000a 0x6fa028c0111322 0x415c552408b81da 0x7841908f1b0d4e) (w 0x225c06683830116 0x3f141f682030d92 0xaac028408b9322 0xc00d805b0116)) (q (w 0x56c19c900c80a3 0x1de42a481af117a 0xfb41de80e501ae 0x4400289911f8a) (w 0x15240b887e28117 0xc9468982010e9e 0xef44ae8a3903c2 0x24e4c88fc507da))) (q (q (w 0x16c049808b10d9 0x146001801b00a2 0x21a425a85290f09 0x39406a886b104e) (w 0x6c436805101da 0x169c10180f480b7 0x78446a8be3064a 0x1704804408b8e66)) (q (w 0x144045886b10d2 0x6c436800300b6 0x21ac02f821a8037 0xb9c3f940518036) (w 0x7e433d900f0c02 0x78451c83250406 0x440768abd0a0e 0xc00d805110d2))))))) (q (q (q (q (q (w 0x144145886c80a3 0x78433d40518006 0x283c817807c80b7 0x78403e405f8d92) (w 0x415c06b407da05e 0x1840ad86a7035e 0x57c0cc408b8146 0x4430080731536)) (q (w 0xfb43bc808a80e7 0x26443708203030a 0x3b414580e50d92 0x1cc02f407d80fa) (w 0xc028806500fa 0x23ca001c80f0036 0x3e4c134401b818e 0x17e0d5818280a3))) (q (q (w 0x50413440658e2e 0x56406e832080e7 0xe1c01e83010006 0x21c47e8800280fb) (w 0x3ea2045c86d10d6 0x33442d837f147a 0x24e44580031076 0xac43338f930cbd)) (q (w 0x28e51e80cf0936 0x29e001897904d1 0x21b4001801910ad 0x2f600c8866815b) (w 0x2b444080731085 0xc43680050922 0x21da039c0110116 0x3c443b40ad9076)))) (q (q (q (w 0x22c062c83b0183 0x644fe407380e6 0x19b4001886d1f8a 0x22c4368013017a) (w 0x162a05ec0110006 0x3c1c40084310a7a 0x2eec451813313ea 0x1c6c05e83871076)) (q (w 0x44009866d0d72 0xc045886d0986 0x312406040bd80e6 0x1cc05e887d0116) (w 0x44045886d000a 0x29e49480a680e7 0xe5c1d680d505d9 0x78c478826100b6))) (q (q (w 0xe24370861f07da 0x264406684ed06fe 0x166424881d30d92 0x19b400880030986) (w 0xf460586dc817b 0x29c05e8301070e 0x24a4045859910da 0x181c05140a780e6)) (q (w 0x2b442b40a38b2a 0x4c24880a70146 0xc04580730022 0x2b649f8002814f) (w 0x33c21380510005 0xc42180890146 0x29c06280110b32 0x21b4008800500e6))))) (q (q (q (w 0x146438808b0922 0x215c0a482b302f1 0x12e4230899d1316 0x215a039c00310d6) (w 0x1714028854509aa 0x2e4190407380e6 0x2260018159063e 0x222051c4b91561)) (q (w 0x239c41080a7807a 0xc0423785c500a2 0x222039c073070e 0x24a05cc3010262) (w 0x63c2e2805115d6 0x144039805300e6 0x216205ec0110b8a 0x2f426a80c193fe))) (w 0x1714028854500e6 0x1cc0c785c50126 0x127 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1245237),(2,123703179010133),(3,66527433515093),(4,12281348129),(5,2040039),(6,1121514516997365801),(8,983093),(9,139102516093015),(10,1139528361791397975),(12,1013427026428895272),(13,684615321202122776),(14,5755942663878540451868),(15,1837537373954220110),(20,1139543211977138389),(22,14228693133),(23,3837386691425358962720),(25,6510272597),(26,2535581007550171734135710301929516),(27,4612235514763444789325),(28,64987584768766307017072693),(29,9335065929417403039798),(30,34088551882759),(33,104465886683271),(39,14942254530466181971985),(40,56081535901736),(41,7933054781343073214504),(43,65289853135172510507507753),(45,37783064384031420385181716),(46,31435281291173554540453893),(47,9445872500154570563737),(48,277331514832676017345067860009),(49,968390475097317429),(50,9335137992516784808089),(51,1035945570361876582),(52,33249297426087678201675820),(53,84121834545192),(54,8560329699925942526005),(55,100062068400153),(56,84121834528808),(57,127007887630376),(58,70126220951303235763732521),(59,684622468900487209),(60,9445818456959444811921),(61,139102583201876),(62,47282691416093),(63,122406875367138913148878854),(64,9335137992517053243549),(66,53332153114644),(67,391835709717291015),(68,3099291722653125238790),(69,56081536172085),(70,1139547059529613432),(72,539804727765020336780639010951),(73,127007954739240),(75,68723168157725),(76,139104865656919),(77,508960090045734941),(78,549707644132965457773498335366),(79,53332152868889),(80,1044962112981884953),(81,999917329071677590),(82,71333560125763489279221905),(83,25389729855899472572416023),(84,1475820599486753849348),(85,77380587593332633129156772),(86,7969952794534153199656),(88,140754200436776),(89,1062976521021718568),(90,7969714099905679753256),(92,3210111801434287865879),(93,1031441426817859781),(96,954863184950075446),(97,1139536064413335652),(99,8322211925),(101,14228095063),(104,116010960257179),(105,76170665523407541956149395),(109,468429893160804397),(111,136905371910184),(112,62128917176352),(113,1823973793681547270),(115,68725181227033),(117,14362312789),(119,1013428127551135879),(121,6457081081462711713832),(123,76472859846120726573711412),(124,71637304380335269904613428),(125,65289927305011402011459716),(127,84122639949876),(128,9298239993615932465245),(129,86321663205428),(130,1013428677709635731),(131,117107988783156),(133,86321931657268),(135,84122639835188),(137,123709353599129),(138,1116978479696379937),(139,562997236112728088),(140,117108525670452),(141,117107988668468),(142,140754200338472),(143,8301994200505779429521),(144,7822122130718134927413),(151,9298113859840010592280),(156,8892371100950235349032),(157,100615582801972),(158,136903627317395),(159,9482765982804229693492),(166,122060287959187),(167,8449622218285445210325),(168,616561847306179106371832971288),(171,968374534258720808),(174,2109618203412279465898788025196565),(181,7859002109165579575348),(182,959367336950964276),(185,959367336481202216),(191,8523395679932774555780),(195,126459139006569),(199,14363033724),(202,1139547610023649433),(203,824250001341005875),(206,66800826099900788803485832),(207,123709421158521),(208,131949784768604),(209,393263),(212,66497856775238581174181940),(214,100616992293014),(218,4612190477667524861974),(220,8412688192243149996164),(221,69521167682613175105888309),(227,9445746394409080692769),(230,34087612162065),(233,963870384137904182),(236,2292167327157487844275786548052007),(245,85771571437601),(249,5792966772361092284561),(250,569519521387219274612482367529),(255,69521536631052732615360553),(257,1024047),(260,95118829191208),(262,9335097462319832473640),(263,90718635196456),(264,125905154768936),(266,95118829854772),(267,125905692565556),(270,17593863929863),(271,1026915284114505769),(272,4612194981816908390486),(274,8302003207706040836241),(275,136904298405940),(277,136904298168407),(279,7969736621752241520786),(282,1040435979809603719),(283,1139547611097374873),(284,69521425950588290358050857),(285,100617059360808),(286,96218475716648),(287,127005338427432),(288,100616522227752),(291,968374537145409671),(293,103366039478324),(295,990910679572586548),(296,1035923583015108649),(297,70126183859667699789512744),(298,164715277033235620406669319803496955191320),(299,8486470664937018941593),(306,8265105224756295368854),(309,1049422835011190824),(310,792724804889280552),(311,1044931881714614312),(313,1044926384022028328),(314,8892371075659052679208),(315,569520428339950992607384117289),(316,5132046385739697410853281790525572),(327,76473745600622026812989589),(328,972895731307323525),(330,9187559537976546631721),(331,1067480666646577192),(333,68725986934801),(334,1139511322648936488),(335,69521425955105634350530710),(336,70126147164345635039248436),(338,1139506374780420148),(339,596759038729724023150413791284),(342,4612194986215491715130),(344,8855482117502895767718),(346,8191174121176740053134),(347,309516445693139241312979468332),(348,1013423726082072711),(350,12819341489),(351,9335083923479846879284),(352,972895730904744068),(355,8449622218285310992597),(358,8412152194057900466201),(363,7896161326732369788982),(367,3173222816886496198680),(368,69521536635570073923379337),(369,1085494519158989007),(375,132503030849576),(378,132503634845736),(380,132503030603816),(382,9335137995816192155860),(385,16912228437),(390,1035913683047792665),(391,12282388532),(392,12550823988),(393,7969952787936882098216),(394,1139547611097506008),(396,1031446924644491461),(397,1085494519158644788),(398,1121528813736173783),(403,8302021240249244057760),(404,34155733477834273237237789),(405,103366039601204),(406,97867541938228),(407,846774597487591476),(408,103365100077108),(410,104465886920839),(411,51682885181459),(415,972863841443692689),(417,136904297578520),(418,68010194893611052574179473),(425,3209918132354780545028),(429,68726993764414),(430,6752017294917106384983),(433,981889732597473426),(435,47834259382294),(436,3691225113),(438,8892362054164602585128),(439,139100906020916),(440,1031444175731146949),(442,139100905906228),(443,139100905775156),(445,824242854381518900),(448,1139547611097391257),(457,1013430876934627473),(469,97926681120450758465191940),(472,1031444175261311109),(476,76472749417889753648480352),(478,68726389661775),(479,1013428127953821748),(486,1139528367697264668),(492,72845824371576973833347113),(493,4612118413475410706494),(494,136904298946775),(498,6493961058811382956168),(508,77380587633869427754631340),(511,104465886789684),(512,9335178524913900683425),(513,7822068058931142778921),(518,6752053328661927673943),(520,7969961797884983779461),(524,224854020571180),(526,5192893616968319584908098972024982),(527,9664077865),(528,1040450275608486041),(529,76473007717344430653481012),(530,972895730905170073),(533,986407079945412756),(535,1085494518219399313),(544,101553901355202208690978892),(546,76473265985273360310304932),(552,70126147101300737210228788),(562,33853944789828779494457388),(564,968374535735943315),(566,3691421737),(568,8560320643241886785589),(569,184665178854596613),(573,972861642084851764),(575,896320791733747847),(578,418865005472260125),(579,95118292983860),(581,563003285440143392),(586,495453140528119846),(587,1017933926738911284),(590,100612897669161),(595,103366375276596),(596,100615381483572),(597,9298280541413258748057),(598,1139511321575858228),(599,65289927205902523059724340),(615,103915527053364),(617,100616321007668),(618,1040432125545472040),(619,3800421126440300519446),(624,7969952822025031721012),(625,968391031027605556),(626,5192923329040936266926642786893864),(627,67103352950413652806238343),(628,1153060604707446836),(629,97868145918004),(633,508963939410173993),(635,463904850170945558),(636,309519165997558267717840388125),(642,954848891298914397),(644,67706597951743497194602537),(648,8560329705974398378119),(650,309521885637935045363764658208),(652,1013430326977044532),(665,9298019298545446846516),(668,127008962437172),(669,1026939476591665204),(671,53332421566493),(686,139100905914420),(690,2751701009),(691,563017030140936269),(695,4169464099250867585028),(697,100617059221556),(698,7969880749585170899077),(700,124807187562548),(701,68727664525357),(702,124805576818740),(703,972895730300821651),(704,118208037281844),(713,127008961380404),(715,66498890031595289398247476),(717,118761685901447),(718,972894631259168916),(720,959364588843016244),(722,76473450493252543580897332),(724,100617260753062),(726,1044961021926613044),(727,104465886666804),(728,4612194982366663966756),(731,139102583955577),(732,53332153114679),(735,70126147164355527891656745),(736,123709488275639),(737,8892393618947298459688),(739,29017724939481407440912404),(741,1031424931592904756),(743,4464575992126815543303),(748,14966300734),(749,1031422181739896884),(752,84122639843380),(755,990910129816936500),(756,959367336950997044),(757,65289927034743744034037822),(766,9335137994716411568180),(770,1153060607525888052),(771,128108608659496),(772,7969961801733610037300),(773,132506789404712),(774,1153060607123234868),(776,132506789388328),(777,136904835899432),(778,136905372803112),(779,1080992019110461481),(784,954848892909838389),(785,1031424930250530868),(788,37783101318059662709833774),(789,104465886814260),(791,8389435437),(793,4464575984431777783833),(795,9335183005420361007156),(798,1139511321576022068),(806,100616455241780),(816,5608481308422950846488),(818,136905372737752),(820,53332153114656),(823,8301994186211859808392),(824,2751668241),(826,1031427681042202664),(830,1139500876215558196),(831,139102516387892),(833,139098758209588),(836,25994783133577488414113798),(837,20771662165439751099645084773223088172),(838,1139543212379906212),(841,70427898945374173921443892),(845,117110606028852),(847,53332153065504),(848,14942277077601376845828),(849,86321663098932),(857,689131016531509288),(859,9335020892328060756020),(866,1139547611097399336),(867,7382425622),(869,8389255239),(870,968374537145385126),(873,116009483796532),(875,896316941429547060),(876,8117540287063797243956),(879,68725987008574),(882,7583752233),(886,70124560519167615516966952),(888,569517707998579912017085382804),(889,12027786099448148049998),(892,9297861642867379445813),(893,968378385771470900),(897,549710667369788644338594611334),(899,549711270762787296477539614862),(913,126457864577158),(915,1013427027301343385),(916,4169464113549619372064),(917,563012082741321776),(918,12483657775),(919,222652312633348),(922,9445746396066469290144),(926,56628540252201),(928,62126098161681),(929,4726370955357657052963518199046294),(931,7969745628951496245380),(934,5839167517),(935,3320765255823988736044),(936,3350807),(939,508963389520142377),(942,8449599696438547390597),(943,436896998315204629),(944,436896995362447385),(947,29319919518907465386524704),(948,3252517),(952,62129319632918),(955,8389533751),(957,216057927548972),(958,14646976032994075500562),(960,3020234784),(961,222105241501740),(966,216060075294796),(968,8560320664684242632789),(971,3252549),(972,3318085),(974,123709488152729),(980,968374535467466804),(981,37782695435646846175428684),(983,88520953921552),(984,1824004580007124998),(985,9187446939737511731252),(986,9150598488138068492316),(987,3318097),(990,8560320698773867495464),(993,1121528813467148328),(994,3837138962656105013255),(998,4095641108457292709927),(999,68725987008559),(1001,69218973125751843936706610),(1002,391851654649405462),(1004,125352446599209),(1006,67103352950392208973291561),(1012,1955562061588078952454),(1014,8892375574859828232232),(1016,436900846740611104),(1017,563012082808250416),(1021,9335083927878564495412),(1023,6107619413),(1026,8302034750498168823961),(1033,80274080735272),(1040,6510010397),(1041,468430992873742368),(1046,75263602223817844864352308),(1051,84122438541352),(1053,8389443639),(1055,9298113876332685008950),(1057,7896161326732369723446),(1058,184665178586120197),(1059,968391031631585332),(1061,8523409190181364228249),(1062,104465886642228),(1064,995342248570970131),(1065,131956831363177),(1066,8449622214436684669076),(1091,69521499733023047719583829),(1101,90170222338100),(1112,968374536943902772),(1113,84122774151305),(1114,84122438606985),(1115,138001326964788),(1116,136904567357480),(1117,544992185599828009),(1118,8389378110),(1119,51682885672982),(1120,68726255427661),(1121,6308913214),(1125,136903760986196),(1129,302091223272145661583155380268),(1131,60477300727830),(1132,15436669071),(1134,136905372737749),(1135,51682885394454),(1137,1130524467246309524),(1138,387356301359243317),(1141,855784543575113768),(1146,1013428673683046536),(1147,116556353568855),(1148,119307280253012),(1149,119305065365528),(1150,119307280253024),(1151,119305065463832),(1152,1121528813736173784),(1154,119307280056404),(1155,119307280056406),(1158,1013430327178879126),(1160,65289853135181856356343849),(1161,69521425955105633276846121),(1162,1121522215726293032),(1163,60480052191273),(1165,65289927318509008431759492),(1166,2109578588423922127133101053329414),(1167,131956831232041),(1168,7859137218253643218984),(1169,117108257234996),(1170,8486475169637701173382),(1171,48362678163893039876046888),(1173,8449581681490282053765),(1174,8449577176787116400692),(1175,846760851511083048),(1178,100617260728486),(1179,9187451444436650565735),(1180,75264081852691054882660404),(1184,121510330744989),(1185,15089679859869974413318),(1186,1121522215592075304),(1188,9445872508949925167261),(1190,1031424929914322984),(1191,139104932995112),(1196,70124671231164953828556840),(1197,8412688192238989131908),(1198,8389451823),(1199,6510305342),(1200,70126183936238790938525736),(1201,1040453574210543748),(1202,1490976),(1203,139103053660317),(1207,534855084593347409656545460358),(1208,100617260548128),(1209,8523368657785120546951),(1211,1085494519158907076),(1212,100615582834820),(1215,8389402653),(1218,117107988676660),(1219,136904768675993),(1221,117108257235078),(1222,62126568054816),(1223,62126098292768),(1224,1024092),(1225,3691380768),(1226,3691397158),(1228,86321931657350),(1229,105011749986407),(1230,8523368657784918974599),(1232,999917328870719671),(1234,1810557),(1238,563003286044188704),(1240,1139542655241158743),(1252,968389382498730167),(1254,53332153090118),(1256,139102919516317),(1261,6510010393),(1267,999917328870793351),(1268,53330005270545),(1272,53332153114694),(1273,8389492828),(1274,3691421734),(1275,37783027504065619404734508),(1276,53332018634781),(1277,508963939410231334),(1278,8855464076159572877366),(1279,8389402709),(1292,120411020517526),(1294,51681207705638),(1295,113260906021007),(1296,218254266122244),(1308,3959857172),(1310,127005875298344),(1324,8560320698774942154901),(1327,436896998315204628),(1330,217707194990636),(1340,436895897662758932),(1344,100063141765152),(1345,85772108210197),(1355,76473450434699700372865184),(1356,122602056810528),(1357,7583637536),(1358,68725986992148),(1360,247720521641435143),(1365,139103053717710),(1369,16106463264),(1370,108312969494662),(1375,1044931881580167208),(1377,3154452512),(1381,136904768659609),(1383,1126024165952250003),(1384,594278926303732231058777817224),(1388,68725987065885),(1396,8389378103),(1397,68725987008567),(1398,8560329635047307460663),(1404,68010194893611054185111712),(1406,3221463065),(1408,2109620692289712716710386317246500),(1413,140754200305879),(1424,118209782145156),(1425,8302003222551192674454),(1427,495453140528439334),(1428,8389304349),(1429,9445872508951535780027),(1434,972869339471618183),(1435,62129320009766),(1439,8389509214),(1446,972865490711134341),(1457,126451958226985),(1458,9445872513900143747260),(1459,1044962122310688903),(1481,1139540462862303355),(1484,954848893111279751),(1486,9335065929974743187604),(1493,8389509182),(1494,131949516365865),(1509,121502545199136),(1516,12819292332),(1531,1130522268155822230),(1534,3173083187703512612868),(1537,10470006881),(1542,34088551653395),(1543,1117018059497611305),(1546,53332421550112),(1548,4501460462632102674469),(1554,108313439338637),(1564,62129320009798),(1570,85772108308513),(1572,8389533797),(1576,8389361723),(1582,4132476041012858945552),(1583,468430990793433129),(1587,418881500093194260),(1590,468430992672219143),(1592,382828510462550021),(1605,972865490711117956),(1607,990910129817288852),(1609,67076719501344),(1610,68727664844845),(1611,483360),(1613,7305658333200229924999),(1615,62128917299217),(1619,3837377657284981891077),(1623,968378385771675814),(1629,33853944789827131569438764),(1631,222105241526313),(1639,1139540462862303419),(1649,222657614962764),(1651,8523395679932774531204),(1654,127005875388591),(1669,1080990360916385847),(1672,140754200223897),(1673,33853944789819433645621292),(1676,100616454529047),(1678,67102983767830900373586054),(1679,68727060881502),(1682,9335065929974743072916),(1687,123709488251033),(1688,8560320698775009042565),(1689,7969817696441138839687),(1696,139104932995288),(1701,118757524643975),(1705,972865490711117959),(1706,972895727750684820),(1716,1085497268072390820),(1717,140754200436965),(1722,12282159236),(1723,972895731307823254),(1725,139104932995301),(1732,100617260679303),(1735,67077793439799),(1740,436895897662758937),(1749,9335178530960543547549),(1750,544758906216522944908151144581),(1752,972895731106570390),(1758,8188182583),(1761,999917878962176135),(1764,1121518367436087431),(1767,9335137996365948010660),(1770,3691421718),(1773,9999654962),(1776,1139528917520195737),(1777,1130525566757953671),(1779,4160987161),(1782,15944596504596),(1789,999919528296767623),(1796,9999671349),(1803,972895727280881800),(1808,29140078370836),(1809,9335137994716412084412),(1811,126457663250599),(1816,972885831676248197),(1820,30829748465705265861550086),(1824,1121528813736091801),(1831,3136266277794537988117),(1847,8302034750497363517593),(1850,9482765964655509372982),(1862,68726859505751),(1876,53332488675353),(1881,1139534415213011092),(1891,3837386660635610390535),(1897,47833453633555),(1904,139103322218702),(1908,1040432131183337622),(1913,563017029335531597),(1914,62128917037073),(1921,9335178530961348853917),(1926,3020103697),(1929,999917329071923353),(1933,3505273228957730586668),(1935,123709689569425),(1937,53332622811168),(1943,76473044561290229835415580),(1954,1085498917339480236),(1957,139104932864215),(1960,999917878961954963),(1965,29017651170518961356374044),(1973,68725181423645),(1975,8744770122914773704864),(1977,1071984270166999175),(1982,68727060881470),(1997,53330005327897),(1999,391851654649405465),(2003,1013428675696337032),(2006,468430991934283817),(2015,68726725238869),(2016,122599707697190),(2017,896316943107244164),(2018,1024108),(2019,60479649800247),(2024,127008694263961),(2030,1013428127954239645),(2031,2109625644049131898388847865774084),(2035,126452226727991),(2042,7583809577),(2044,8389492795),(2046,7583809581),(2054,27112497196),(2073,722988418703555085364703068164),(2087,8389353557),(2091,68725315878991),(2115,9335174030110769184956),(2125,22541666254865),(2139,139104932864213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695898 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15140428e4f117d 0x1cc0298092817b 0x14600885c500a2 0x21b2039c173104d) (w 0x2bac42b40198032 0x15242428f5a8127 0x22f41cd83ed0a96 0x11bc1c38fc51322)) (q (w 0x21dc0498857018b 0x1ca064c0110026 0x32400c800312fe 0x4400988770006) (w 0x2bac060401990d6 0x375404b80b880e7 0x1cc4368843000a 0x640c780110032))) (q (q (w 0x25e41d886080e7 0x287438888c30f99 0x21a405e89f08173 0x1ce03983330032) (w 0x1cc436800510d1 0x6643580190022 0xc0ac811710ad 0x3752039c0190922)) (q (w 0xc041c3807d014e 0x215c00c849108de 0x29c0298018814f 0xc0404440a78022) (w 0x1f46ea803d11ca 0xf600c8491070e 0xdfc2f58e7500bd 0x50c0f18555053e)))) (q (q (q (w 0xf4433885d097a 0x29c04580510006 0xf603980190922 0x14c4138de110ed) (w 0x208400c80030022 0x214c032886c80e7 0x44039890710ee 0x6424880510006)) (q (w 0x2eaa032c857007a 0x27d404b83870b92 0xf6032803d00a2 0x19628384f507b5) (w 0x3c4a01ec03d10ad 0x12e405682570362 0x524008805100a6 0x14e00c8003007a))) (q (q (w 0x52402882e1106d 0x14600c8003007a 0x3e9a029c05310d9 0xc01e805300a2) (w 0xc25e8052807b 0x20c200cc03d0032 0xf600c88250e7a 0x2162028c40310b1)) (q (w 0x2162029c8291042 0x640dd80390e7a 0x3cbc45340738022 0x56439e811700fa) (w 0x215c24880190006 0x1f43d7407380e6 0x124400c800313d2 0x26744c5817710ae))))) (q (q (q (q (w 0xc0a1800308c2 0x50c19f407380e6 0x1cc01c805100a6 0x14600880190006) (w 0x14e00c846d10b9 0x12e401c846d10b1 0x64001805300a2 0x6c423f40398022)) (q (w 0x35dc78986f10b3a 0x36c450c83df124a 0x65c6ed814908c2 0x11846d88d771c4e) (w 0xc789853d0292 0x1444b9896e80a3 0xc0a484611b62 0x68a01cc0630072))) (q (q (w 0x21b2028c01905a6 0x12e403140398072 0x1fa2029c0390006 0x14600c8e2100a2) (w 0xc01c8053120d 0x12f46aa40398922 0x14e001803903d2 0x16141ef84490e35)) (q (w 0x4435c8af90b0e 0x1554001879d097a 0x3dbc0c98f0300c7 0x378c1ef81bd0a5a) (w 0x1e742aa890d0096 0x42400780ef028e 0x12f40f4805301fa 0x62025c0030072)))) (q (q (q (w 0x3dac42c40538aca 0x11c03e898b10ce 0x3f4447a8177007a 0x1e7402584bd0922) (w 0xc01c81e30286 0x264437c888480e7 0x1704486806309da 0x50c02584bd00e6)) (q (w 0x18e001803903c6 0x2dc00086a51fbd 0x28e4710832110c2 0x35403e800f00a2) (w 0x5dc5a6803d008e 0x12c25e8fd111ea 0x1e741dd81e30286 0x124400c80390006))) (q (q (w 0x212c774809c8003 0x22d4381827706c6 0x78c00c817509ce 0x12f40a1890d1ea2) (w 0xc2aa88050d6a 0x32bc2148a1e807b 0x3d4438183630382 0x67404a8ee0808f)) (q (w 0x8c02383451e3e 0x1ad401e86210242 0x17047a88805121a 0x12c25e80630002) (w 0xc0f181430f3a 0x1b2000c0390aaa 0x17b45b188570796 0x209a011c0110032)))))) (q (q (q (q (q (w 0x21b442b80399042 0x50c0bb81e303b6 0x2664413403d8006 0x8c43688571042) (w 0x3f445b140238006 0x4001803d0046 0x27d2011c0190022 0x215c43482df04b6)) (q (w 0xc0ac80230972 0x8e00c80010922 0x27e455a8469104d 0x11c443b868d12ee) (w 0x16542888bad0006 0x21a45b185ed0fb2 0x25da01ec0110032 0x21b42aa8ce70762))) (q (q (w 0x28641ef83d9007a 0x2eb45b187d905c6 0x52400880190002 0x209a023c0030046) (w 0x21dc1ef89f913a2 0x1f641718471007a 0x241c4348bad16c6 0xc01180470972)) (q (w 0x6400085ed0922 0x1ec43b40018022 0x44000802388de 0xc0ac8116807b) (w 0x7a023c03d15d6 0x273482b803f1286 0x184353830511be 0x159c1c184f1055a)))) (q (q (q (w 0x3a342a289911f8a 0x5643e786c90dbe 0x215a00fc0190006 0xecc645403f808e) (w 0x244444487d303c6 0x4400c80011c12 0x31418080030986 0x11e01f886d007a)) (q (w 0x262c0bb88b302f9 0x14c3fb81ed1a96 0x130c0238113104a 0xfe001803f10da) (w 0x62023c00110d5 0xfc16b804b88da 0x2e72028c0010022 0x21da029cd250176))) (q (q (w 0x10ac1b840138026 0x144199801e80c3 0x7e436803d008e 0xd441bf841f0731) (w 0x47c35a866f008a 0xecc2448979001e 0x4343938529020a 0x7c261801900a2)) (q (w 0x244443788270006 0x6400880030986 0x21da022c01f007a 0x325c689405192fe) (w 0x143402d81910f02 0x647e289910406 0xf400f84c300ae 0x7e0018019008a))))) (q (q (q (q (w 0x80c3f9838309f1 0xb9c7fa8fc51322 0x11401e801f0032 0xf6000807a803f) (w 0x7c00888f7008d 0x11bc01e8010803f 0x50413285e2807b 0x209c1bf81db007e)) (q (w 0x3a344bf88bd0ca2 0x157c2f680010a8a 0x165401e8877008e 0x64008800316c6) (w 0x4400f87d9003e 0xe4c03a403f8032 0x14a433780610aea 0x24142f6810d0e4e))) (q (q (w 0x5045b1859508de 0x7c0f1804b10ae 0xfc43680190022 0xc5c06940458006) (w 0x5d45b38d31001e 0x11bc482803d0bda 0x215c0a08b630b2a 0x4400f81e30096)) (q (w 0xc01f886d0032 0xc9c3408734807b 0x16fc15c8f7306e2 0x11401e81111316) (w 0x2eb45b1859503c6 0xfc482886d0bda 0x4400f800308de 0x4400f87d90032)))) (q (q (q (w 0x1eac43640038032 0x143ff86c91de6 0x63c435886908ae 0xc00c801f0bf2) (w 0x1f72000c0010022 0xeec21240038a7a 0x12e442b887118be 0x443b85e71556)) (q (w 0xc4c07d401196c6 0x24b423084b91246 0x15fc00740198002 0x6200fc99d078a) (w 0x179c555801f0022 0x12e4230892d10ee 0x449187a90002 0x409f8d108023))) (q (q (w 0x21dc0088875003f 0x36aa01ec0230023 0x3e201fc00106ee 0xae4000803f06ee) (w 0x23e46a08874807f 0x131449c404588de 0x2c68588570002 0x116435804510ea)) (q (w 0x238c3ae803f0b2d 0x149c0298d25173a 0x248c022886d0986 0x21dc008803d0002) (w 0xf600084968023 0x30341a080410add 0x4b41c386c71f3e 0xfe30082e700ba))))))) (q (q (q (q (q (q (w 0xe6c0b182411a31 0x244a680d5130a 0x1b1c09185ea8083 0x203a022c653070e) (w 0x26144a640478022 0x276c436404b82ae 0x41c0a783b880a7 0x157c7598527096a)) (q (w 0x11c43b800100a6 0x215c000804a80af 0x21dc2db804b80ae 0x309405781ee80b7) (w 0x1dc12885810576 0x7d423f8723001e 0xecc18c89a10472 0x1b345ec815508c2))) (q (q (w 0x2b3a02ec001061e 0x163c0c6841d0dd6 0x175c0e182830576 0x10c41dd88d904a2) (w 0x15b44e4855b13ce 0x323c276851f1556 0x1b34111805d0d6e 0xc3c23082bf17b2)) (q (w 0x40aa863916c6 0x120c18c8dc280bb 0x41c08d800f08c2 0x12042cd40618002) (w 0x41c08d800f1556 0x85c31b40638002 0x18403184450e02 0x46c00782470aba)))) (q (q (q (w 0x240aa805d020e 0xc3c438886d0c72 0x11bc2cc803b10ae 0x16c02b80110b26) (w 0x1272008c00110ee 0x44439803b8002 0x8c02d805710ae 0x8e08d892a8023)) (q (w 0x21d202bc28f1d65 0x24dc54040118022 0xc54005887310e2 0x21b202dc1d5096e) (w 0x11c008805b00ae 0x2aa025c04b10ee 0x410887170c22 0x2564120898480af))) (q (q (w 0x8441878675129a 0x256202dc0010c26 0x19d4426855d0586 0x43098211061e) (w 0x186037886c80bb 0x11c30985ad00ba 0x4485b804b10d6 0x2caa02ec00110ee)) (q (w 0x21ca031c00106de 0x2c42b891f06ba 0x2c438809f0a8a 0x1746bd90b710da) (w 0x44025886b008e 0x137c6fd401190ee 0x24b444d83df001e 0x6425c85e7108e))))) (q (q (q (q (w 0x21ac0008211101e 0x11e57580108033 0x1340bc40198032 0xa4c007806b04da) (w 0x1384188837d0766 0x1b4c19681131136 0x1b6c49184c30662 0x203c00082110022)) (q (w 0x16f200cc01910da 0x50c051404b8af2 0xe1c00888bd0a7a 0x3eb41ad405d90d6) (w 0x26942c2406d870e 0xf7c22181e30aae 0x130c49188550a32 0x1b2037c0010022))) (q (q (w 0x21b40378bad0dca 0x17443a8011008e 0x14c00cc80f0032 0x1be6f3882680bb) (w 0x443583bf070e 0x1d600c805d00e7 0x21c2011c0010045 0x2843ea83410ba2)) (q (w 0x4b436483871b7a 0x21cc008861100ef 0x21c203ac01900ea 0x4b43b880770c0e) (w 0x17403a801100e6 0x1b2c344405d8032 0x21c462f8ac3192e 0x1ce550878116c6)))) (q (q (q (w 0x2b0c64b88d315d1 0x1cc2e287810d92 0x113c7ee40738022 0x21ac3fc886d104e) (w 0x1d60e481d503a2 0x223444b83bf1065 0x1cc0ea81c900ea 0x1d64c780738002)) (q (w 0x209c43683bf10d5 0x1d40ea807b8002 0x17403982e715fa 0x180c43840738032) (w 0x1d6008863300ee 0x1cc03a803f10e5 0x32ea00cc05d0032 0x448e403f87ce))) (q (q (w 0x6600c887480bb 0x203c491862306f5 0x1ea2039c00110ae 0x1ca03ac0011246) (w 0x6442b40738032 0x1de1bf8de68033 0x9bc13982bd0085 0x402040438482)) (q (w 0x26442328fc48083 0x1e042cc8ac3192e 0x4008800900fb 0x2260048ab30cda) (w 0x403980190082 0x10623983528033 0x203440c8d8f1035 0x37240a6800e80e7)))))) (q (q (q (q (q (w 0x2502045c3dd058e 0x118436c85810582 0x8c4368c030002 0x22c0088019096e) (w 0x8e00c84b70046 0x21aa045c8b90031 0x251440740238046 0x18401140958032)) (q (w 0x6404584c1012a 0x429486d88117 0x2bac332886c812b 0x27609684f6812f) (w 0x25c011409f90e2 0x23ea04bc0190022 0x11bc04b84c100c2 0x18601180190d72))) (q (q (w 0x11c436822700e5 0x1b2401180190016 0x4600080610022 0x64023c00b013d) (w 0x22c0118011070e 0x8e00083428023 0x62008c01110ad 0x4008808900b6)) (q (w 0x66622839a8023 0x198202dc12f0f21 0x3c07f881114f2 0x35401882ef0dda) (w 0x15f41d1855d06de 0x18e46e785c30af2 0x430882110022 0x1ac454c84b28063)))) (q (q (q (w 0x7ac188832d14b2 0x2afc4b082f905ea 0x4e4282806b028e 0x441b686110422) (w 0x1c412940618002 0x4e40308073801e 0x184410880111136 0x16c40840618002)) (q (w 0x1844108801100c2 0x4435803110ee 0x13a411e82a48063 0x40358abf04e6) (w 0x9cc11f855c80b7 0x3c0398071125e 0x16e000889b00b6 0x21cc41381cf0651))) (q (q (w 0x215c1c3895f00c3 0x21dc33e801110d2 0x1c600080310422 0x264441f87770201) (w 0x1c400880898db6 0x22f2018c80f0062 0x21a2001c3870006 0x1c6008887713fe)) (q (w 0xe1c1168fc10fb9 0x25e00888688117 0xf0409a87510f49 0x196c2e6830918da) (w 0x245c62f89950682 0xa1204fc387045a 0x2d8c04f40a3999e 0x21c431c8d69014f))))) (q (q (q (q (w 0x21c2055c6391ad2 0x157405140a7814e 0x29c17e85a50cc6 0x1c431c80ab042e) (w 0x7ca038c0010022 0x28e000810b0d06 0xc443a807110ad 0x661c3801880e3)) (q (w 0x27cc5d58c510559 0x22443b40a789fa 0x28c3fc40898022 0x2244f480a38286) (w 0x25c030803100e2 0x203c038838712be 0x4404486db031e 0x1572018c85700e2))) (q (q (w 0x1cc2bc806b0fda 0x226c308868d1b9e 0x32a038c0010422 0xc601880930022) (w 0x2afc14982970095 0x297a025c0010422 0x276c42b40898ebe 0xfa018c0310157)) (q (w 0x324c2b4856d0a82 0x2a400b8d98807f 0x37b40b481250252 0x1144198401783aa) (w 0x2b61bb80388153 0x40088877210e 0x25a057c03110ae 0x2be43980af13fe)))) (q (q (q (w 0x2a205bc4bf1aa9 0x203a054c0010022 0x2ee063886b122a 0x2f608581db045d) (w 0x2bc1c3898d0175 0x19f205dc031012e 0x2a7205ec001017a 0xa14188832d01aa)) (q (w 0x2afc02582730576 0x2c44d807300d6 0x401886130422 0x2bc05d8a9b101e) (w 0x2f4413404b812e 0x73c01884bf027a 0x84430980a88177 0x2ec40740bd8002))) (q (q (w 0x25c43b80c710d6 0x157c255404b8096 0x16e443540bb8cda 0x1b6c05780310176) (w 0x215c40780970096 0x157c056871c8097 0x2f435f80010cda 0x263c05780310c26)) (q (w 0x215c02580af03aa 0x3b8422184e48063 0x1c440a871700ae 0x852025c0010062) (w 0x419640578002 0x2b6000848680e3 0xcaa057c00107fd 0x419740bb8002)))))))) (q (q (q (q (q (q (q (w 0x3060008330817b 0x41a062c0010231 0x408740c98002 0x33e000811a819b) (w 0xc42069c001061d 0x41b740d78002 0x376000820681b3 0xdda072c001042d)) (q (w 0x41ba40e98002 0x3be00084a681db 0x12b2078c0010951 0x426740f58002) (w 0x3ee00084d281f3 0x13aa07ec00109c5 0x429940ff8002 0x416000855c8203))) (q (q (w 0x1602083c0010ae5 0x43be41098002 0x43e000853a821b 0x1682088c0010599) (w 0x42d741138002 0x466000824a822f 0x176a08dc0010b95 0x42f4411f8002)) (q (w 0x49600085fc8243 0x1822094c0010c09 0x4306412f8002 0x4ce00086228263) (w 0x40ca09ac0010c79 0x433e41378002 0x4fe00086828273 0x19fa0a0c0010c55)))) (q (q (q (w 0x434941458002 0x536000869a8297 0xa820a7c0010845 0x44c2415b8002) (w 0x586000853882bf 0xa9a0b2c001044d 0x407b41698002 0x5c6000864c81ef)) (q (w 0x1b5a0bac0010da5 0x40b641798002 0x60600085e082db 0xc6a0b5c00102d5) (w 0x436c41838002 0x40e0008102830b 0x42a0c4c00108f5 0x4491410b8002))) (q (q (w 0x636000824e8317 0x6a20c7c0010d45 0x43fd41918002 0x65e00087bc8327) (w 0x22da0ccc0010421 0x4257419d8002 0x696000820e8347 0x822004c0010011)) (q (w 0x441641a78002 0x6ae00088b08353 0xdb20d7c0011135 0x413541b18002) (w 0x6de00085a48367 0x25320ddc0010ce9 0x409d41bd8002 0x6fe000829c8277))))) (q (q (q (q (w 0x1eca0abc00102ad 0x449041c18002 0x71600085088387 0x1bea0aec00102b9) (w 0x12c43940018002 0x12f402f404b90ee 0x21ac436805f8e2e 0x21dc0188097018e)) (q (w 0x65445441c9901e 0x206c44684bd0116 0xc402581c9112e 0x12e04b80c710ee) (w 0x2cd452c86b11645 0x1344b08011097a 0x6bc039806b04e6 0x2ca43da404d8332))) (q (q (w 0x1c443687c3009a 0x1ac55f82f501ae 0x440d881af00e6 0x18440cc85c50062) (w 0x13604b804b101e 0x21b2035c7190239 0x15ec12a40738062 0x245c32e865b132a)) (q (w 0x8b400286c9070e 0x23f44808874823b 0x134039811d0062 0x1a2a025c0970096) (w 0x1b2c2bd86a7060e 0x317c1c3899512ba 0x1362fc86c9045a 0x12e439804b101d)))) (q (q (q (w 0x198c38681051725 0x18e40db82fd0ca2 0xf439641958022 0x6c602f8876807b) (w 0x440c18f4502d1 0x6dc0d88818836f 0x18e438b886b00c6 0xd6a031c877018e)) (q (w 0x1cc03181b1870e 0x1d3a031c0970096 0x3fe41ef8507007a 0x18ec20a89f31f7e) (w 0x5a42bd8ae90c3e 0x441c38bab0ca2 0xb8c36481830b2a 0x16c37a80a8807b))) (q (q (w 0x16e0cc80b30c0e 0x50c2aa8dad02fd 0x14bc07481e9097a 0x24340a7817e8153) (w 0x12f42ca81430aaa 0x1444684bd0842 0x22a404b881b00e6 0x18c02588a50016)) (q (w 0x18c0d8887680c7 0x319c23a404b8096 0x49443b40638b8e 0x12c1c3806f00e6) (w 0x21a403287908167 0x2cc1c380310022 0x19624881990c22 0x574353806310d1)))))) (q (q (q (q (q (w 0x196c50e8341132a 0x442cc89170bf2 0x8b41c384910062 0x21da031c31d10ea) (w 0x18c1c38871032a 0xf4026887080c7 0x18c008859910d2 0x21d4025807300ca)) (q (w 0x67a01ec073063a 0xf4026c0730022 0x18c035887480c7 0x274435406580e6) (w 0x2c43883870096 0xf4031806510ea 0x12e25d88b8807b 0xf642b803d10e5))) (q (q (w 0x124440789070089 0xc401e866d10a6 0x16c407403190e2 0x21d2018c8770062) (w 0xc47a5881d122a 0xf2018c07310ee 0x1a2018c0310eee 0xe1c4fd8ffd0462)) (q (w 0x214c248803d0ca6 0x116438803d0cda 0x21d202dc08f0569 0x116039804b008a) (w 0x41414280d70179 0x1d043fc81e501e6 0x1cc01e8877041a 0xed4013802d14b2)))) (q (q (q (w 0x65c0cc85bd07f6 0x165430380310022 0x88c4ca4027808a 0x9fc0ad82b105fe) (w 0xfec01386db0c9e 0x181c52c85bd032e 0x440cc80450b2a 0x21d2013c03d0cda)) (q (w 0xf2016c80f02ca 0x134013c0270dca 0x2c7f3403190ea 0xf404b80eb0062) (w 0x3342084027804e 0x16c048403192c6 0x3c7c0c8800f02a6 0x204c4e880e90a5e))) (q (q (w 0xf60f285550212 0x10a013c02710ad 0x20440c080458c22 0x6ec0cc80111102) (w 0x25c2025c027037a 0x35406981630246 0x1360138009037a 0x66409981af001d)) (q (w 0x55c407805b804e 0x19a44364063804e 0x1a6435800500cb 0x2074454804500b5) (w 0x11601381bb0332 0x16c40d806b02a1 0x1a402286130086 0x442cc804b00c6))))) (q (q (q (q (w 0x9c00481bb0332 0x21444c4045809a 0x40c007404b911e 0x9c0de80d3023e) (w 0x136026806280b7 0x221a031c09701d6 0x6f406a8161153a 0x18c022804d004e)) (q (w 0x6f406a804b012e 0x11604b804d004e 0x134013800900d1 0xe44475404b812e) (w 0x1ed408f80f9031e 0x6f406980110e9a 0x9c02280970376 0x116025804d111e))) (q (q (w 0x16c435874d104d 0x25c02286130086 0x9c0dd8199009a 0x3bc07281ac8087) (w 0x9a022c1ab020a 0x9a01dc0430076 0x9c0aa880f008a 0x116c1d5404590ee)) (q (w 0x1ec4350872f09f6 0x16409b404b8f32 0x32fc532804b0ed2 0x25c021859905b6) (w 0xe0c65782230742 0x31c456180d306fe 0x17e40138009012e 0x241cd404b8086)))) (q (q (q (w 0x21b4022804b004e 0x21d4013816110e2 0x1ab4221841c808b 0x1c5c7118b651dc2) (w 0x7943fc404b8c72 0x12c0768bd903fe 0x10c0b082d105ca 0x21dc1d0802702aa)) (q (w 0x11443980270012 0xfc4f940458076 0x1f201fc6c909fa 0x12e02180270012) (w 0x18a40008c151029 0x3fd43f9803506fe 0x1e0402582e70c02 0x2404b8ac3192e))) (q (q (w 0xeaa01ac043004e 0x1cbc350845b0a0e 0x714763804d8f62 0x9c0b08599112a) (w 0x338c4d6405b8086 0x31c406e805b0916 0x1e0c3b48797006a 0x1e0464b8ac314ca)) (q (w 0x9c04b80090b32 0x3f0c73740358086 0x16e01380d30266 0x409d837f0bb2) (w 0xd601a880f004e 0x18043e285990099 0x1e5c06e804b05ce 0x31c453287830ed2))))))) (q (q (q (q (q (q (w 0xd43c08c971586 0x9c04b80090b32 0x20d201ac0450086 0xd443a40459652) (w 0x2bc1c78192806b 0x46c5ec404b804e 0x13601380111732 0x12c0268e410955)) (q (w 0x3c40b8810704a2 0x10c0b08155015e 0x2e62025c027006a 0x41c5ec82510236) (w 0x55407880af02e2 0x9c02181610022 0x16c2bb87428023 0x34c09989790356))) (q (q (w 0x1b0c008802702c2 0x3402584bb1616 0x21ac0218027006a 0x1a7c29f87668023) (w 0x22ec40e40358a8a 0x10c01381611032 0x3c408580448097 0x19a4436800512f2)) (q (w 0x9c09980c70012 0x11600880970096 0x1c3c0803f0389 0x10c01380090b32) (w 0x1e0088097018e 0x11400380891131 0x21d2003c011012e 0x25c0088007000a)))) (q (q (q (w 0x35ac38c8064800f 0x25c01380070012 0x1e01d88730022 0x12e40a18e310371) (w 0x1c230818b01fa 0x249a013c80f0023 0x42408581db034a 0x21a201dc1430272)) (q (w 0x21ba013c86b004e 0x2ac013403f800e 0x464007402790da 0x57c0784043829a) (w 0x1d4407404582ae 0x12c08880448097 0x116434800702aa 0x12e06781a500e1))) (q (q (w 0x2c8400780c901e1 0x9a026c1570096 0x4140214027808a 0x2f641a7823b0482) (w 0x21aa021c0d3037e 0x34c0264027804e 0x9e013886c808b 0xe2026c9790085)) (q (w 0x9c4ff88770076 0x16e42b8039901e 0x21da031c09f0361 0x208441389e90146) (w 0x20c0c8827880cb 0x77421783df12ce 0x1fbc40c80e913a2 0x21dc032881b0032))))) (q (q (q (q (w 0x11bc4f4809f00c6 0x215c003805b004e 0x643ec80388033 0x664368857000e) (w 0x29c43b803b00c1 0x3fd41c3895f0cda 0x203c01383870032 0x21b200cc86d10ae)) (q (w 0xfe200cc0190156 0x42c09c819d034e 0x21d2013c00701d2 0x5544b840198032) (w 0x1c1a01cc00901a6 0x124140816f08ce 0x3c10f84b10966 0x414066817901de))) (q (q (w 0x6ac0b8813b01e2 0x2b45ec403b800e 0x554084834b001e 0x62024c15701a6) (w 0x3d400740198072 0x306423b4039827e 0x28840b1845b017e 0x98c12f80590f62)) (q (w 0x6600c886a80b7 0x18600781a50181 0x182031c14d02be 0xc0c4654061831e) (w 0x19600c86150d86 0x16a2034cbd9015d 0x2b64413406b8476 0x232c27e81a080e3)))) (q (q (q (w 0x1c743608877007e 0x196436801900ca 0x51400f8c4512c9 0x21ac022801910d6) (w 0x42c0d1407380ca 0x1e7c3794075897e 0x257c27d80e10f1a 0x2b4203ec38703aa)) (q (w 0x23c64d82b5078e 0x15a429e815303ba 0x21a43fc881300fa 0x12541118ef503aa) (w 0xe1c43985ef0ca6 0x4fc0308075101e 0x1cc01f804901d2 0x64032886b129e))) (q (q (w 0x21c4435804910ae 0x17aa030c0190016 0x385a03ac5ef028e 0xe1c03a800f019a) (w 0x6cc09e84bf007e 0x1d600c886b130e 0x215c0df8bd90001 0x253c439880f00ea)) (q (w 0x21c400c806510d6 0x5a03ac0190016 0x1a200bc3871dea 0x215c034c1bf02aa) (w 0x2a0c413801700fb 0x253c439815910d2 0x194435807300ea 0x5e43680610032)))))) (q (q (q (q (q (w 0x118425b80c50371 0x66c0a54061800e 0xa444078acb02fa 0x3140c280610222) (w 0x6425b8461002e 0x7c0284061800e 0x1844138111101e 0x7e00380170032)) (q (w 0x12dc06981c11235 0x1860a480f080a3 0x44440783810605 0x6400b887310d2) (w 0x2da00fc007003e 0x942032c10b03b6 0x5c407881071732 0x7c436407382aa))) (q (q (w 0x1d60aa8170803f 0x1c40b87571031 0x5c00580650107 0x27ea042c01f0032) (w 0x45c0b8837f0446 0x21dc07a80391642 0x206440685f30442 0x2c0428065102e)) (q (w 0x1c00f80170032 0x19600380170222 0x20c042c617130d 0x20e003866d0016) (w 0x7c336800b0109 0x2160038019002e 0x2034006805100e5 0x20c032800b010a)))) (q (q (q (w 0x44400c8017003e 0x21ac4368007002e 0x2e200bc099001b 0x660068545070e) (w 0x2bb200fcaeb0019 0x3443f83870c16 0x31c43b8019002e 0x26c44544017801a)) (q (w 0x7c0068877002e 0x21dc2488014802f 0x21940e1804c802b 0x31c00a881d1106) (w 0x6600b800d10ee 0x40344fb87b70881 0xe0c32d862f0ace 0x1b242a288bd167e))) (q (q (w 0x5cc42b404d807e 0x28f4080834880a3 0x144412883101a6 0x151456c86db0316) (w 0x15143f8887e80a3 0x215c2a2800909aa 0x64026880f00a2 0x317200cc017001a)) (q (w 0xd629f80351e1a 0xf32026c2410669 0x15ac0268039006a 0x2f6401788231e46) (w 0x30c0df85f103aa 0x1514248801310ee 0x13540334013800e 0x12440e98013005f))))) (q (q (q (q (w 0x41403140138a8a 0x23201ac23b0482 0x35d400684910086 0x124404680d30096) (w 0x4c4568865001a 0x4e0068019002e 0x15ac14d84f118b9 0x7542b38c931d52)) (q (w 0x64364800d0a8a 0x23ec36240138026 0x3ac43b88730d72 0x14c00684910026) (w 0x660e181a8802f 0x34c01a81bf1269 0x37c4558863006b 0x220200bc013002e))) (q (q (w 0x3ac00b8877129e 0x4e009800d0922 0x16e44344017803e 0x1ac42b4039801a) (w 0x34c42b40438226 0x342a280710086 0x15a2021c0170026 0x13f42a288570012)) (q (w 0x10c006804b90d2 0x123a009c013002e 0x26443b40179796 0x340658043801a) (w 0x1f3c3c08514809b 0x1462a286c90ace 0x2bac028800910ad 0x1360268013001a)))) (q (q (q (w 0x21dc4398237101d 0x1bdc0c64051809a 0x3ec07f80bb043e 0x14e00386c101a6) (w 0x4c4031c761104d 0x14443b88730e26 0x1460268013001a 0x5b46998ab5002d)) (q (w 0x43c42b80d30012 0x203c00384c50316 0x1340068545003e 0x1514038401780a2) (w 0xb141f287f8809b 0x19c41bf83490576 0x87c1cd802b004a 0x314090811301fe))) (q (q (w 0x75404980d3009a 0x144009800d002e 0xcc4344013800e 0x2192009c013001a) (w 0x1ca47e3401783a6 0x342a281d51f36 0x3fd4013402b8026 0xac00d809b079a)) (q (w 0x10c4418877070e 0x4c336871f0922 0xba00dc00d018e 0x2454d8491081a) (w 0x6c00b80431106 0x342a28491018e 0x6e00f80178026 0x20bc0898ced1139))))))))) (q (q (q (q (q (q (w 0x217c56c80d3081a 0x312400385451142 0x5c009800d0036 0x217c00489ac8037) (w 0x1c575854510fa 0x3400b801b1892 0x6243fc40178026 0x23ec64f880f0316)) (q (w 0x11bc35c800d0a8a 0x6e01580170026 0x203c47d801910ad 0x205a00cc46f0d72) (w 0x215a00fc007052a 0x3622013c18b00a6 0x14c0af8b370446 0x9c406881901a6))) (q (q (w 0x19b400c801f0016 0x11bc35c887711f6 0x21dc01a88568033 0x21dc0a280630036) (w 0x4c006801b0032 0x151468f4019802e 0x5c00c800b10e2 0x32009c00d0026)) (q (w 0xe200bc0130196 0x4c006804b0026 0x2c02006c86d002e 0x7ec65386a908ba) (w 0xf0a009c72f021a 0x49c22f8ed306ce 0x17c0064017810e 0x6e05a81768033)))) (q (q (q (w 0x21aa00fc5f1006d 0x1aca008c80f0022 0x50c097817b169a 0x34013c4bd03c6) (w 0xc2017c80f0057 0x20cc0e688030aaa 0x22c02f88a50152 0xc61c3800d097a)) (q (w 0x203a019c52f0101 0x21ac43b802f0062 0x33420087468063 0xec0b88bf7020a) (w 0x6ac030813b02f2 0x6443181350292 0xbc407800d097a 0x6643b886b0062))) (q (q (w 0xd6a015c02b10d5 0xe00c83870006 0xd6c29e85c51225 0x6ac1a6837f117a) (w 0x12f406981490002 0x12f40018857001a 0xe0158019001a 0x64006811d1075)) (q (w 0x4400188790056 0xe6c1bf81408033 0x64015c8430012 0x44006855f0006) (w 0xb40064003901e 0x209a001c0030023 0x341b488770066 0x413c1ed40198006))))) (q (q (q (q (w 0xfc006855f1182 0x379c03d402d870e 0xe1c00c802d10d2 0x66001800d0abe) (w 0x21da014c02910b1 0x21a2016c01900fa 0x21dc014802f8b82 0x2ff442880788053)) (q (w 0x426c0b1821d0ff2 0xcc63881591506 0xa442b80090aaa 0x3401688770e2e) (w 0x20a2014c0190006 0x55402480af00ee 0x209a016c857008a 0xb407388570092))) (q (q (w 0xb600180190052 0x173c15b84f50d41 0xbc42b40319182 0x15c052402f801a) (w 0x3ba4112800f01f2 0x21c43fc8109046a 0xb947e2861f104e 0x32bc111805b05a2)) (q (w 0xc40aa835b06fe 0x2b0c638878314ca 0x215c0698009192e 0x3254016802f01ce) (w 0x6401f8003001a 0x1d2001c0290d92 0x17fc42b8187147a 0x1c01f80190006)))) (q (q (q (w 0x14bc0948a968007 0xc43540198e2e 0x15416882748007 0x48c0048167073e) (w 0x28f41a4837f069a 0xc439402981a6 0x21d425d86648007 0x21cc4358003001a)) (q (w 0x130c0c5801a8007 0x34002886903c6 0x6e43a8003101e 0x1744033860b0141) (w 0xe1c46b83411f3e 0xb624881d3025a 0x4b41c384d70369 0x215c017c03f0006))) (q (q (w 0x38c02782ea8063 0x36c3bd87830f0e 0xc1cd83a10706 0x208c2e78591007e) (w 0xce01f85f10012 0x1c5c07489490031 0xcc00e81df10ee 0x1244016802900ce)) (q (w 0x1aa200cc003001a 0x299422e8337021a 0x25741de874f1e36 0x32540178591003e) (w 0xfc0018c970d92 0xc4004802910e2 0x6643a801b0032 0x1b200dc0150005)))))) (q (q (q (q (q (w 0x76001803f0bfe 0x354c0bb816b12b5 0x130c0c581e302fa 0xa6006880f000e) (w 0xa4408801d0055 0x3400284910abe 0x7600180190036 0xef478d83370025)) (q (w 0xfc2ff8591003e 0x1e0c53280030d92 0x7e04380408027 0x5c510805d1089) (w 0x10645328e390f4a 0x325c00f8013010e 0x1400480871586 0x17fc3648c95001a))) (q (q (w 0x215c0178003007e 0x6400d801d005e 0x49c03f400590ea 0x1643d840138256) (w 0x4034009816702c6 0xc06386c9192a 0x8c0064013807e 0x1c640584017800a)) (q (w 0x1200cc00d000a 0xe1c0018019008e 0x23fa001c857002e 0x5e35c800d0abe) (w 0x6400480130735 0x21a438c86c1002e 0xc002800d11ba 0x16279800390e6)))) (q (q (q (w 0x3dc05e80d901a1 0x347435a8021004a 0x34bc066841102f6 0x21c421089630796) (w 0x50c3ce8c0f000a 0xc0f184bd004e 0x203c003800d0aaa 0x1642b887710d6)) (q (w 0x22f44c881c70735 0x12f41c38013801a 0x19b436d871b001a 0x5e002886b0006) (w 0x5c00ccc49102d 0x1c001800510ae 0x2fdc2008b34800b 0x3340bc800f1cde))) (q (q (w 0x18409d8171020a 0x3425e81490356 0x3e407800510d6 0x12f4000837f0025) (w 0x21dc4358019001a 0x19b4002800f0e36 0xa000c0070006 0x185c01340059892)) (q (w 0x2c001866d130e 0x1c006800110d6 0xf40374001901e 0x1d041c3800d0ff2) (w 0x215c00088770006 0x3c3728002801f 0x1ddc001400f90ae 0x27f47e24013801e))))) (q (q (q (q (w 0x4c00380030cda 0x1a443b400f801e 0x3c00480031536 0x39c024882e8027) (w 0x3124003804510fa 0x4c00780010006 0x3c00480031536 0xe1c7be80028003)) (q (w 0x6000886a8013 0x1c4378005002a 0x3485b8874801f 0x3c0084013801e) (w 0x5600788748023 0x1b0c0f885ed0b61 0x25424781750746 0x13040018529018a))) (q (q (w 0x241864017801a 0x3df2004c877070e 0x2cdc3958c3903b2 0x2c00b800910c2) (w 0x4c43b8011002a 0x2601f80010006 0x51443281151325 0xb9c006800f216e)) (q (w 0x440ac80030012 0xfc00288768013 0x32c00040058012 0xc624803e8013) (w 0x32002c0050012 0x600a80010456 0x2c9c111899b0691 0x1406986530bde)))) (w 0x1c43780010006 0xa800b10e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z903,(R u101 Z1940 101),Z2665⟩,⟨⟨Z287,Z4120,Z287,Z287⟩,(R u85 Z1062 85),Z2156,Z2893⟩,⟨Z489,(R u57 Z1239 57),Z2343,(R Z3209 u122 122)⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1554 32),Z2480,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R u101 Z1987 101),Z2764⟩,⟨⟨Z371,Z4145,Z371,Z371⟩,(R u85 Z1111 85),Z2198,(R u57 Z2925 57)⟩,⟨Z510,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2362,Z3317⟩,⟨Z719,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2551,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R Z2034 u36 36),Z2794⟩,⟨(R u1 Z421 1),(R u85 Z1159 85),Z2261,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u79 Z544 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3415⟩,⟨(R u79 Z775 79),(R (R Z1787 u33 33) u36 36),(R Z2592 u122 122),Z3745⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4058,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1013 u28 28) u148 148),(R u121 Z2093 121),Z2838⟩,⟨Z469,(R u32 Z1196 32),(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z586 u28 28) u140 140),(R u85 Z1484 85),Z2437,Z3472⟩,⟨(R u79 Z808 79),Z1905,Z2639,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u37 Z1959 37),Z2678⟩,⟨⟨Z293,Z4125,Z293,Z293⟩,(R u21 Z1077 21),(R Z2166 u122 122),Z2897⟩,⟨Z496,(R u57 Z1251 57),Z2347,(R u63 Z3231 63)⟩,⟨(R u79 Z648 79),(R u63 (R u32 Z1562 32) 63),Z2485,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3950,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 Z1997 101),Z2768⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,(R u21 Z1130 21),Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z520,(R (R Z1336 u92 92) u122 122),Z2368,Z3321⟩,⟨Z723,(R (R Z1734 u33 33) u36 36),(R (R Z2562 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,Z2051,Z2798⟩,⟨(R u65 Z441 65),(R u85 Z1169 85),(R Z2270 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z548,(R (R Z1389 u92 92) u123 123),(R u63 Z2394 63),Z3424⟩,⟨(R u32 Z789 32),Z1810,Z2601,Z3752⟩⟩,⟨⟨⟨Z173,(R (R Z4103 u36 36) u100 100),Z173,Z173⟩,Z1025,(R u121 Z2106 121),(R (R Z2856 u117 117) u127 127)⟩,⟨Z473,(R u32 Z1202 32),(R u101 Z2322 101),Z3186⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨Z816,(R u37 Z1910 37),(R Z2645 u123 123),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,Z924,(R u37 Z1970 37),Z2686⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u85 Z1103 85),Z2170,Z2906⟩,⟨Z500,(R u121 Z1268 121),Z2352,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z684,(R u79 Z1596 79),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,Z2011,(R Z2774 u53 53)⟩,⟨Z403,(R u21 Z1141 21),(R Z2221 u123 123),(R u121 Z2942 121)⟩,⟨Z532,(R (R Z1340 u92 92) u122 122),Z2372,Z3326⟩,⟨(R u79 Z760 79),Z1757,(R (R Z2567 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z985 u81 81),(R Z2058 u100 100),Z2806⟩,⟨(R u65 Z450 65),Z1182,(R Z2275 u100 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z555 79),(R Z1393 u123 123),(R u79 Z2412 79),Z3430⟩,⟨(R u32 Z794 32),(R u37 Z1873 37),Z2613,Z3757⟩⟩,⟨⟨⟨Z181,(R (R Z4107 u36 36) u100 100),Z181,Z181⟩,Z1038,Z2135,Z2869⟩,⟨Z477,Z1218,Z2332,Z3193⟩,⟨Z606,Z1536,Z2465,Z3498⟩,⟨Z883,(R u101 Z1932 101),Z2649,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,Z928,(R u37 Z1974 37),(R Z2697 u100 100)⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2910⟩,⟨Z504,(R Z1282 u81 81),Z2356,Z3307⟩,⟨Z709,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2541,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z962 u17 17),Z2026,Z2790⟩,⟨(R u1 Z408 1),(R Z1154 u151 151),Z2253,Z3052⟩,⟨(R u79 Z539 79),Z1358,Z2377,Z3352⟩,⟨(R u79 Z770 79),(R (R Z1762 u97 97) u100 100),Z2586,Z3694⟩⟩,⟨⟨⟨Z149,Z4054,Z149,Z149⟩,Z992,(R u57 Z2070 57),(R u63 Z2815 63)⟩,⟨Z462,(R u32 Z1191 32),(R u37 Z2287 37),(R (R Z3155 u117 117) u127 127)⟩,⟨Z565,(R (R Z1470 u30 30) u157 157),(R u79 Z2421 79),Z3449⟩,⟨(R Z799 u15 15),(R u101 Z1889 101),(R (R Z2619 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4114,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1044 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨Z481,Z1227,Z2339,Z3204⟩,⟨(R Z615 u92 92),Z1546,Z2472,Z3506⟩,⟨Z898,(R u101 Z1936 101),Z2656,(R (R Z3906 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z904 u17 17),(R u101 Z1941 101),Z2674⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,(R u85 Z1066 85),Z2158,Z2894⟩,⟨Z491,(R u57 Z1242 57),Z2344,(R Z3210 u122 122)⟩,⟨(R (R Z642 u5 5) u15 15),(R u63 (R u32 Z1557 32) 63),Z2482,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R u101 Z1988 101),Z2765⟩,⟨⟨(R Z376 u136 136),Z4146,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1112 85),Z2200,(R u57 Z2926 57)⟩,⟨Z512,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2365,Z3318⟩,⟨Z720,Z1712,Z2553,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,Z2045,Z2795⟩,⟨(R Z429 u137 137),(R u85 Z1166 85),Z2262,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u79 Z545 79),Z1378,Z2387,Z3417⟩,⟨(R u79 Z776 79),(R (R Z1788 u33 33) u36 36),(R Z2593 u122 122),Z3746⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4061,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1014 u28 28) u148 148),(R u121 Z2096 121),Z2839⟩,⟨Z470,(R u32 Z1197 32),(R u101 Z2316 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2439,Z3475⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),(R Z2641 u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R u37 Z1960 37),Z2680⟩,⟨⟨(R Z296 u69 69),Z4126,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1080 21),(R Z2167 u122 122),Z2898⟩,⟨Z497,(R u57 Z1254 57),Z2348,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z651,(R u63 Z1566 63),Z2486,Z3557⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R u101 Z1998 101),Z2769⟩,⟨⟨Z400,Z4163,Z400,Z400⟩,(R u21 Z1131 21),(R Z2217 u123 123),(R u121 Z2939 121)⟩,⟨Z521,(R (R Z1337 u92 92) u122 122),Z2369,Z3322⟩,⟨(R u79 Z751 79),(R (R Z1735 u33 33) u36 36),(R (R Z2563 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,Z2052,Z2799⟩,⟨(R u65 Z446 65),(R u85 Z1170 85),(R Z2271 u100 100),(R u57 Z3111 57)⟩,⟨(R u79 Z550 79),(R (R Z1390 u92 92) u123 123),(R u63 Z2399 63),Z3425⟩,⟨Z790,Z1811,Z2604,Z3753⟩⟩,⟨⟨⟨Z175,(R (R Z4104 u36 36) u100 100),Z175,Z175⟩,Z1031,(R u121 Z2109 121),(R (R Z2858 u117 117) u127 127)⟩,⟨Z474,Z1205,Z2325,Z3187⟩,⟨Z596,Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3493⟩,⟨Z818,(R u37 Z1911 37),(R Z2646 u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R u37 Z1971 37),Z2688⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1104 85),Z2181,Z2907⟩,⟨Z501,(R u121 Z1271 121),Z2353,Z3301⟩,⟨Z703,(R (R Z1601 u96 96) u127 127),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3957,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,Z2019,(R Z2776 u53 53)⟩,⟨Z404,(R u21 Z1142 21),(R Z2222 u123 123),(R u121 Z2943 121)⟩,⟨(R Z533 u15 15),Z1341,Z2373,Z3327⟩,⟨(R u79 Z761 79),Z1758,Z2579,Z3689⟩⟩,⟨⟨⟨Z139,Z4043,Z139,Z139⟩,(R Z988 u81 81),(R Z2060 u100 100),(R u63 Z2811 63)⟩,⟨Z455,(R u32 Z1187 32),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R u79 Z556 79),(R u21 Z1458 21),Z2413,Z3443⟩,⟨Z795,(R u37 Z1875 37),(R (R Z2615 u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨Z184,(R (R Z4110 u36 36) u100 100),Z184,Z184⟩,(R Z1039 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨Z478,Z1220,Z2333,Z3198⟩,⟨(R Z612 u92 92),Z1543,Z2467,Z3500⟩,⟨Z894,(R u101 Z1933 101),Z2651,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3936,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,(R Z1983 u167 167),(R Z2698 u100 100)⟩,⟨⟨(R u79 Z346 79),Z4139,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2911⟩,⟨Z505,Z1288,Z2358,(R (R Z3312 u96 96) u127 127)⟩,⟨Z713,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2544,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4018,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,Z2027,Z2791⟩,⟨(R u1 Z414 1),(R u85 Z1156 85),Z2255,Z3095⟩,⟨Z541,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2378,Z3357⟩,⟨(R u79 Z771 79),Z1765,(R Z2588 u122 122),Z3696⟩⟩,⟨⟨⟨Z152,Z4055,Z152,Z152⟩,Z993,(R u57 Z2074 57),(R u63 Z2823 63)⟩,⟨Z463,(R u32 Z1193 32),(R u37 Z2290 37),Z3158⟩,⟨Z566,(R u85 Z1475 85),(R u79 Z2426 79),Z3469⟩,⟨(R u79 Z804 79),(R u101 Z1891 101),Z2627,Z3816⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4115,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1046 21),Z2145,Z2887⟩,⟨Z484,(R Z1229 u96 96),Z2340,(R Z3205 u122 122)⟩,⟨(R Z616 u92 92),(R Z1547 u96 96),Z2473,Z3517⟩,⟨Z899,(R u101 Z1937 101),Z2658,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z906 u17 17),Z1957,Z2675⟩,⟨⟨Z289,Z4122,Z289,Z289⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2161,Z2895⟩,⟨Z492,(R u57 Z1245 57),Z2345,(R u63 Z3226 63)⟩,⟨(R u79 Z645 79),(R u32 Z1558 32),Z2483,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R u101 Z1995 101),Z2766⟩,⟨⟨Z384,Z4150,Z384,Z384⟩,Z1128,Z2201,(R u57 Z2927 57)⟩,⟨Z515,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2366,Z3319⟩,⟨Z721,Z1729,Z2557,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z2046,Z2796⟩,⟨(R u65 Z434 65),(R u85 Z1167 85),Z2265,(R (R Z3104 u92 92) u122 122)⟩,⟨Z546,Z1381,(R u63 Z2388 63),Z3418⟩,⟨Z777,Z1808,Z2594,Z3747⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4062,(R Z165 u36 36),(R Z165 u36 36)⟩,(R (R Z1015 u28 28) u148 148),(R u121 Z2100 121),Z2842⟩,⟨Z471,(R u32 Z1199 32),(R u101 Z2317 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2444,Z3488⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R Z2642 u123 123),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u37 Z1961 37),Z2682⟩,⟨⟨(R Z298 u69 69),Z4129,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R Z2168 u122 122),Z2900⟩,⟨Z498,(R Z1256 u17 17),Z2349,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z669 u69 69),(R u63 Z1571 63),Z2487,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u101 Z2000 101),Z2770⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,(R u21 Z1133 21),(R Z2219 u123 123),(R u121 Z2940 121)⟩,⟨Z522,(R (R Z1338 u92 92) u122 122),Z2370,Z3323⟩,⟨(R u79 Z753 79),Z1755,(R (R Z2565 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4038 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,Z2053,(R Z2802 u117 117)⟩,⟨(R u65 Z447 65),(R u85 Z1171 85),(R Z2273 u100 100),(R u57 Z3112 57)⟩,⟨(R u79 Z551 79),(R (R Z1391 u92 92) u123 123),(R Z2404 u15 15),Z3427⟩,⟨(R u32 Z791 32),(R (R Z1813 u97 97) u100 100),Z2606,Z3755⟩⟩,⟨⟨⟨Z178,(R (R Z4105 u36 36) u100 100),Z178,Z178⟩,(R Z1036 u92 92),(R Z2112 u97 97),Z2859⟩,⟨Z475,Z1214,Z2329,Z3188⟩,⟨Z600,Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨Z821,(R u37 Z1913 37),Z2647,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u37 Z1972 37),Z2691⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1105 85),Z2185,Z2908⟩,⟨Z502,(R u121 Z1274 121),Z2354,Z3302⟩,⟨Z705,(R u32 Z1614 32),(R u121 Z2516 121),Z3633⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R Z957 u17 17),Z2020,(R Z2777 u53 53)⟩,⟨Z405,(R u21 Z1143 21),Z2250,(R u121 Z2944 121)⟩,⟨(R Z534 u15 15),Z1352,Z2374,Z3328⟩,⟨(R u79 Z763 79),(R (R Z1760 u97 97) u100 100),Z2580,Z3690⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z989,Z2064,Z2812⟩,⟨Z459,Z1188,(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨(R u79 Z557 79),(R u21 Z1461 21),(R u79 Z2415 79),Z3445⟩,⟨(R u32 Z796 32),(R u37 Z1879 37),(R (R Z2616 u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4111 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1040 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨Z479,Z1221,Z2335,Z3199⟩,⟨Z613,Z1544,Z2468,Z3501⟩,⟨Z896,(R u101 Z1934 101),Z2652,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3937,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),(R u101 Z1985 101),(R Z2699 u100 100)⟩,⟨⟨(R Z349 u69 69),Z4141,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨Z506,Z1296,Z2359,(R (R Z3314 u96 96) u127 127)⟩,⟨Z715,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2547,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4022 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,Z2031,Z2792⟩,⟨(R u1 Z417 1),(R u85 Z1157 85),Z2256,(R (R Z3099 u122 122) u123 123)⟩,⟨Z542,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3359⟩,⟨(R u79 Z772 79),Z1782,(R Z2589 u122 122),Z3742⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,Z1001,(R u57 Z2076 57),(R u63 Z2824 63)⟩,⟨Z465,Z1194,(R Z2299 u173 173),Z3166⟩,⟨Z567,(R u85 Z1481 85),(R Z2429 u127 127),Z3470⟩,⟨(R u79 Z805 79),(R u101 Z1895 101),Z2630,Z3817⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2152,Z2888⟩,⟨Z486,(R Z1230 u96 96),Z2341,(R Z3206 u122 122)⟩,⟨(R Z617 u92 92),(R Z1550 u96 96),Z2474,Z3519⟩,⟨Z900,(R u101 Z1938 101),Z2660,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3918,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z908 u17 17),Z1958,Z2677⟩,⟨⟨Z290,Z4124,Z290,Z290⟩,Z1076,(R Z2164 u122 122),Z2896⟩,⟨Z495,(R u57 Z1248 57),Z2346,(R u63 Z3227 63)⟩,⟨(R u79 Z647 79),(R u63 (R u32 Z1560 32) 63),Z2484,Z3546⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3949 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z942,(R u101 Z1996 101),Z2767⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,Z1129,Z2205,(R u57 Z2928 57)⟩,⟨Z516,Z1331,Z2367,Z3320⟩,⟨Z722,Z1732,Z2560,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,Z2047,Z2797⟩,⟨(R u65 Z437 65),(R u85 Z1168 85),Z2268,Z3105⟩,⟨Z547,Z1384,(R u63 Z2390 63),Z3420⟩,⟨Z788,Z1809,Z2600,Z3749⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,Z1018,(R u121 Z2102 121),Z2851⟩,⟨Z472,(R u32 Z1200 32),(R u101 Z2320 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3489⟩,⟨Z814,(R u37 Z1908 37),(R Z2644 u123 123),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3928 u36 36) u100 100),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z923,(R u37 Z1969 37),Z2684⟩,⟨⟨(R u79 Z331 79),Z4130,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1102 u30 30) u150 150),(R Z2169 u122 122),Z2901⟩,⟨Z499,(R u121 Z1265 121),Z2351,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z671,(R u79 Z1591 79),Z2488,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z2009,Z2771⟩,⟨Z402,(R u21 Z1140 21),(R Z2220 u123 123),(R u121 Z2941 121)⟩,⟨Z528,(R Z1339 u122 122),Z2371,Z3325⟩,⟨(R u79 Z757 79),Z1756,(R (R Z2566 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z983 u81 81),Z2057,(R Z2803 u117 117)⟩,⟨(R u65 Z449 65),Z1180,(R Z2274 u100 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z554,(R (R Z1392 u92 92) u123 123),Z2409,Z3428⟩,⟨(R u32 Z793 32),(R (R Z1814 u97 97) u100 100),Z2610,Z3756⟩⟩,⟨⟨⟨Z179,(R (R Z4106 u36 36) u100 100),Z179,Z179⟩,(R Z1037 u92 92),Z2117,Z2863⟩,⟨Z476,Z1215,Z2330,Z3192⟩,⟨Z604,Z1533,Z2462,Z3496⟩,⟨(R Z829 u96 96),(R u37 Z1914 37),Z2648,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3932,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u37 Z1973 37),(R Z2696 u100 100)⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1106 85),Z2188,Z2909⟩,⟨Z503,(R u121 Z1277 121),Z2355,Z3304⟩,⟨Z707,(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3959,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z959 u17 17),Z2025,(R Z2778 u53 53)⟩,⟨Z406,(R u21 Z1144 21),Z2252,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z538 u15 15),Z1355,Z2375,Z3351⟩,⟨(R u79 Z766 79),(R (R Z1761 u97 97) u100 100),Z2583,Z3692⟩⟩,⟨⟨⟨Z146,(R (R Z4053 u36 36) u100 100),Z146,Z146⟩,Z990,(R u57 Z2067 57),(R u63 Z2814 63)⟩,⟨Z460,Z1189,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨Z558,(R u21 Z1462 21),(R u79 Z2417 79),Z3447⟩,⟨(R u32 Z797 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2618 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4112 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1041 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨Z480,Z1224,Z2336,Z3200⟩,⟨(R Z614 u92 92),Z1545,Z2471,Z3505⟩,⟨Z897,(R u101 Z1935 101),Z2654,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),(R u101 Z1986 101),Z2753⟩,⟨⟨Z370,Z4144,Z370,Z370⟩,(R u85 Z1110 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨Z507,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2361,(R (R Z3315 u96 96) u127 127)⟩,⟨Z718,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2548,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,(R Z2033 u36 36),Z2793⟩,⟨(R u1 Z420 1),(R u85 Z1158 85),Z2259,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u79 Z543 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3412⟩,⟨(R u79 Z773 79),Z1785,(R Z2591 u122 122),Z3743⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R (R Z1011 u28 28) u148 148),(R u57 Z2080 57),(R Z2829 u53 53)⟩,⟨Z466,Z1195,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z576,(R u85 Z1482 85),Z2435,Z3471⟩,⟨(R u79 Z807 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2636,Z3820⟩⟩,⟨⟨⟨Z285,Z4117,Z285,Z285⟩,(R u85 Z1060 85),Z2154,Z2889⟩,⟨Z488,Z1235,Z2342,(R Z3207 u122 122)⟩,⟨(R (R Z639 u5 5) u15 15),Z1553,Z2477,Z3521⟩,⟨Z901,(R u101 Z1939 101),Z2662,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
