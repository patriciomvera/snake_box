import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2752941 : Store4 := (node (node (node (node (node (lf 57349) (lf 136901614297269) (lf 130307766132933) (lf 3260747)) (node (lf 10182981046450943836164) (lf 127008023109831) (lf 1974385) (lf 3482023)) (node (lf 125905692598437) (lf 132506252353741) (lf 69827243532351) (lf 125356405981236)) (node (lf 3288719399) (lf 139103322218715) (lf 3326245) (lf 3288719399))) (node (node (lf 13221666949) (lf 139100905971869) (lf 132506789404901) (lf 3473751)) (node (lf 14429642887) (lf 1695949) (lf 9445818463007429755056) (lf 3342715)) (node (lf 56628540137479) (lf 1531274456545656852) (lf 1157564759124410592) (lf 126458065109076)) (node (lf 3288703017) (lf 1826911) (lf 3260715) (lf 3288703017))) (node (node (lf 92918464454791) (lf 17114325167) (lf 68726792429613) (lf 3514795)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 1892535) (lf 138548129792016)) (node (lf 1333088032240467976) (lf 123709622509781) (lf 3547567) (lf 138553766936676)) (node (lf 3959857203) (lf 140202833862863) (lf 3359031) (lf 3959857203))) (node (node (lf 7674638256168252833928) (lf 11953940565911115702276) (lf 62129856897071) (lf 3539303)) (node (lf 15100813469) (lf 1712209) (lf 8255135803) (lf 100066027552796)) (node (lf 1417261) (lf 68725718605853) (lf 3162395) (lf 1417261)) (node (lf 103366442524820) (lf 141302345441489) (lf 3522881) (lf 103366442524820)))) (node (node (node (lf 1106053) (lf 4228341811) (lf 127558718357668) (lf 3178833)) (node (lf 99516339626117) (lf 4765294601) (lf 62129722499121) (lf 3391859)) (node (lf 99517413499013) (lf 1080987069898670284) (lf 1720444884831944766) (lf 138550545711156)) (node (lf 3154436111) (lf 139103053766813) (lf 3260711) (lf 3154436111))) (node (node (lf 4764803079) (lf 1564735) (lf 132506789388457) (lf 3244381)) (node (lf 1270064576834265106) (lf 1679437) (lf 811091) (lf 3441021)) (node (lf 100617059377319) (lf 120960776315028) (lf 3195139) (lf 125358687682646)) (node (lf 3288670225) (lf 69825498701911) (lf 3522863) (lf 3288670225))) (node (node (lf 112710479126669) (lf 175926021586976) (lf 139104396091621) (lf 3342691)) (node (lf 10805797007) (lf 6376005711) (lf 3080313) (lf 1490998)) (node (lf 101716168319113) (lf 1794139) (lf 3490067) (lf 138553901154406)) (node (lf 3959840787) (lf 17114587355) (lf 3506487) (lf 3959840787))) (node (node (lf 3422740499) (lf 116561924366468) (lf 69826438291503) (lf 3309933)) (node (lf 29140078370853) (lf 6510223437) (lf 1711436586065690716) (lf 131951865233436)) (node (lf 7315234853) (lf 68725987057741) (lf 3522845) (lf 7315234853)) (node (lf 1499191) (lf 9445746397716005126304) (lf 3293509) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 12819341499) (lf 61029808365607) (lf 3391829)) (node (lf 1237015) (lf 1477224662940811272) (lf 1657386792527724592) (lf 3424633)) (node (lf 1368103) (lf 5704933395) (lf 141304359002361) (lf 123157516910646)) (node (lf 91277957943850287122137102) (lf 139103322218701) (lf 3408169) (lf 91277957943850287122137102))) (node (node (lf 11208302727) (lf 8523341879) (lf 1941613) (lf 3244383)) (node (lf 14698373275) (lf 6241755205) (lf 2089209) (lf 3383707)) (node (lf 127004935774343) (lf 1761367) (lf 3260675) (lf 125359358771296)) (node (lf 97318524493969) (lf 12913153249393756520526) (lf 3227955) (lf 97318524493969))) (node (node (lf 11745239183) (lf 6778626117) (lf 139104396091565) (lf 3457381)) (node (lf 999903581619568782) (lf 5302181903) (lf 17249018041) (lf 1867876)) (node (lf 8560118009301034107016) (lf 8255168603) (lf 3293461) (lf 139654620758136)) (node (lf 169328347856932) (lf 53332690051153) (lf 3277119) (lf 169328347856932))) (node (node (lf 29139004465171) (lf 5839118407) (lf 13503584176538181550126) (lf 3260783)) (node (lf 55528088969221) (lf 53331750395921) (lf 139104127525053) (lf 117659019165736)) (node (lf 12684992677) (lf 51132995575837) (lf 3277089) (lf 12684992677)) (node (lf 34638307581975) (lf 194620404039779) (lf 3408201) (lf 34638307581975)))) (node (node (node (lf 9463472261) (lf 139100906021045) (lf 1612349146651181094) (lf 3539285)) (node (lf 1252047976952643590) (lf 647245) (lf 9445818464107210014928) (lf 3539321)) (node (lf 30239321546759) (lf 51132995510293) (lf 141304224751857) (lf 136351656640566)) (node (lf 8781505959783715618958) (lf 121510330736797) (lf 3522857) (lf 8781505959783715618958))) (node (node (lf 2751537159) (lf 11732696719070832541742) (lf 68727060930637) (lf 3342687)) (node (lf 10477894764999764770828) (lf 14832738501) (lf 2089191) (lf 3506559)) (node (lf 26940786663461) (lf 1540282755446358038) (lf 3350935) (lf 139653010145376)) (node (lf 132503030833321) (lf 140202833862875) (lf 3424565) (lf 132503030833321))) (node (node (lf 26940249612297) (lf 6778560517) (lf 1135039063399170220) (lf 3408231)) (node (lf 6509830173) (lf 14966989007) (lf 8389615707) (lf 2064508)) (node (lf 163831125229612) (lf 68725987057755) (lf 3227927) (lf 163831125229612)) (node (lf 103916265447589) (lf 1585320401457348688) (lf 3375425) (lf 103916265447589))) (node (node (lf 46731190509573) (lf 6912794631) (lf 140203907735727) (lf 3375473)) (node (lf 10773132750418941878276) (lf 62128917192721) (lf 139104060407996) (lf 131952670539816)) (node (lf 15906349229) (lf 105180088500219139439820828) (lf 3195173) (lf 15906349229)) (node (lf 1396149973036613654) (lf 1603340847750594628) (lf 3539273) (lf 1396149973036613654))))) (node (node (node (node (lf 155653) (lf 136901614280873) (lf 130307497435301) (lf 3293515)) (node (lf 99516339626131) (lf 117661570228358) (lf 62129856946257) (lf 3506545)) (node (lf 99517145063557) (lf 123709085556881) (lf 69826438225983) (lf 126455917625396)) (node (lf 4228259887) (lf 123709890977949) (lf 3162407) (lf 4228259887))) (node (node (lf 13221798021) (lf 139100905906333) (lf 128108608659625) (lf 3490135)) (node (lf 14429905047) (lf 1794253) (lf 1007715) (lf 3375485)) (node (lf 10846928735012546469894) (lf 121510599237829) (lf 1157564758855909600) (lf 131955623329876)) (node (lf 62125695672361) (lf 53332690034775) (lf 3309867) (lf 62125695672361))) (node (node (lf 92918464454789) (lf 4228259873) (lf 13429734148748914294828) (lf 3162467)) (node (lf 8117414157133615939724) (lf 8707854109071898083468) (lf 1761463) (lf 1277980)) (node (lf 1333091880732508168) (lf 136904298930389) (lf 3383707) (lf 139653278580836)) (node (lf 3557187603) (lf 15101321423) (lf 3408183) (lf 3557187603))) (node (node (lf 1543675923) (lf 125908377247941) (lf 69826572574799) (lf 3178861)) (node (lf 15100813457) (lf 6510223439) (lf 13946306041455445753914) (lf 117658213859356)) (node (lf 3288703013) (lf 53332555767885) (lf 3195163) (lf 3288703013)) (node (lf 101167217803412) (lf 9445746397716005191888) (lf 3547567) (lf 101167217803412)))) (node (node (node (lf 9798992004) (lf 4228341787) (lf 129757741613220) (lf 3211601)) (node (lf 117108525670533) (lf 5436399625) (lf 1657386792662171728) (lf 3252619)) (node (lf 125906229436549) (lf 1080978823360118928) (lf 1720444884026638398) (lf 139650057355316)) (node (lf 7449468967) (lf 123709890928845) (lf 3309863) (lf 7449468967))) (node (node (lf 2617434119) (lf 4228341815) (lf 136904835899561) (lf 3277149)) (node (lf 10537361555) (lf 5436448837) (lf 811059) (lf 3506557)) (node (lf 96218610196615) (lf 118761551593620) (lf 3219847) (lf 126458199326806)) (node (lf 7583703081) (lf 69825498701903) (lf 3178801) (lf 7583703081))) (node (node (lf 918828891648401540) (lf 21475229728) (lf 132507057823949) (lf 3375461)) (node (lf 12819112091) (lf 7449747535) (lf 3080313) (lf 1736788)) (node (lf 8560118009301034123428) (lf 6376104027) (lf 3178773) (lf 139653412798566)) (node (lf 11289668611578937106450) (lf 14967038159) (lf 3522871) (lf 11289668611578937106450))) (node (node (lf 82814444134824463330082835) (lf 125358017388676) (lf 13503584177088541540430) (lf 3342701)) (node (lf 55528357437477) (lf 7583965261) (lf 208915598884972) (lf 139648446742556)) (node (lf 7315234829) (lf 53332555702301) (lf 3178785) (lf 7315234829)) (node (lf 34638307680295) (lf 9445746397715736690848) (lf 3342661) (lf 34638307680295)))) (node (node (node (lf 2483200005) (lf 12685107355) (lf 56631493189671) (lf 3424597)) (node (lf 47832446984211) (lf 180324605132808) (lf 132507192107217) (lf 3449251)) (node (lf 30239724216359) (lf 6107619411) (lf 141304359002353) (lf 125356540198966)) (node (lf 11745419407) (lf 123709890863261) (lf 3424553) (lf 11745419407))) (node (node (lf 13355786375) (lf 8523341871) (lf 68727060930661) (lf 3277151)) (node (lf 1286173) (lf 7315497029) (lf 2040039) (lf 3408255)) (node (lf 127005875298439) (lf 52232641470487) (lf 3293443) (lf 126458870415456)) (node (lf 132503030849705) (lf 12913288357932669026382) (lf 3309875) (lf 132503030849705))) (node (node (lf 13892722831) (lf 5167947781) (lf 139104127590605) (lf 3506533)) (node (lf 999903581619536014) (lf 7449862223) (lf 16711884985) (lf 1884262)) (node (lf 385069) (lf 122060556427418) (lf 3326229) (lf 139654889193596)) (node (lf 169328347856916) (lf 53332690051105) (lf 3309887) (lf 169328347856916))) (node (node (lf 46731190509587) (lf 6912860231) (lf 132507192058063) (lf 3285391)) (node (lf 29140078338053) (lf 7584096337) (lf 140754468831452) (lf 123156577386536)) (node (lf 11611185293) (lf 68725718556701) (lf 3293473) (lf 11611185293)) (node (lf 1396149973036711974) (lf 1876069) (lf 3424585) (lf 1396149973036711974)))) (node (node (node (lf 11074117765) (lf 139100906021021) (lf 1612345298024710182) (lf 3359063)) (node (lf 12282159251) (lf 745549) (lf 9445818464107210014896) (lf 3187075)) (node (lf 56628540153895) (lf 1531274456545771588) (lf 141304224751841) (lf 138550679928886)) (node (lf 1450033) (lf 139103053717661) (lf 3162411) (lf 1450033))) (node (node (lf 2751537157) (lf 12819325111) (lf 68727060930605) (lf 3375457)) (node (lf 10478164980977407000588) (lf 15906480325) (lf 2089175) (lf 3539327)) (node (lf 22542605918217) (lf 1540278906820018198) (lf 3416479) (lf 126459138850916)) (node (lf 132503030833297) (lf 15101321435) (lf 3473717) (lf 132503030833297))) (node (node (lf 6493974569610265067656) (lf 55531042086981) (lf 1957999) (lf 3424615)) (node (lf 6509830161) (lf 16040730831) (lf 8389615675) (lf 2080894)) (node (lf 1433773) (lf 53332555816989) (lf 3277079) (lf 1433773)) (node (lf 103916265447573) (lf 1585320401457348640) (lf 3408193) (lf 103916265447573))) (node (node (lf 46732801187861) (lf 56630687948871) (lf 132507191861423) (lf 3408241)) (node (lf 10773348923201055662084) (lf 101553901350691461298487312) (lf 1153060608667254972) (lf 136350717116456)) (node (lf 15906218125) (lf 105181121531399715726917660) (lf 3227941) (lf 15906218125)) (node (lf 11437260579116744491030) (lf 1603340847750594596) (lf 3162443) (lf 11437260579116744491030))))) (node (node (node (node (lf 155655) (lf 136351858475176) (lf 129757943210180) (lf 3342667)) (node (lf 117108525670547) (lf 126457663250566) (lf 62129856946225) (lf 3539313)) (node (lf 125906229469349) (lf 132505178579089) (lf 1720444884832075870) (lf 131953475846196)) (node (lf 7449485359) (lf 139103053766869) (lf 3211559) (lf 7449485359))) (node (node (lf 1543577607) (lf 851282596235411612) (lf 132506789404841) (lf 3539287)) (node (lf 1270064574820999186) (lf 1794255) (lf 1007699) (lf 3391869)) (node (lf 10847144907794660253702) (lf 119311307415701) (lf 3162371) (lf 136353669906516)) (node (lf 3288702993) (lf 69825498701915) (lf 3326251) (lf 3288702993))) (node (node (lf 86321394720901) (lf 21475344432) (lf 13429788193594314162220) (lf 3228003)) (node (lf 8117414157133615890572) (lf 1695823) (lf 2039929) (lf 1376296)) (node (lf 1333091880732491784) (lf 136354006221012) (lf 3178761) (lf 131956831289446)) (node (lf 3959873587) (lf 17114603743) (lf 3424567) (lf 3959873587))) (node (node (lf 3422724115) (lf 117111747289221) (lf 69826572574767) (lf 3195245)) (node (lf 123705863938193) (lf 7583965263) (lf 2072701) (lf 125354795368476)) (node (lf 7315267629) (lf 68725987057749) (lf 3277083) (lf 7315267629)) (node (lf 103366241058964) (lf 8302034753247350751392) (lf 3178821) (lf 103366241058964)))) (node (node (node (lf 1409359877) (lf 8254906427) (lf 1062977070777794724) (lf 3293521)) (node (lf 117110136348821) (lf 5436383241) (lf 1657386792662171696) (lf 3375481)) (node (lf 810742502202318980) (lf 5839167571) (lf 14093884496544365527102) (lf 116560447045686)) (node (lf 4228243471) (lf 139103322218709) (lf 3326247) (lf 4228243471))) (node (node (lf 4764917767) (lf 8523341883) (lf 136905372803241) (lf 3342685)) (node (lf 12550643867) (lf 6241787981) (lf 679987) (lf 3539325)) (node (lf 127005338443943) (lf 120960574849172) (lf 3227907) (lf 131955757547606)) (node (lf 7583703057) (lf 69825364451415) (lf 3244337) (lf 7583703057))) (node (node (lf 918828892453707908) (lf 1613893) (lf 132507057823917) (lf 3391845)) (node (lf 999887088542466190) (lf 6375989319) (lf 3080313) (lf 1753174)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 3227925) (lf 136355548954736)) (node (lf 1482805) (lf 17114587343) (lf 3359035) (lf 1482805))) (node (node (lf 84672462880915) (lf 125358554259588) (lf 13503521126143398363182) (lf 3211631)) (node (lf 29139809902597) (lf 5436448785) (lf 208915598884956) (lf 98967321215016)) (node (lf 12685025453) (lf 68725987057693) (lf 3211553) (lf 12685025453)) (node (lf 34638307680279) (lf 9445746396616225063072) (lf 3293511) (lf 34638307680279)))) (node (node (node (lf 4630683653) (lf 104466222637210) (lf 61029808136231) (lf 3473749)) (node (lf 47832446984199) (lf 180325276237832) (lf 141303419347121) (lf 3473785)) (node (lf 25841275035655) (lf 5839151123) (lf 141304359002337) (lf 126456051843126)) (node (lf 16040452263) (lf 139103322218653) (lf 3457321) (lf 16040452263))) (node (node (lf 13356032135) (lf 69823216705591) (lf 62129722662989) (lf 3293535)) (node (lf 51129505521691) (lf 7315628109) (lf 2040023) (lf 3441023)) (node (lf 1035927981531652230) (lf 52232641372183) (lf 3318163) (lf 131956428636256)) (node (lf 132503030849681) (lf 12913288357382577635406) (lf 3375413) (lf 132503030849681))) (node (node (lf 13892968591) (lf 6778691653) (lf 139104127590573) (lf 3539301)) (node (lf 1318945) (lf 7449731087) (lf 1153058409375531192) (lf 1966192)) (node (lf 483373) (lf 1810525) (lf 3162391) (lf 483373)) (node (lf 1387137825643986964) (lf 53332689952801) (lf 3326271) (lf 1387137825643986964))) (node (node (lf 46732801122323) (lf 6912925767) (lf 132507192058031) (lf 3309935)) (node (lf 55528894341157) (lf 6510223377) (lf 140754468831420) (lf 125355600674856)) (node (lf 15906218149) (lf 68725718491165) (lf 3326241) (lf 15906218149)) (node (lf 1396149973036711958) (lf 59930162520101) (lf 3457353) (lf 1396149973036711958)))) (node (node (node (lf 13221601413) (lf 103915996946589) (lf 1612349146650951718) (lf 3408215)) (node (lf 14429642899) (lf 745551) (lf 9445818464107209818288) (lf 3219847)) (node (lf 56627600613383) (lf 1531274456545771540) (lf 141304224686305) (lf 139650191573046)) (node (lf 3288719401) (lf 139103053652125) (lf 3195179) (lf 3288719401))) (node (node (lf 2751602697) (lf 17114325179) (lf 62129722466349) (lf 3408225)) (node (lf 6936696433977169445004) (lf 13758931085) (lf 2089143) (lf 1179664)) (node (lf 26940786663433) (lf 1540282755446259734) (lf 3449251) (lf 131956697071716)) (node (lf 132503030800529) (lf 123710025162959) (lf 3506485) (lf 132503030800529))) (node (node (lf 7674638256168252850316) (lf 46734412128261) (lf 69826572574823) (lf 3457383)) (node (lf 1297089471455658000) (lf 14027448463) (lf 8523833435) (lf 92369446043676)) (node (lf 1532079) (lf 68725718605909) (lf 3293463) (lf 1532079)) (node (lf 103915996881045) (lf 1585320401457250336) (lf 3440961) (lf 103915996881045))) (node (node (lf 46732801122309) (lf 56630687883271) (lf 140203773255855) (lf 3441009)) (node (lf 10773348927599370608644) (lf 132506252353743) (lf 2089087) (lf 139649252048936)) (node (lf 8707709976289488437388) (lf 105181121517887267174711324) (lf 3260709) (lf 8707709976289488437388)) (node (lf 855785096552431766) (lf 1603336999258325028) (lf 3195211) (lf 855785096552431766))))) (node (node (node (node (lf 141838207991812) (lf 136351858458792) (lf 129757943210148) (lf 3359055)) (node (lf 117110136283283) (lf 5436399685) (lf 62129856716849) (lf 3359091)) (node (lf 125905424130181) (lf 132506252353681) (lf 1720444884832075838) (lf 136351522422836)) (node (lf 4228243495) (lf 121510733455517) (lf 3227943) (lf 4228243495))) (node (node (lf 2617319431) (lf 1135011022429847708) (lf 136905372803301) (lf 3178845)) (node (lf 1270064576834273307) (lf 14631420108) (lf 1007667) (lf 3416479)) (node (lf 10847144912193109417990) (lf 120960776315076) (lf 3187075) (lf 139652204838996)) (node (lf 7583703085) (lf 53332690001999) (lf 3457327) (lf 7583703085))) (node (node (lf 95118293082253) (lf 21475344416) (lf 13429788191944442740780) (lf 3309923)) (node (lf 10805797015) (lf 5436465223) (lf 3080313) (lf 1474612)) (node (lf 101716705222821) (lf 136354476007638) (lf 3211529) (lf 136354877866086)) (node (lf 3691405331) (lf 14967070935) (lf 3473719) (lf 3691405331))) (node (node (lf 1812127763) (lf 125908377182341) (lf 69826438291535) (lf 3244397)) (node (lf 1351717) (lf 62128917192783) (lf 68727732019293) (lf 126454307012636)) (node (lf 3020201997) (lf 53332555767837) (lf 3326235) (lf 3020201997)) (node (lf 846777897163456660) (lf 9445746397716005191840) (lf 3227973) (lf 846777897163456660)))) (node (node (node (lf 2483101701) (lf 11585104751532957909018) (lf 1892455) (lf 3375445)) (node (lf 117110136283269) (lf 180325276237892) (lf 1657386792661942320) (lf 3408249)) (node (lf 1026915284316102788) (lf 6107603027) (lf 1153061708313116862) (lf 117659958689846)) (node (lf 7449600047) (lf 123709890928797) (lf 3375401) (lf 7449600047))) (node (node (lf 4765048839) (lf 4228309039) (lf 1117020816129425576) (lf 3211615)) (node (lf 14698127515) (lf 7315529805) (lf 1666398938913718322) (lf 3359103)) (node (lf 100616656707719) (lf 990910679573102740) (lf 3252619) (lf 136353804124246)) (node (lf 91882494582086001678942224) (lf 69825364418639) (lf 3326257) (lf 91882494582086001678942224))) (node (node (lf 9731956871) (lf 5704884293) (lf 139104396091597) (lf 3424613)) (node (lf 999903581619568790) (lf 7449731143) (lf 3080313) (lf 1835104)) (node (lf 8560118009301034123400) (lf 6376087635) (lf 3277077) (lf 139654083887216)) (node (lf 29140480991253) (lf 1843297) (lf 3391803) (lf 29140480991253))) (node (node (lf 1220629) (lf 1630279) (lf 13503584177088541343790) (lf 3244399)) (node (lf 55528894308389) (lf 62128917192781) (lf 208915598770268) (lf 100066832859176)) (node (lf 15906250925) (lf 68725718556749) (lf 3244321) (lf 15906250925)) (node (lf 30239992635415) (lf 6913040483) (lf 3375433) (lf 30239992635415)))) (node (node (node (lf 4630814725) (lf 103916399665309) (lf 1612349146651181126) (lf 3490133)) (node (lf 1252030384766599174) (lf 180325276221448) (lf 132507057660081) (lf 3506553)) (node (lf 56628003282983) (lf 1744981) (lf 141304358904033) (lf 131953610063926)) (node (lf 12819226767) (lf 139103053717709) (lf 3506473) (lf 12819226767))) (node (node (lf 1122313) (lf 69823216672815) (lf 62129722662957) (lf 3318163)) (node (lf 51129505521685) (lf 15906513101) (lf 2039991) (lf 3473791)) (node (lf 1384489) (lf 1540282755446358086) (lf 3326211) (lf 136354475212896)) (node (lf 97318390276241) (lf 123710025195735) (lf 3391797) (lf 97318390276241))) (node (node (lf 927837190414786694) (lf 5704818693) (lf 1080994217999302828) (lf 3359079)) (node (lf 2214830097) (lf 100949364644900102929432590) (lf 8523849851) (lf 2031736)) (node (lf 483375) (lf 53332555817045) (lf 3211543) (lf 483375)) (node (lf 169328347742228) (lf 53332555735073) (lf 3350935) (lf 169328347742228))) (node (node (lf 29139004465157) (lf 5839052807) (lf 140203907735759) (lf 3342703)) (node (lf 55528894275589) (lf 7583965201) (lf 140754468700348) (lf 126455112319016)) (node (lf 12684992653) (lf 105181121531399715726983244) (lf 3178789) (lf 12684992653)) (node (lf 1396146124410372118) (lf 59930162274341) (lf 3490121) (lf 1396146124410372118)))) (node (node (node (lf 11074183301) (lf 139100905971885) (lf 1071984270166769830) (lf 3424599)) (node (lf 12282159239) (lf 181425459019852) (lf 9445818464106941382832) (lf 3309947)) (node (lf 56628540203047) (lf 1531270608053633044) (lf 141303956250849) (lf 125358553464916)) (node (lf 7583703087) (lf 8265136760400524181660) (lf 3244331) (lf 7583703087))) (node (node (lf 9740061023700435124228) (lf 12819292335) (lf 68726792429645) (lf 3490145)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 1892567) (lf 85771570872336)) (node (lf 1333091880732508196) (lf 999917878962077846) (lf 3514795) (lf 136354743648356)) (node (lf 3691421747) (lf 15101321431) (lf 3522869) (lf 3691421747))) (node (node (lf 7674638256168252850312) (lf 55531042021381) (lf 62129856897103) (lf 3506535)) (node (lf 10805813393) (lf 8781650092566125265038) (lf 8523833403) (lf 98966515908636)) (node (lf 12483674284) (lf 51133398294557) (lf 3326231) (lf 12483674284)) (node (lf 103366442524836) (lf 1585320401323032608) (lf 3506497) (lf 103366442524836))) (node (node (lf 10182836931262867980292) (lf 12027736550504854511622) (lf 1080995317645164718) (lf 3457393)) (node (lf 99517413531813) (lf 132505178595473) (lf 69827243663455) (lf 100067638165556)) (node (lf 1433647) (lf 123709890978005) (lf 3309861) (lf 1433647)) (node (lf 101717107974313) (lf 1603340847750348836) (lf 3244363) (lf 101717107974313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcda3aac275066d 0x79a3abc27b074e 0x4260448109043a 0xce23acc4d70a11) (w 0x1294284475b861a 0x1d7e353864c8ebb 0x1ac430d47618cf6 0x7da3b2c5ef0ec7)) (q (w 0x17023b3c41b0956 0x1a9c35245c18d62 0x7ca3b5c63d0ed3 0x3ec0ac82370226) (w 0x149c29785770b3e 0x1db600385250a5a 0x9aa3b7c45d0a0d 0xc9c19484490042))) (q (q (w 0x129c0fa477189e6 0x1ad42e487738a12 0x187c311853d0a7e 0x1dde25683388eeb) (w 0xc723bcc1bf03e9 0x1ac4357477b861a 0x7940a481e08efb 0x13a43b4867a8293)) (q (w 0x19cc2c4477f8916 0x1e061f784168b13 0x132c35786b10d19 0x1e16358860e8f07) (w 0x1a9c2ed47878c36 0x1e2e22484f28f13 0x18ea3c6c69d0bf9 0x1e1c18f478f8d62)))) (q (q (q (w 0x150c34384ae8f23 0x1a1e120815e8a87 0x1e4e32e86810c41 0x18423cac4a907f9) (w 0x1e6631e87978d4e 0x18fa3c7c78f0c35 0x1e762ef879b8c82 0x1e242db479f87ba)) (q (w 0x1e8e34986128f43 0xcdc3d2c4a50a09 0x1ea611885088f4f 0x158a3d5c51509ed) (w 0x155c04b45638d3a 0x1ebe2e085d88f5b 0x6260c6818903e5 0x13e20c6c1bf03a9))) (q (q (w 0x19e23d8c3550862 0x112427d47b38d62 0x14d629a855c8f6b 0x1a5a2aec7610921) (w 0x18fe31f84cb0a7e 0xa7c2d186370c05 0x21c00547b782b2 0xb4416a87a68f73)) (q (w 0x56429c85a485a3 0x16dc353868e85ab 0x6343d3c4cb0b4b 0x1ef63ae83368f77) (w 0x13da3dfc4ab07f9 0x1a2c2ac47c18442 0x1f0e1cd83288ab3 0x1f161c38399054d))))) (q (q (q (q (w 0x16da2afc5390abd 0x19042de47c78d4e 0xc7c0ea87c98c2e 0x1a0430a47cb837e) (w 0xff418f87cd8ca2 0x1f4609481fc8f9f 0x1b623e9c6410c2d 0x1a4c34847d586ca)) (q (w 0x1f6626487d78bba 0x1e5c34747db8492 0x1f7e35886568fbb 0x137428447e18c96) (w 0x1f961c883e28fc7 0x5623f3c389054d 0x1ecc35745a38b46 0x1f023d9c50b091e))) (q (q (w 0x1f7426347e9872a 0x1fb63ae83388fd7 0x1aa23d7c7af048d 0x11402d47ef8d26) (w 0x1fce06a824a8fe3 0x1fd636382010d91 0x7ca3fbc23103e5 0x1a923d7c2310f5e)) (q (w 0x1e2612386a58f12 0x4fc2db86a70b21 0x16de07781ab03a2 0x164e2c986930bb9) (w 0x177614f878d0cd9 0x39c09f47f988da 0x1ad431187bc8ff7 0x17142e4853d0a7e)))) (q (q (q (w 0x1ef611883a903e6 0x1ad430fc6930c3d 0x1ea43ffc3370ffb 0xea43de84a7095a) (w 0x200634985f28f7b 0x171635a86930b89 0x14b2401c03d0d79 0x1c2cf88058d16)) (q (w 0x86410f815e900f 0x1c40285fe9013 0x14ac3d64805853e 0x1b1a295c0070a52) (w 0x26c00547ad83be 0x20360df81d09017 0x13aa407c68b0bfd 0xfea408c3f90946))) (q (q (w 0xea419b48138946 0x205e06a805e902b 0xe26057838906a5 0x7ca40cc4ab03e5) (w 0x88c0af481b837e 0xe743f3481d8436 0x1f9e07783fc873b 0xfe229bc5390a6d)) (q (w 0x1844326831b0952 0x20c00545398a76 0x1904311453b8112 0x4fa40fc5c90c9b) (w 0x1a8c276482181de 0x208e26b84e88d47 0xf7a412c2311035 0x1e74123476b8ed6)))))) (q (q (q (q (q (w 0x20a610186c6904f 0x13b2415c30d066d 0x1e8412347898f12 0xf7a417c1d3105b) (w 0x1e3c1ed483185e6 0x1a9635284ea9067 0x14fc2cb81ab0285 0x165e17982950bee)) (q (w 0x13aa41ac81f03ed 0x19042fb48378876 0x20e624284ea8bef 0xf7a41dc2550635) (w 0x1e8c354483d85c2 0x13b4252831c8f47 0x14f429f86a90c2e 0x1a29fc5b90b7a))) (q (q (w 0xc72296c52f0a5a 0x1aa4256853d0c26 0x14be29f84ed03a6 0x33a29ec2e10931) (w 0xb5433b45b9815a 0x185e15984e88c27 0x172a2ccc5410b31 0x4b40af45cb8a82)) (q (w 0x20fe17982948d53 0x5622a0c5410b7d 0x14fc0e945bf900e 0x167c0ac453f894e) (w 0x17fe2ff829e8b3f 0x87610e821702bd 0xd4a33fc6810cfd 0x21061e48807815e)))) (q (q (q (w 0x2082421c75f0be1 0x5c40f048458356 0x17d634085f4908f 0x101a10ac0ad0429) (w 0x129c284445588aa 0x149400348498fee 0x1a042ca45258a4e 0x16561b383da8a4f)) (q (w 0x205241ac8350675 0x2052419c3a91066 0x8b4309484b861a 0x1414284818f08da) (w 0x213e1338408909b 0x1e22428c4ad0675 0x1582429c4d70462 0x99c19745618d36))) (q (q (w 0x1bc41d486fc84cf 0x214055806c8de3 0x215e358858e90ab 0x30242cc519093d) (w 0x20b40e8485b815e 0xa7c3c6862e905b 0x7ec40f833a8f1b 0x207e254881483f7)) (q (w 0xea442ec4d70f51 0x2186126832e90bf 0xfea431c6b10c95 0x219e0ea88658956) (w 0x1dec434c7a309d9 0x1432435c07b06e6 0x105a436c4170946 0x21c619d886f8952))))) (q (q (q (q (w 0x17a3bdc3730ef5 0x1174282487380a2 0x21de1b9831c90eb 0x31243cc6930d69) (w 0x1fbc327487b808e 0x1e4c19d464f89d6 0x1a9c32c487d883a 0x119c23487b690ff)) (q (w 0x220e254841a9103 0x19f23b2c7650525 0x196c24688858d26 0x222633c848e910f) (w 0x106a443c8870831 0x188c25586410cbe 0x197e25184168c47 0x7ee19d862303f5))) (q (q (w 0x196a311c7cd07f1 0x1e1435747cd90f2 0x1976340865c8d5f 0xfaa308c87f0c21) (w 0xef41f5478585fa 0x215c32b43eb85fa 0x215e21984ea8caf 0x194243cc2e107d9)) (q (w 0x22142f946518d02 0x21fe02881988be7 0x13b43f7c7ef0d21 0x223626b888b898e) (w 0x1a32447c8830675 0x131c19e88918ec6 0x224419c489384ea 0x1d6244ac30d098e)))) (q (q (q (w 0x1f7418e48978f06 0x112427a47dd898e 0xff4431861a9133 0xfbc13a82550676) (w 0x14de29b80068c37 0x34a431c2750839 0x574113489b80a2 0x22761f78418844f)) (q (w 0x227e18687eb10ed 0x1a42423c84703c5 0x8a40fe4691910a 0x117424648858222) (w 0x17862f185e09143 0x8fc0fe819301a5 0x64e1f7841a81a7 0x135c27648a384ea))) (q (q (w 0x117413a887c914b 0x229e3e6850a90fb 0x1af232dc6930cb5 0xe34194469385ee) (w 0x21de03d88769153 0x179a455c4d70a0d 0x1d02407c29f101e 0x5cc08748ad84aa)) (q (w 0xebc168401b8036 0x5ce2998006821f 0x1a168c529000d 0x152403540078a62) (w 0x14a62cd815880d7 0x562298c59d02b1 0x169c0c841598b42 0x6462d481908a67))))))) (q (q (q (q (q (q (w 0x72a2a4c5b10395 0x173410741cb8b66 0x83e2e7820e8b37 0xa7a2cec5fb053d) (w 0x180414f45a18bfa 0x16a6301829e8b4f 0xb5a14fc605053d 0x19141f842d78c0e)) (q (w 0x16ce32483f08b63 0xfc22e6c64707e1 0x1a2425743f18c86 0x173e35084e2895f) (w 0x166a271c69f09c5 0x1ac416b459b8d62 0x83e353820e85af 0x14ca257c6a7095d))) (q (q (w 0x190403545338d02 0x15a62f1856880d7 0x15520c8c5e30321 0x1a6c2c145558d36) (w 0x14a634d85288b07 0xfc22cec69b0b39 0x1a742bc43f18d36 0x178e34e86648af3)) (q (w 0x14c2168c69d05a1 0x1a742d045318d3a 0x1536345854c8b43 0x161a2bdc68b0af5) (w 0x1a2c2f345878d16 0x152634585488bcf 0x15f22d8c68b0b61 0x19cc338457d8ce6)))) (q (q (q (w 0x1e33980068bf7 0x169a0acc67302b1 0x18dc2a845a78ce6 0x15ce31b85728aa3) (w 0x17b22f4c6370bd1 0x18dc30645ed8c6e 0x180631b86348bfb 0x16a20b9c63702e5)) (q (w 0x175c2ea45a98c6e 0x16062eb85808bab 0x16322b3c5d70acd 0x175c2a9458d8bae) (w 0x15d62eb85748aa7 0x1dc22d7c5d70b5d 0x3bc43345d78546 0x18163ec824a8c07))) (q (q (w 0x742303c0ef07fd 0x16fa306c0ef0f7e 0x3b431ac1c30382 0x183231bc1d703a6) (w 0x7d2306c7c70ebe 0x5e427b46418b96 0x74a322c4570c87 0x16960df84c90b4a)) (q (w 0x191e26587d7048d 0xff40b282b30f6d 0x9dc296464987f6 0x199619c833d062a) (w 0x13ca338c10303c5 0xbf41f146458c8a 0x1a063ba875a8ce7 0xbdc26386910921))))) (q (q (q (q (w 0x1a2e126832c8d13 0x312348c4df0f51 0xbcc14b401b8036 0x79c07383fc8d37) (w 0xc8418d806f0952 0x5d60ba84568d3b 0x1a763cb875f0d39 0x16fa297c53f0a5d)) (q (w 0x1f8a29fc117023a 0xbbc14f469f874a 0x19c05246a185ce 0x1ac608d889c8d4f) (w 0x1dc61ef87b10921 0xe223d8c1f10285 0x2740364389878e 0x111a036c0830156))) (q (q (w 0x7d204ec5a90cd2 0x149c34a43c7838e 0x1f5e037831e8f7f 0xf6a3ecc3570635) (w 0x12b40fa4867874a 0x219e1ad8866915f 0x106a458c2bd0099 0x23419448b38236)) (q (w 0x117420b48b58736 0x178412548b787de 0x22ee25381f29173 0x122a45ec11903ed) (w 0xbbc1ef48bf8862 0x230e169848a9183 0x215a3b9c77d0ee5 0x7413548c589ae)))) (q (q (q (w 0x234062832d057a 0x231e26d84ec857b 0x23260c181850a0d 0x232e0c181850a15) (w 0x5942ce86630889 0x60445d88c8919b 0x541ff48cf8306 0x18262ce860891a3)) (q (w 0x21fa469c1650889 0x15242cf487f847e 0x65440445498412 0x2356255841a832b) (w 0x235e0c1818103f1 0x236621f825b0a71 0x227246dc02d0835 0x1a5246ec1850302))) (q (q (w 0xb4c20b48df8ca2 0xac46d48e1859a 0x238e11481f291b7 0x2342472c3ef07f1) (w 0xad41ff48d181e2 0xb5433548e78562 0x1422475c8d311d3 0x23be11688ed89be)) (q (w 0x236a478c2b507f1 0x11041ff48f387de 0xf74165850491eb 0x110427548f78756) (w 0x23ee116824691f3 0x23f627383f50a85 0x23fe220881311f1 0x13ba480c0130281)))))) (q (q (q (q (q (w 0x6c0f2490382ca 0x24161d0833e8037 0x241e15582af0a71 0x11b2482c26f1209) (w 0xeac28449098cde 0x243626f85069217 0x243e266865d0d29 0x87c488c45109e9)) (q (w 0x11cc14082de9227 0xa061e5805305fe 0xb7e35f839b0d81 0x110a239c51309ed) (w 0x11b235fc5a90cd2 0x6842d146c18cee 0x144c4894915833a 0x17643be85089227))) (q (q (w 0x246611c8246922f 0x164e12485930285 0x1eda48bc917048d 0xc3c18d491b91de) (w 0x1dce2e08772923b 0x106a32bc6570285 0x46c1f786b1059e 0x57c4048910923f)) (q (w 0x1e563ca831a9223 0x1982490c1150285 0xdb43c449238b96 0x1a9635282468f13) (w 0x24961d583a50b51 0x1f62493c797063d 0x1df4424430f861e 0x1e763ce83da8fb3)))) (q (q (q (w 0xfbc08d86570835 0x212621984908caf 0xf6a178c2f107bd 0x17040fa492986da) (w 0x1364274492b8bb2 0x1dce1188772925b 0x14122c9c11b0b25 0x124062492f89ae)) (q (w 0x113c1cb84f29263 0x23410e81e09267 0x24de027805a926b 0xf7a49cc63f07b5) (w 0x2374124463f8c7e 0x94421f83f89277 0x6e40d9815e927b 0x250615d826a927f))) (q (q (w 0x19a24a1c8e107b9 0x47c0f949458bd2 0x4840fb4947845e 0xb2c16384169293) (w 0x11ba4a1c9431297 0x6402e494d8cda 0x694302494f80be 0x25460b480f8834b)) (q (w 0x1a5a4a9c4a51115 0xbd41ee49558f36 0x17c00c804c92af 0x3642ca401980ba) (w 0x117426b877e809b 0x3340cb80568b2b 0x15e15283bb019e 0x13ca067c30d0fb9))))) (q (q (q (q (w 0x10c434441978a3a 0xe34197477f835a 0x256633f848a8fbb 0x123a4adc6b90a15) (w 0x25541ee495d8cfe 0x142a4aac2f3098e 0x1dac277495f88ba 0x258644187548ed7)) (q (w 0x1d5422e864d12b5 0x258e34684c692b7 0x26c4b2c09f0015 0x25a63ef88a292cf) (w 0x9c4087c10f05ad 0xb5e3be876308c6 0xc9a4b5c793082d 0x9543e7496d849a))) (q (q (w 0xd0419447cf87de 0x1d8c3ef887092df 0x1f363e6850690e3 0xfea311c623063d) (w 0x240c125497187de 0x135c3c1850692e7 0xd2c1a7831c92eb 0x224644884ca869f)) (q (w 0x1a3246fc8df098d 0x7d44bbc4cb0b82 0x25ee0df81d292f3 0x25f619380210651) (w 0x1dd24bfc7970635 0x141a3bac3a90462 0x1f240e948399072 0x11e623c850e8f93)))) (q (q (q (w 0xfa24c0c7631029 0x261628e8983860e 0x1a3a448c8910675 0x74a4bfc4cb12fe) (w 0xf14287498780f6 0x11dc1e6850e9313 0x26361cd84f89317 0x74a320c6410c49)) (q (w 0x22a24c7c5430b6a 0xae419549918686 0x24ac12343298652 0x24ae0d482488657) (w 0x101a4c9c2310a0d 0x8c40fa49958892 0x1fda4ccc1bf132f 0x46c3de499b8b96))) (q (q (w 0x25e625389788f7b 0x12ba4cec7830f51 0x135c4ce499f837e 0x26861db8352933b) (w 0x9123e4c7c9063d 0xee41a949a38462 0xb6416d850e934b 0xb6e26b854285b3)) (q (w 0x269e0d682f7091d 0x123a4d4c17908b1 0xea43aa49ab8356 0xc140248060935b) (w 0x1ed611087b4935f 0x18124d8c47b0935 0x36412349b381b2 0x26de16c849c936b)))))))) (q (q (q (q (q (q (q (w 0x13ca4dcc36512fd 0x12ba4ddc4490a26 0xd414249bd839e 0xa161c68326806b) (w 0x26fe1c6851509e5 0x162a4e0c587024d 0x7822fec2fb0bfa 0x4140f149c383fe)) (q (w 0xc9420449c583fe 0x87411e8214864b 0x18c2df421582be 0x7cc4a381f70456) (w 0x4b40d9814e938f 0x22461868890825b 0x228c13a813b0525 0xad41a5829e9393))) (q (q (w 0x8d411b87b69397 0x5c4011810c939b 0x5c6203810d880a 0x105c20d818b0245) (w 0x13a4158828e939f 0x78a4e8c43905d6 0x14da100c201011a 0x1724e9c07500fa)) (q (w 0x26824eac16f02f6 0x8440af49a18702 0x275e27b84f302f2 0x13ac00985371395) (w 0x27660e884ed03a6 0x14aa31ac63503a5 0x75c0df81c3002e 0x3ea4edc31903a6)))) (q (q (q (w 0x5cc2bd8095117a 0x13ba4eec5a30b3e 0x1da43e381d102d2 0x7dc017833a93bf) (w 0x1a6434685cb0ec6 0x9541fe49e1812a 0x186e186861a93c7 0x7f24f2c08f0ce1)) (q (w 0x1e9419c49e7847e 0x27a64bb87f68f4b 0xa3a102c1370409 0x229c20c49eb8566) (w 0x116c1d0850e914f 0x27be179848e93db 0x14124f8c2bb04d1 0x13aa4f9c4d70752))) (q (q (w 0xdcc41d49f58886 0xbd617a83de93ef 0x23024fcc5dd08dd 0x1e9c0e849fb86c6) (w 0x27f626e84ae8f4f 0x23dc16384a51029 0xad4156849091ef 0x25de4bb881a93ff)) (q (w 0x19c2011c02304d1 0x14643c5426983fe 0x4b6212812c8ce3 0x23622ebc3850bad) (w 0x3643c448d986de 0x23fe0b188fe8f13 0x241a16bc3af05ad 0xb9416b4907855a))))) (q (q (q (q (w 0xd5c1b1829e85af 0x1f9e1f787e69403 0x13da3dac3950f69 0x1f9a501c2210736) (w 0x15040e848df91be 0xa241fe4a05837e 0x106c0a08a050caa 0x150a503c3ef0236)) (q (w 0x24c0f685370b66 0xce43ac827704ea 0x1a8c3b1877d066e 0x1a8e186825504ae) (w 0xc3435188690635 0x21a628b89828d47 0xff2308c6111145 0x1f7c2fa86511392))) (q (q (w 0xc3441d860f0c2a 0xb8414a498387de 0x101c15c80229413 0x8e2248671080a) (w 0xc7c15cc9d31401 0x28361a283e69417 0x60c40cc8190831 0x10cc3b54a0f830a)) (q (w 0x9d420b476b85e6 0xa3a509c3ef1423 0x285634b85f70d16 0x285e228821f09f5) (w 0xe461c08391054d 0x28662d0862f0765 0x7da50dc2750675 0xc6a50ec093038e)))) (q (q (q (w 0x1da43cb836f0c2e 0x14942a5807e943f 0x20ac16482949443 0x58c07e4a2384e2) (w 0x289e135832c944b 0x2882409c81310ad 0xfa2514c093012a 0x123a1c9c3010726)) (q (w 0x262515c1810316 0x28b60fa81f30056 0x28be26e83ad0a09 0x1eda4bcc9790a0d) (w 0x912518c3ad075e 0xab41ed4a338bc2 0x12cc38a4a3587ba 0x162c0924a37896e))) (q (q (w 0x169c3154a3982e6 0x28f625b86c89477 0x15fa51fc9d3053d 0x290e07d8a4182e6) (w 0x29162cf85870245 0xb4523c2c71009 0xf6400a825b00c6 0xc7418d83370eb6)) (q (w 0x1ae43cb861f0f36 0xea418686b30d6a 0x92c11589149493 0x9c41474a4b848e) (w 0x3644944a4d85c6 0x1a4e34986d49253 0x5ee0bd81790189 0xde2527c6a9083d)))))) (q (q (q (q (q (w 0x290a1bcc59d0c4e 0x290e0e881d30026 0x29461d78271066d 0x9d413b89d30b65) (w 0x56c0ae822494a7 0x295e07a87a694ab 0x288252cc1ff03bd 0xe8c2ff4a5b80c6)) (q (w 0x6142364a5d874e 0x2986127880494bf 0xa0a4f2c1ff13c9 0xea435140338066) (w 0x1efc0a1428389ae 0x46c40d46a3899a 0x298e26b876e8f7f 0x2842532c43b0f6d))) (q (q (w 0x9544c14a678956 0x29a613a828e9307 0xce2535c4330919 0x1dd419e4a6d8126) (w 0x14ac19d4a6f8752 0xd7c1b885fe94e3 0x1f62539c52d1442 0x1f6634c868d0b96)) (q (w 0x128c5084a758996 0x79253cc76f14ef 0x7e20a3c1e1028e 0x4c07c4a7b866a) (w 0x29fe22e89ee94fb 0x1d8c3be875d0ea9 0x912541c5d91503 0x70c29f47a18f42)))) (q (q (q (w 0x23543fb453f8382 0x1f7c34c85cb0236 0x9d44b04a858d1a 0x9f404a888e92c3) (w 0x2a1e2bd859e911f 0x2a2626c835d09d1 0x7ca545c2291311 0x172c3ef88d591aa)) (q (w 0x2a3e54284c8951b 0x133c34687631435 0x2a4e03a852a9523 0x2a143ec85cb14f5) (w 0x29ee08d82310d32 0x2a563b187df12c1 0x290a54bc4d709d5 0x1efc0e981f500c6))) (q (q (w 0x20dc42b8121037e 0x15042e584d7104a 0x298c35987690d76 0x12a45084a998462) (w 0x187c32d8a9b8eaa 0x2a761d489f30d6a 0x2a7e17983a907b1 0x135c32c876910ad)) (q (w 0xfe4421828e90af 0x1e763ce824a9087 0x2a8621b84350f6d 0x13a43d1c7a31075) (w 0x2a963ff88749547 0x1ad4254865b1421 0x9d422e8875154a 0x2a9e07781d0954b))))) (q (q (q (q (w 0xc7a2c9c2310b25 0x39c2054aa984aa 0x2ab60e081d09557 0x2abe1d584670a09) (w 0x247612a835d1239 0x9d418983ad066d 0x3ac0d081449563 0x182630482fa9567)) (q (w 0xff204dc09b10a9 0x64a42ac0f104be 0xf7a55ac11d04fa 0x2ade174825111e2) (w 0x124255cc22d1219 0x6ac1224abb8356 0x2afe18a852c957b 0x2b0626c834b09d1))) (q (q (w 0x742561c4db09d5 0x135c43a4ac587ee 0x2b260d38244958f 0x2b2e24781650915) (w 0x29a566c0a50b35 0x14c42c240a78416 0x2b3e11482468417 0x10e427482ad0915)) (q (w 0x1a5433f868f0ed2 0x2b4e22e897495a3 0x168a56ac20b0249 0x107256bc233045a) (w 0x197c3b74ad988ba 0x2b761868a1e95b7 0x2b5a56fc4410f6d 0xf4122814501d2)))) (q (q (q (w 0xb3c14f4ae18352 0x99e045826695c7 0x21d4572c4a30831 0xf414a4ae788ba) (w 0x2bae1b2883a95d3 0xf7a576c11b1529 0x1eda577c36905d2 0xda41784af18746)) (q (w 0x2bce11587b685e3 0x223a57ac0950a59 0x63c20c488f8242 0x1c2ad4af7830e) (w 0x3bc5024af9945a 0x1a7612a869c940b 0x123a57dc0db1255 0x296a57ec2d30592))) (q (q (w 0xc3444a8337005a 0x2bfe266868d0ec6 0x123448384371461 0x8b41198503091e) (w 0x340788144920f 0x2c0e166833a9603 0x2242582c0950a6d 0x47413e8143004a)) (q (w 0x224626686990b32 0xc6a583c51d0fd1 0x1062478c25b11e2 0xd342a1441988de) (w 0x2c2e167892e9613 0x2c362d3862b06f5 0x2aa2587c29d06f5 0x1a3c3cb8b11861a))))))) (q (q (q (q (q (q (w 0xf144344b13899a 0x2c5e52f890c962b 0x167c58ccad7075e 0x19bc58b859e9637) (w 0x23c425185068cdf 0x1e5c33b829f14be 0x1a343be868f0ebe 0x12ac47885a0962f)) (q (w 0x137c236820f0cda 0x159c16a80a5121a 0x1a3c3af8797162e 0x222a052c68d0efa) (w 0x286258bc35d09b2 0xe5400d40a5814a 0x201258ec0e10442 0x72a58fc11b143a))) (q (q (w 0x60409342098412 0x502590c141028a 0x189c1bd4b23805e 0x3f40aa81ca964b) (w 0x1d3c28e87b4964f 0x27d23dac7430e72 0x1edc33189f589b6 0x1d4a594c35d0b3a)) (q (w 0x49a595c71b097a 0x289407e814302a6 0x2ca45924b2d9642 0xacc18d4b258b3a) (w 0x137c20a8506965f 0x138e27185429663 0x5cc2c2857f1659 0x93c14f4b3385a2)))) (q (q (q (w 0xcec16683ad166b 0xc34266868d0ec6 0x1d4c3da86ea966f 0x50451281428f6b) (w 0x2cee0d684909673 0x1c2a59ec9150c09 0x75a59fc6ff097a 0x5cc0e54b4181de)) (q (w 0x2d160708a0c9687 0xebc26b8add053d 0xd345714b47875a 0x5cc56b85090a16) (w 0x1b6428a87e895c7 0x1b1c36786db0d86 0x2d2e25e86c89693 0x12e43694b4d8126))) (q (q (w 0x14dc14f827b169f 0xc3419b802d169a 0x2d4609c889c969b 0x2cb25a9c51d0e9d) (w 0x16742ff85770b0e 0x150c0f78b3896ab 0x15dc2c68b2c96af 0x2d521f8c3f10b66)) (q (w 0x1a41f88543069a 0xd345ab4b559666 0x5cc14f85b30afe 0x9d45aa80930a6e) (w 0xac418682710512 0x14d404b4b55805a 0x225412b8b5496af 0x1d8c19b86990b32))))) (q (q (q (q (w 0x2d5618684cd0d1a 0x14c2592c35d1649 0x16144fac5e313ea 0x6ac592827b1642) (w 0x5140a081810342 0x2d661588011002e 0x2d6e12b82711009 0x1e5c18e8b55063d)) (q (w 0x2c4c18684cd0d1e 0x2b8e29b8ae29627 0x2d5613d81170f6d 0x257a4e0c9c10b3d) (w 0x2012442cae7110a 0x2b9e03c835f06e2 0x512480c00d1201 0x297a5aec00d0026))) (q (q (w 0x2d740d581a10c26 0xb3c0c58ae715fe 0x29ec118850b0fb2 0xb434c859900c6) (w 0x22541868763066e 0x1334346877d11de 0x2d5e5ab891496bf 0x14ac016806316ba)) (q (w 0x2c4c03188ef16be 0xb43be86990b32 0x13343468763066e 0x2d225afc895061a) (w 0x1e42954b6189ca 0x1b540728b1496c7 0x1b3c36d86c30d7a 0x2bfc5ae81a90356)))) (q (q (q (w 0x133434c859906aa 0xd7c5a686da81cb 0x1a343b1807906e2 0x2d7c0728895099a) (w 0x144c3e040e59626 0x1b6c58ac6c30daa 0x392595cb2b0356 0xb42954b4d839a)) (q (w 0x2d963b1833716bf 0x23bc11889150489 0x54031817316ca 0x2d3434787970636) (w 0xc343b18337005a 0x1a642f0868d0efa 0x7345898895099a 0x2d6c0f887e2969b))) (q (q (w 0x166412a824f1672 0x5cc2bf877d0d32 0x1a343b18337005a 0x2d9e44a830d099a) (w 0x75a5b4c0e903ad 0x1f45494b6b802e 0xac45b58ae29527 0xa7a571c31f16d2)) (q (w 0x142c28482cf09ba 0x2db60b2814496d7 0x1db45ad82350fc5 0x24c0c680ef01d2) (w 0x1a642a085cb037e 0x1d8c19b802d0efa 0xc7c15888950d1a 0x1a3c3cb830d063a)))))) (q (q (q (q (q (w 0x13742a147e3899a 0x9541278b5b14a6 0x2cca5b7c075061a 0x2d9a599c01504aa) (w 0x1a343b183370512 0x1f8a5b3c30d099a 0x1a323f1c18d01da 0x225418684cd16ca)) (q (w 0xa2413a8b2096cb 0x6fc074876c96e3 0x2d34363476d81de 0x2dce0e181d2969b) (w 0x1a642a080ed16ca 0x70c5714b65899a 0x1a642a08b6503aa 0x1d8c19b802d0efa))) (q (q (w 0xc3418e88950d1a 0x2b8e266868f0f2e 0x2b8c5b2c02d1525 0x22541868763066e) (w 0x1f8a571c4cd0d1a 0x1f8e26686990a82 0x1f4348876d03a1 0x2b8c0df80930fc6)) (q (w 0x1df419b802d169a 0x1a342e585410ec6 0xc3426688950d32 0x2d360318b628d23) (w 0x16842c487571641 0xd8c04b85570ab6 0x54009831b061e 0x16645a68aff001a)))) (q (q (q (w 0xb434787970d32 0x131c3468763066e 0x1d5e44a8063061a 0x296c1b38b670635) (w 0xcdc016868f0f2e 0xc34263868d0ec6 0x2d363ab889500c6 0x16a40d1867514bd)) (q (w 0x2dac16784df05aa 0x46c1b1850b0a12 0xc6c18788cb03e2 0x540098b5d0282) (w 0x2c4c3ab8b4d001a 0x1e5c34c8599112a 0xc343b183370d1e 0x1a44263868d0efa))) (q (q (w 0x11b41b18a9e8eaf 0x142c5b58113059e 0x19dc11887bf1036 0x1d5c57187e313a6) (w 0x1a5c3cd86990b96 0x1d8c19b802d0efa 0x225418684c70d1a 0x12f43a146918d22)) (q (w 0x3b429547578e26 0x2d5c0a247e3805a 0x7540e08b5f0022 0x15042cc802d0fc6) (w 0x1a3c3cb831f0d32 0x13343468763066e 0x16723f1c895061a 0xac41bd862704e2))))) (q (q (q (q (w 0x9d42d485cc9197 0x16a42714ae384e2 0x150a271c27115c6 0x2dcc3f14b4d8b9a) (w 0x2c4c26686990a82 0x2d5e15a84468fc7 0x2d7e1b7835d0bfd 0x2d8e39a83950dd1)) (q (w 0x2cce13a82891665 0x1f8a587c299161d 0x1a343b1833716ca 0x2d9e44a830d098e) (w 0x6a40d582ad0bf9 0x4c5ae82971642 0xc6c5738aff001a 0xc3413882751666))) (q (q (w 0x2dd6031852a8bfb 0x17f25bbc337005a 0x1a642cc87e300c6 0x1a5c2fb868f0f2e) (w 0x1a343b18337005a 0x2d9c44a830d098e 0xa7c2c681268bfb 0x2c223f1c27104ea)) (q (w 0x3bc1588b5b0b9a 0x6fc0c6831d063e 0xa5a584c275061a 0x8ac156881b0276) (w 0x150c1a685cf06f6 0x6fc18680ef14a6 0x6425b3c3190c5a 0x245411781130312)))) (q (q (q (w 0x93c5ad84e113ba 0x2d9c529831b0a86 0x9c413a846b1612 0x17dc34787970b96) (w 0x5cc186868d0d2e 0x15044c385370cee 0x3bc0df84cd0d32 0x46c4e3419181d2)) (q (w 0x2776278840a88d7 0x2de603e80ed0319 0x2c265bc81731611 0xc6c12282890f61) (w 0xc340c88b670356 0x17dc2cc85cb0bc2 0x1ec5bc85370d2e 0x150434787971612))) (q (q (w 0x1a3404980950d32 0x2cbc14f4191899a 0x64458b8b5f09de 0x14dc1868769101a) (w 0x1a3c3cb8b790a5a 0x24c04a86990a82 0x206a0c8c271099a 0x2cd418d47b18276)) (q (w 0x834117859e9613 0x17340d48543048a 0x3a4525846b01ba 0x2cbe2b781bf101a) (w 0x1cea5b3c2b309dd 0x2df63a18b7b8972 0x9125bfcae71075 0xa2459c8b8183e2))))))))) (q (q (q (q (q (q (q (q (w 0x5cc2bf8ae70636 0x24542708b5a9707 0x93c59c81ef0a86 0x15fc072831b0512) (w 0x5cc13a85cd1706 0x6445898aff04e2 0x1e5c3b183370d22 0x1a642f085990d1e)) (q (w 0x13343468093012a 0x138618685fd112a 0x2bfc186827116fd 0x24c04a868f0f2e) (w 0x1d8c19b81911626 0x225418684cd0d1a 0x138627086910bfa 0x138400a80e50635))) (q (q (w 0x1d8c19b81911626 0x1e5c34888950d1a 0xc342fe84cd0d1e 0xa1c4ed83d881cb) (w 0xc343b18337005a 0x644505831a8323 0x1a3c3cb86990a82 0x225401686970f36)) (q (w 0x1a343b1833704e2 0x276a0c8c30d099a 0x2dcc5ad44e1805a 0x6460c880e48bfb) (w 0x1c0438489bb0e09 0xf5c52549bb8e16 0x2cac13882970b52 0x51419b81ab1376)))) (q (q (q (w 0x17842cc87630bee 0x1a3434b800d0026 0xc342658aff0d32 0xd8c1ab83550d22) (w 0xc64072836706ca 0x2bfa348c1911626 0xc6c1ed801501b2 0x1a3c34b87970f36)) (q (w 0x1a444ddc30d0996 0x1a4607281911626 0x166a004c0090095 0x160c09381f10d4e) (w 0x234c47586630ac2 0x6ac0b28181005a 0x50425584a307de 0x4c580885511a2))) (q (q (w 0xd8c1b38aff001a 0x2c4c34880e506ae 0x1a642cc88950322 0x1d8c19b868f0ebe) (w 0x12e18684cd0d1a 0x2c4c02589bb01c9 0x2c5c523404b8322 0x236418d83d904be)) (q (w 0xcdc016804b06ca 0x18c3cb87630f36 0x2254347868d0d2e 0x1a44072830d099a) (w 0x1c5a025c1911626 0x1cd2072c78b097a 0x24520c8c5150a26 0x9dc2fe45618382))))) (q (q (q (q (w 0x12f438945838676 0x39428986d48b37 0xd5436c85fd8b36 0x1a3c3cb830d063a) (w 0x11240cb4691899a 0x1cd601282948d4f 0x160c19a88d193b6 0x1d3c353873907a2)) (q (w 0xac434887530e86 0xc7418f834f06aa 0x1e5c34c8541061a 0x17dc34687630d1e) (w 0x17f22c1c4cd0d2e 0x9dc5ad469186aa 0x2aac0a048d3849e 0x1124295802b004a))) (q (q (w 0x16140e78b709377 0x9dc1a882d10a86 0x26ec19d88d314a6 0x1d403e8763061a) (w 0x1b440728b63049a 0xcea4edc07b0322 0x93418689bb11a6 0x276c1d1859b0daa)) (q (w 0x1d8c18686910636 0x166436c807500fa 0x1a3434787970d32 0x1b6c0258583099a) (w 0x1a460148b228b07 0x133434782550c19 0xac01281409377 0x160a348c6910676)))) (q (q (q (w 0x158412245839376 0x2b5c315837b130e 0xac42b0c5a90b4e 0x26ee18e831f16d2) (w 0xe414a8ae105f5 0x16844e9860b11a6 0x276e03a829f0b52 0x91412381a901b9)) (q (w 0x276a505c0e915ae 0x14745a249db849e 0xc6c1aa86cf0d86 0xcc418b84c513b6) (w 0x1a5c2fb85990742 0xeb41d789bb00f6 0x1e5c2c1804b0752 0x1a642f085410d1e))) (q (q (w 0x291e36a830d099a 0x294e0ce81a11635 0xa3c13a84c10e91 0x276c18d8b0d055a) (w 0x26ec03d8a470e36 0x15042cc85e1061a 0x17dc34787970d32 0xeb41d484cd0d2e)) (q (w 0x160e2c1804b075e 0xeca4ddc52d0ccd 0x124431783d10ac2 0x2da4158809d0b42) (w 0x2bf418e831f069e 0xacc24845618356 0x27fe4ff8b0c93b7 0x1b6a523cb4b0db5)))))) (q (q (q (q (q (w 0xd2c4ff4ae18a2a 0x276c14f49ff95fa 0xacc04e49db8d42 0x3a430283d50922) (w 0x16644ed89d30d22 0x6ac57e868d0ec6 0x1e5c34a867f0ac2 0x1a642f085410d1e)) (q (w 0x276e1d1830d099a 0x276c18d83d30c09 0x133434787970356 0x140c12249db861a) (w 0x1a4257fc1ab1356 0x16a42ba89d31416 0xeb457f82ab053e 0x276c4ff8a470636))) (q (q (w 0x6ac57e856100f6 0x16642f0804b061a 0x1a3c3cb86990a82 0x1a5433f868d0ec6) (w 0xa522b0c583099a 0x70c29b45838072 0x180c0ea825f1396 0x180e077831d063e)) (q (w 0x70c4edc2cd14e1 0xc7c0ea860304be 0xdea301c0ef061a 0xc6c473834b14ba) (w 0x274c296862d04aa 0x180c03d807d00ea 0xc342b080ef0d22 0x1a642a085990096)))) (q (q (q (w 0x1d8c347875f0f2e 0x1aa2b0c4cd0d1a 0x24c19d406b8126 0x8ac3d8829494e3) (w 0xecc2e782cd0592 0x150c50583510c72 0x2034074846b0b66 0x1a5c2fb85cb0bc2)) (q (w 0x5cc4e9807b0d1a 0x169403a85250ad6 0x2de418681bf13c2 0x15ae26686990a82) (w 0x16cc2a1820d0b9d 0x6fc3ef881b083a 0x1efc281841c841b 0x15ac02545cf8236))) (q (q (w 0x93c18d456b8ac2 0x1e5c4e983a71402 0x1d42968a5d0d1e 0x1a642a08b790b4a) (w 0xc3426681bf13c2 0x15ae2b0804b0ad6 0x15842b580ef1019 0x158626686990a82)) (q (w 0x15ae14f8afd0885 0x149429b819d0cc6 0x75c0768b690c6e 0x248231bc1d30386) (w 0x16a43db8039122a 0x198c0ce85288f63 0x9401584430286 0xb24169833b1356))))) (q (q (q (q (w 0x18dc3d8c7b1059a 0x74c25381c109d6 0xc741a7836f16d2 0x1da434c85410b32) (w 0x1a5433f868d0ec6 0xc34266868f0f2e 0x14ac5b8833a8c6f 0x73c34882d10b0a)) (q (w 0x248603a807d061a 0x1a4429689db16bd 0x276e03a807d061a 0x16640e789210636) (w 0x1e5c34687630d32 0x18dc18684cd0d1e 0x13bc159856a839f 0x231c48a8b1713be))) (q (q (w 0x1a5433f868f0ed2 0x5cc2b5c66b099a 0x73c03a807d13a6 0x1ec2490c6370632) (w 0x231c58b84ef0566 0x1da434c8599061a 0x19fc34687630d1e 0x3a43d8c4cd0d2a)) (q (w 0x1a642cc87630d22 0x133434683191242 0x12c2b08637061a 0xb3404b833a9243) (w 0x1c14f855b1417 0x1d403e830d13a6 0x9dc01c8292800f 0x6740d58b2895ff)))) (q (q (q (w 0x2b5c1d94b1386de 0x16843178b13048a 0xdbc1a583650b52 0x174406e89189627) (w 0x17462d181590ae6 0x199e22185b10ccd 0x174426d8ac30a86 0x50c20e81a9033a)) (q (w 0xcec4d580250056 0xb3416482d3075e 0x1a642cc85e11626 0x1f7c3b1868f0ed2) (w 0x133434686950cfe 0x24661b78365061a 0x199e2a1866709d5 0x276c0748919000d))) (q (q (w 0x248418d834b06de 0x16640258637039e 0x21dc34687630d32 0x133434787970ac2) (w 0x276c41d41cf861a 0x73c07786910c06 0x15042cc804b061a 0x1a3c3af87970d32)) (q (w 0x1584266868d0ec6 0x180e08d841c839f 0x172c2f08365165d 0x1a34347879710ee) (w 0x169403a852d02e6 0x2de418681bf13c2 0x18de26686990a82 0x5cc31b856b0635))))))) (q (q (q (q (q (q (w 0x12c2d2807513a6 0x2de434787970ac2 0x6fc4f086990a82 0x2a9c0e7830d099a) (w 0x1a642a081cf037e 0xa2459641cf899a 0x1a42b0c33b1436 0x2cc419d456b8a6e)) (q (w 0x1df43b180970766 0x21de50686ce8c6f 0x168431785570c6d 0x5042d4858b1642) (w 0x18dc1e982468c6f 0x5c00881cb0412 0x15fc2c5856b0006 0x17843b185a9053e))) (q (q (w 0xac41a786990b32 0x1a3c3cb831d063e 0x2c820e5c30d099a 0x5c00882098b12) (w 0x1a404b852b0ab6 0xb34169833b082e 0x1f7c3b184ab0396 0x1e5c18f86990b32)) (q (w 0x72e18684cd0d1e 0x160a2b5c57f164d 0x15ac2d482cd0592 0x72c00280010d22) (w 0xc7418f834f0562 0x1a5c2cc87970bee 0xc3426686990d1e 0x258c0e7804b0ec6)))) (q (q (q (w 0x15ae1588a188397 0x1b6c2fe81ab13fd 0x39436d458386aa 0x6445a9873881cb) (w 0x1d5c4d580e581ca 0x15ac16482d30db2 0x1e2c36a456b86aa 0x18122c4c6d106aa)) (q (w 0x147436a463781ae 0x18de0d486369233 0x162448cc9190d9d 0x13fc22e8b4c8b13) (w 0x2740b481449243 0x24844d5848d051a 0x1b62490c5a90356 0x15ac1d789210b12))) (q (q (w 0x72c34686990b32 0x12c1a786950cfe 0x1e5c18e831f0562 0x72e18684cd0d1e) (w 0xb3416487350675 0x2ce4015833a8ad7 0x15fc13b85898072 0x2486000856b0b52)) (q (w 0x17f44edc1ab0c09 0x17f61aa83d30db6 0x13343478797063a 0x72c1d486d9061a) (w 0xdc44ff41cb8096 0x39607287569637 0x160c591c0b70c09 0x1a5433f80e50356))))) (q (q (q (q (w 0x15822c1c355099a 0x1586031857f0b16 0xc342958b330675 0x39c4ee4b27802a) (w 0x1c5c44c8b270d22 0x9341868191097a 0x3945a480730eae 0x2c9a072c6db0db2)) (q (w 0x1cc25c87151122 0x14543f484bd0dc2 0x1d8c34c85990d9e 0x6ac36d84cd0d1a) (w 0x160c18d8b3f01ca 0x1e5c34c8599061a 0x133434687630d1e 0x158459340e58db2))) (q (q (w 0x5412789210b52 0x2c8c4ff4561861a 0x160e0d585610636 0x1d8c34c85990ac1) (w 0x133434b85f70d1a 0x2b9a3abc3af075a 0x6a435e4ae780e6 0x283406a80e30c0a)) (q (w 0xd541988317098a 0x133434787970636 0x24641d086cf061a 0xc342c180e50eae) (w 0x1a3c3cb86990b32 0x1a5c2fb868d0ec6 0xeb426686950cfe 0x12c36c80e5075e)))) (q (q (q (w 0x1582072c1cb039e 0x160e3b183a3074e 0xc342c185fd0635 0x1a3434b85f70752) (w 0x1a642cc868f0f2e 0x72c07286d9099a 0x150a072c1cf0096 0x12e43a241cb8a02)) (q (w 0x6445be878b0b07 0x112421084048bfb 0x1d0c3a587578e9e 0x6ac57e49198bfa) (w 0xb3416986031232 0xf1a506ca191233 0x2c6448a43c78126 0x440a281a10356))) (q (q (w 0xa7c33a8537002e 0xf1c1d789210b52 0x172c506823114f6 0x1f7c3b186990b32) (w 0x1a5c2fb868d0efa 0x283612686950cfe 0x72e0e381cb078d 0x17340e582570a6d)) (q (w 0x440a04b23861a 0x2ca650e8537002e 0xac41aa834f1419 0x1e5c186831d063e) (w 0x283636c84cd0d1e 0x2ce2595c00d052d 0x25408c833b0052 0x1b1a2bcc57905a2)))))) (q (q (q (q (q (w 0x2aec2fe4b2d839e 0x13cc21882871436 0x39c4ee81e4965f 0x24540a289dd96fa) (w 0x5cc2d98543038a 0x54126806f0a6e 0x1cc25c86e69663 0x14543f48b2f1662)) (q (w 0x1a5433f86990b32 0x1a343b18a1b04ee 0x1fa6144830d099a 0x12440a284311555) (w 0x1d2c3a187570356 0x2aae25c87328eaf 0x286c14487570fd2 0x16641868335050e))) (q (q (w 0x19fc34687630d32 0xd4412684cd0d2a 0x150c0f68abc8eaf 0x143a0f6c5b30bfa) (w 0x106c22d84ab11c6 0x4fa3f4c11b0c06 0x7140f7891513ba 0x1fa42d981ed0a86)) (q (w 0x93403787df0a2a 0x5403181730a6e 0x12440b4813e91c7 0x12ac14681ab08d6) (w 0x1fa420d8b390322 0x102a0c8c0150236 0x7bc22989150ff6 0x7b42a1839f038a)))) (q (q (q (w 0x238c39881910b66 0x178402583a1062e 0x1f7c34c85990b96 0x14dc12686950cfe) (w 0x73c51480b302e6 0x25403185250aee 0x133434687630676 0x1d5c36d8015061a)) (q (w 0x646025834906a2 0x12c0c8824f1431 0x24641c886ce8323 0x1f7c1268191058a) (w 0x133434a867f0d1a 0x12c0e780e5141a 0x2c6c50c4191965a 0x10620f6c34b0356))) (q (q (w 0x7dc0fc84ab045e 0xdc43da428d8236 0x7b414685fd1432 0xcd41d986330bf6) (w 0x1f7c34c85cb059a 0x133434a867f0d1a 0x2d820f6c34b06aa 0xecc317857900f2)) (q (w 0x18c1a586990b32 0x1e5c18d81ed0676 0x133434687630d1e 0xa3a146ca0d061a) (w 0x7b4146839f8592 0x1e5c18681910636 0x133434b85f70d1e 0x2cb402581cf01ca))))) (q (q (q (q (w 0x7e408c85368323 0x172c11883c7166e 0x9120f6c4cd0d32 0x2af4296817314a6) (w 0x15e433681ed012a 0x16642f0830d002a 0xf1c346877d0ec6 0x29ec34c85cb0462)) (q (w 0x68429841ed899a 0x11b4510866d16ba 0x4640898abd15ce 0x7d40fc8979038a) (w 0x2dc123428d8462 0x15c406e82468833 0x16c42a184df02b2 0x6840d481ef0cde))) (q (q (w 0x4c5ae8141033a 0x2af420c8a29001a 0x29ec0f6831b051a 0xc341d78231078e) (w 0x1a642cc85cb0bc2 0x1a343be868f0f2e 0x1b62235ca0d099a 0x73c072846b0322)) (q (w 0x7142a141918096 0x15c6272819088d7 0x1fa2fdc2750c05 0xf7a2feca1d1202) (w 0x14dc06c829f0556 0x2482337c0151442 0x73c186866f049e 0x1a343b186990b32)))) (q (q (q (w 0x133434b879b0bee 0x15c402583a3074e 0x93c27147578632 0x1941e3833b0456) (w 0x172c18687570126 0x133434687630d32 0xe8c1d484e501ca 0x292a3abc04b0ae2)) (q (w 0x1ed61e983630b52 0x178418687570636 0xe9c34787970d32 0x39426685710746) (w 0xc723abc04b09ca 0x178418687570f6a 0x133434787970d32 0xe8c1d384e501ca))) (q (q (w 0x3f22b8c5710096 0x2c5c2b0475782d2 0x1a5c2fb856b01ca 0x1a642cc868d0ec6) (w 0xc3402581cf099a 0x150c14483f08ad7 0x2c9c03180650676 0x1a642cc81cf061a)) (q (w 0x54266868d0ec6 0x73c025856106a2 0x1a343b186990b32 0x15ac26686970bee) (w 0xfc45ba8b0287e3 0x543b1804b0ad6 0xfc618684cd0d1a 0x16742be82cd0b11)))))))) (q (q (q (q (q (q (q (w 0x403f854b0a9e 0x28622b5c763000a 0x1941668ae305b6 0x1d8c5ba8a210676) (w 0x168429a8a0a85b7 0x4c59085850b16 0x1d8c16d8003001a 0x68c52f42db8ad6)) (q (w 0x7ac5ae8a310a0e 0x72c2a18a21038a 0x16c408c81130cea 0x2d7c2a985fd0b52) (w 0x2d1c26b837306de 0x172c34781cf061a 0x1a343be86990b32 0x44e025834b099a))) (q (q (w 0x1fa0e5c4db08d5 0xa7c2a98a1b00c6 0x15f4512446b802a 0x28842a786911122) (w 0x16640e7830d00fe 0x133434687630d32 0x2ca408d8b228a6b 0x15f61b280ce8a9f)) (q (w 0x153a2c4c09f03f9 0xc345a385a91242 0x12c1d783ad039e 0x16642e5836f0d1e) (w 0x17dc34687630d32 0x15822a7c4c70d2e 0x1d8c34c8599039e 0xe9c34b85f70d1a)))) (q (q (q (w 0x26e4266804b0746 0x25cc3d847e9861a 0x73c03980d90cde 0x1a5c3cd86990bc2) (w 0xd9402583a3074e 0x26e4266868f0ed2 0x46433747b1861a 0x13ba08cc3c703f2)) (q (w 0x245414481450eae 0xe9c52e85a90af6 0xcec5b388c70746 0x543f487b11452) (w 0x12c18683651372 0x1da434c8599039e 0x133434687630d1e 0xacc4908b268513))) (q (q (w 0xdcc18d8b1709de 0x73c025830d00e6 0x1da43cb86990b32 0x17dc34687630d1e) (w 0x286a2bdc4cd0d2e 0x1d8c1f8853500c6 0xc6c00a857b0d1a 0xc34266868f0f2e)) (q (w 0xcec1668a1887e3 0x73c1868a5b0a6b 0xa24266868d0ec6 0x1ec61b7804b0696) (w 0x1fa604b89f50aad 0x6ac59282cd0676 0xc5ae819d0342 0xd2c1b7856b0f62))))) (q (q (q (q (w 0x73c025830d07e2 0x1a3c3b486990b32 0xa24266868d0ec6 0x7c409f43f18af6) (w 0x24543ab82450f63 0x14940b9833b0aee 0x129c1d989e1059a 0x2c5c27684ef0c5e)) (q (w 0x1e41b988c70af2 0x73c025830d00e6 0x1da434c85990bc2 0x133434687630d1e) (w 0x2862317c3f10512 0xa2458b84ef0566 0x28a419d82cd0ed2 0x1a3c3cb831b002a))) (q (q (w 0x1d8c1f8862f039e 0x12c18684cd0d1a 0xc3451485348eaf 0x13343468763039e) (w 0xd2c31783f10512 0x1fee3ab836f0096 0x136c06e85731229 0x7bc0f88667048e)) (q (w 0x2c94166833b1123 0x6840d481ab0236 0x1fec5ae8901033a 0xc34317875706de) (w 0x1a642cc85e10096 0x1a343b1868f0ed2 0xfc61f88289099a 0x15ac3b18a5b1435)))) (q (q (q (w 0x166426b8add05b6 0xa242bd868d0d32 0xfc418681cf075a 0xb6e266868f0096) (w 0x6740d081ab1649 0x158418d82db16ba 0x1a642cc81cf061a 0x1a343b187690f2e)) (q (w 0xeb414486970bee 0x135c56e804b075e 0x15ec266868f07e2 0x29ec089831a8513) (w 0xfc41d7828903da 0x1e5c0e7804b061a 0x1742089c4cd0d1e 0x3720f6c19d0352))) (q (q (w 0x15fc2b98289807a 0x3f609f814301fa 0x181407e81871381 0x199c26d81ed048a) (w 0x4f406e860481fb 0x19ac2ba8295007a 0x107425184eb0886 0x3f63ef80fd082e)) (q (w 0x174c2b98ae901b9 0x68412286050472 0x1a407e815502a6 0xb4c19d89ab0a56) (w 0x248450c82cd0592 0x178434681cf0ec6 0x17dc3b486990b32 0xd3c34a867f0d2e)))))) (q (q (q (q (q (w 0xdbc3bd857d0096 0x1e5c1868113063a 0x1fa207ec4cd0d1e 0xcec0ce81a10356) (w 0x5c0088b59028a 0x1dec2be87690006 0xc741b7831f1242 0x44c1a786970bee)) (q (w 0x1a343b1868f0f2e 0x73c26686990b32 0x5120a9c30d0096 0x6840b486050512) (w 0x2d1c2ba8b1309d6 0x54c07e83af09ae 0x1da434c85990bc2 0xc743bd857d0096))) (q (q (w 0x1a3c3cb830d0226 0x8bc2d140fd899a 0xf406e8a4a82a7 0x15e40b98a230ada) (w 0x17dc490877b0bc2 0x73c34c85990d2e 0x2864166833b0126 0x15f41a7831f0a9e)) (q (w 0x1e5c089831d06de 0x1a343b1804b0d1e 0x7b607e830d099a 0x5040d081a91121) (w 0x7b400b8011028a 0xb4c19d86031356 0x153c50c82cd0592 0x1da434c85990bc2)))) (q (q (q (w 0x19fc34687df0ec6 0x15f41a7831f0d2a 0xc3418e836f0ef6 0x3f4266868f0f2e) (w 0x19ba07ec04b0226 0xc6c15580731242 0x3641b383df063a 0x1a642cc81cf061a)) (q (w 0x1a343b1868f0f2e 0x133434b879b0bee 0x64402583a3074e 0x194271411381fa) (w 0x1d8c19d83a911a6 0x28a408c822b0d1a 0xc7418d8113002a 0xe9c3478797061a))) (q (q (w 0x1e6c0c8804b0746 0x133434c85cb0d2e 0x93c07e80e5039e 0x1a3c3cb830d0636) (w 0x12e43a44119899a 0x2ca20f6c7530236 0x7b42fe831f1242 0x4641b18a010aa6)) (q (w 0xe9c1d483a30226 0x17dc07e80e50322 0x172c2cc87970ec6 0x1a64347868d0d2e) (w 0x12c1868571099a 0x9419d40e5839e 0x237409f40fd8286 0x1e5c41d411396aa))))) (q (q (q (q (w 0x46618684c70d1e 0x61c4ba419181ca 0x135c464813f0316 0x21541f78b2083db) (w 0x1fc000800d0026 0x72408985a28513 0xfec27384410a86 0x2baa089c3ef0fbe)) (q (w 0x3943478797061a 0x18c29a41c9899a 0xb3408a80fc85b7 0x15442ce8529122a) (w 0x3f603f8a210a96 0x1b6c36a851710ed 0xd3e12a80e4822b 0xfbc08988fd07f1))) (q (q (w 0x9140c387e28227 0x1d8c16d43f1827e 0x161c14442db8696 0x8242ad42898a9a) (w 0x1a445108097001a 0x3742a482468413 0x50c40881a911fa 0x3f4015802502ae)) (q (w 0x82400980eb1442 0xb34169833b0f02 0xb6c144856f16be 0x73c186834f063e) (w 0x1e5c34c85990bc2 0x1a3c46c87690ebe 0x1a343ef876301ca 0x6441a581c9099a)))) (q (q (q (w 0x2c641f841578096 0x7b422084331462 0xebc2d4867507fe 0x23f440841c98696) (w 0x19419d81130392 0x141a7831f00c6 0x1a642cc85e1061a 0x1d8c3b4875f0f2e)) (q (w 0xebc2d4868d0efa 0x6441a580e511b2 0x1334347804b02ae 0x1a441fb84ea8227) (w 0xa2418f825f0a5a 0xebc26b85ff0226 0xc340c8834b02ae 0x1a642cc81cf0096))) (q (q (w 0x23643b4875f0f2e 0x1a343b180e50d1e 0x39418689f7099a 0x44e266868f0f2e) (w 0x23d20abc9cd1431 0xb3412a815701d6 0xc3404983c70676 0x23643af86990b96)) (q (w 0x132434687630d1e 0xd2c1b280e50226 0x2d3c36d41c98096 0xc340ab80a483db) (w 0x132434788d90096 0x14c2052c0e50226 0x3742b68563159a 0xb3419d81f1048e))))))) (q (q (q (q (q (w 0x24040ce81a9014a 0x12ac1f78a211602 0x17840e783fd0d22 0x1d8c3af86990b32) (w 0x12c1a583650d1a 0xd3c18f81c906e6 0x13243478797061a 0x10cc22084e70226)) (q (w 0x3f2052c19101ca 0x29400988fd038a 0x1a642cc81cf0882 0xd2c346876311b2) (w 0x6440e483730096 0x1e5c186834f063e 0x39408984c90d1e 0x1da43af834f1022))) (q (q (w 0x29607284c90d1e 0x2c7a07ecae7063d 0x247c55a88f110aa 0x1a642e5830d07de) (w 0x1f7c347875f0f2e 0x44e07284c90d1a 0x13e4160817b08ad 0x55e11080c508e6)) (q (w 0x5ee02583a9148d 0xe8c0bd87b50321 0x1a642f0804b074e 0x29436c417b899a) (w 0x96c3eb8b1c8393 0x1b3c1f98b0d0d86 0x6ac48382448413 0x1af407189850daa)))) (q (q (q (w 0xc3436782090c6e 0x178405280e50742 0x19fc34787970d32 0xd540bd84cd0d2a) (w 0x12c1d781910696 0x1b1c0e48a47026e 0x56431941c9839e 0xd2c08981ec82b3)) (q (w 0x44e0e4804b0322 0x2c34514801311cd 0xc6c18f828d0832 0x8c453d83c7069e) (w 0x72408983ad075e 0x1e5c3af877d02f6 0x1a342f085cb0b32 0xc3426686990d1e))) (q (q (w 0x29407281cf0096 0x28fa052c6c50097 0x13240df825b13c2 0x1b6436389b90afa) (w 0x6fc4f040e5861a 0x286416488c28227 0xe7a0bdc4331582 0x44c4e94191859a)) (q (w 0x73e3c38a1a8393 0x290a104c2f30c7d 0xa6c1d9425b93be 0x90423c425f8532) (w 0x722146c8090513 0x25446b41c9861a 0x8bc1e387db0a5a 0xb6e4b985a28537))))) (q (q (q (q (w 0x96a1a7c83b0da1 0x1b1c0898075037e 0x12c36486d901ca 0x150406783a3074e) (w 0x131c347830d0d32 0x96e46382da81cb 0x236c4e7429b8536 0x8bc235812485b7)) (q (w 0x1fc00283c7143a 0xe9c52e854d0b0e 0x1fe06c80150746 0x96c3028183048d) (w 0xe7e277871a84b7 0x1b64364807f0535 0xe8c1d38a5d0b52 0x1e5c18d80150ed2))) (q (q (w 0x1da4277407f861a 0xc343cb831b0566 0xfc625381d08537 0x1b62235c4ed0db1) (w 0x12c0e6807f0536 0x1d8c34c85cb0bc2 0x33c263868f0d1a 0x7fc052407f81ca)) (q (w 0x138e25e86da81cb 0xfc511407f80fe 0x5cc2a2825b01ae 0x18c51480950a4a) (w 0x12c12dc2cd0676 0x152658b8a188a6b 0x1da434c85e10a69 0x1a5c2fb868d0ec6)))) (q (q (q (w 0x1a3c3cb831b002a 0x1524067830d098e 0x93c0e6807f0d92 0x131c34787970636) (w 0x108c2044535861a 0x14d629a86d88a9b 0x103420b84230e29 0x286438982cd05a6)) (q (w 0x128c0e880e707ee 0x10c42768b17094e 0x12c37786ff073e 0x1da434c854100fe) (w 0xc6c126868d0fbe 0x14d4263868f0f2e 0xfdc521439f861a 0x6fc27789df03a2))) (q (q (w 0x1a642a080750226 0x1e5c18d831d0ed2 0x96a2a7c30d0d1e 0x153c2a4804b061a) (w 0x178403f804b073e 0x17dc34687630d32 0xc7418d80150d2e 0x1a3c3b4830d0f2e)) (q (w 0x131c347829b098e 0x290c0b1824484b7 0x8340f8829b83a2 0xb4c19d88ad07e6) (w 0x1d8c1868a19059a 0x18e40df825f0096 0x41b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,56826423871573004819561890274923945990),(4,918828891648401543),(12,515044718053547161499015979150),(13,564567155771003225575670390932),(17,9335174030110970650836),(25,117661570228361),(26,126457663250599),(37,66526292647977),(38,1585320401457291293),(43,68010157747887788702957702),(53,1062178850868946647605405974547),(54,118209647976595),(63,623959865427698486602705330261),(77,117110270566547),(78,37480722248671019093557292),(82,92367097618517),(83,1270064577169817627),(103,544986138285875220),(105,8191183131675536392342),(114,6826119565518266097749),(126,841827337375680457645301669894),(132,828761848849604741),(134,71335183677941553137254565),(135,68629144009654251201440942259461283910),(137,13909236889828251312135),(138,41210631961205089944812368298127523936),(140,544991086423760981),(150,8892371076208741654664),(163,846776247627620500),(164,846776247090577545),(169,1819488887966720044),(171,631425893006340754539971584148),(172,192968183365676),(184,8707908163811224748200),(185,222652312633348),(186,1080994217999302821),(189,7708226811342324313823817308561484),(196,1396146124410445839),(198,1387138925356941332),(200,180326282944580),(201,1612345298226036774),(202,1139542110049312935),(203,1139543212715417820),(210,66523473641489),(228,123626574292487310632460309),(229,15237573608719084118071),(231,1535784103621312534),(246,1032294),(253,255041945254946268964603609110),(256,9187437916045448609949),(258,136351858475049),(260,544997683829112864),(261,162181857787948),(262,11403060053833969745695073687681192222360664832955561343809645449264119814),(263,15385134030717125541914),(266,1148517422460141725),(270,103915996954781),(275,1135011021691650204),(301,5111617868380296374121804885319765),(307,8449599696438547423365),(308,824258248953725061),(320,1085494518219399313),(321,38388006895682650913808439),(322,1139534415280120004),(324,1153061708514443439),(326,77380661434357070828118197),(333,6491133674458167455261598349934598),(335,224306412503116),(348,29319882602901320300142598),(350,68916889244796382031904925),(360,216055242866692),(362,224854020571180),(363,1860056472676393039),(364,1153061706366836926),(365,886453927976544622506294968343),(367,8154420226473410658320),(376,12987070831176427241489),(378,1585320401322639377),(391,1531277205727518788),(402,8560320693827206938773),(404,118761551667348),(405,279253416822439958),(423,1531349223806246994),(444,29017651170518961356374044),(452,139102919516317),(456,139103322218702),(457,77380144799411770892746909),(462,139103053660317),(483,1396163717401862163),(501,77380144799408473029337248),(504,169333045501988),(524,1441203012210237461),(554,1139538264442904740),(565,208924121710684),(569,1148557009375428796),(572,9445881516150320775343),(599,1878068121400131634),(624,93090719587569162049200151),(625,1499262),(658,213856219611140),(659,3481897),(660,213858904293420),(661,243207025469734916),(662,218254266122244),(663,563000536660877332),(664,216057927548972),(665,128452426897000134244352014),(666,5111617885003063287311103456632917),(667,224851335888900),(668,15385071001765033975876),(669,99516339626118),(670,9445818464107210014801),(671,31131795439656287464644612),(672,3547445),(673,1860053722890649650),(678,1040457421158686884),(682,3186967),(684,3252503),(686,1607847196626649136),(687,3350807),(691,3350811),(692,3547421),(698,3350817),(704,3350821),(705,140203839586406),(707,3252519),(708,855785096552431751),(710,3350823),(713,38387195049768031000723464),(714,38388006967749042118557776),(715,4169401048307872350216),(716,3547433),(717,140203034181686),(718,213861052039244),(719,217707194990636),(720,216060075294796),(721,222105241501740),(722,66524144902164),(723,220458121805900),(724,222657145061452),(727,3350833),(728,218259904036963),(729,224307217989731),(731,4169419053361137000486),(732,8191210155471317213334),(735,2140029502323630850052),(736,3383607),(738,3137847),(741,3547447),(742,222108194734179),(743,7261870199318850177467665080557609),(746,3350847),(747,9445872508950864920789),(750,201766424133708),(752,3547457),(753,3219821),(755,3252549),(756,3318085),(758,3318087),(761,3023177),(762,3481929),(763,3514697),(765,13208364209365737463849),(767,217709342736460),(768,3318111),(769,13208364209364596613161),(770,8120565792),(771,13134568224770857803817),(772,33853465129440271045066768),(774,1878056574514536489),(776,1535784104560877606),(777,201764276387884),(779,14020088513049064480837),(781,3800484190580992409622),(783,3449175),(785,32644723813297375276466196),(794,93089243672388033121927172),(799,544988887400448032),(800,1544768760739938326),(801,1153060608734363821),(802,9445872508401713119436),(803,8120680480),(804,7220787912409933663545093641322532),(806,3514711),(807,196271215165548),(808,3481957),(811,31133566412661804285370376),(813,3449191),(814,3481959),(815,1612356293946564678),(818,14648255077280829849604),(824,1139547611097506012),(825,77380144799411771899838671),(831,3481969),(832,38386863152510234679238678),(835,140200551858348),(836,544997684566949905),(837,120960574455877),(840,103374078441400680801665031),(841,16107307089),(845,1477242806694608904),(846,126037453499358650271760469),(847,1720444883154198590),(848,1837530776884428881),(849,544961945942671368),(850,563017030878871584),(851,1139543212245655772),(852,1040433780048076967),(855,3137877),(856,13208364209366676987945),(863,33853944789827131569438764),(864,15053047628335000698926),(888,9371909852130196578344),(922,1477224662940442631),(938,1540287703718486098),(940,1720444885033271358),(941,1540282755446382614),(942,1720444882952806462),(943,3416421),(944,3023205),(945,3383639),(946,188570942341128),(947,108210298300744259275636758),(948,3416445),(949,4612194980717128286240),(950,51510160846302823079829717666335080452),(951,14093884496544566927422),(952,7464798320402966199083217124196384),(953,1860056471401062422),(954,12655038445049581330454),(955,1540282755446104086),(956,1396149973036736534),(958,3383679),(959,130300248989713),(960,1612349146651205702),(961,3137657),(962,77380144799411771631329440),(964,563017030140674077),(965,1153060609002873052),(966,192970331111500),(967,2892119),(968,1544781406935744532),(969,2941271),(970,107606942186586264648056868),(971,3416405),(972,2892117),(973,3514721),(974,436900847075852320),(975,1445708813008764960),(976,20737146928),(977,1715926989540073554),(978,115465033918161135642271766),(979,66524010659876),(980,1720444884831944759),(981,1148557008301686972),(982,103366442385460),(983,571987392601571360),(984,89462835188960216867962903),(985,38387564232372776082063408),(987,3320765255823988736044),(988,959366236432547972),(989,544965795038658580),(990,38387195238940657773371433),(991,11437445230550093045801),(992,1153060607593193629),(993,1139529467276009620),(994,121510330744989),(995,3416373),(996,3136315825087020679188),(997,25692699239113973116993556),(998,1616862093402554430),(999,3800484189481279455252),(1000,7010591510958125162646),(1001,3514709),(1002,138544975421525),(1004,13909417040410885677094),(1006,9335065929974743072916),(1007,3383655),(1008,2941285),(1010,77380587521269540660576461),(1011,13134545706772720951337),(1013,2793593),(1014,115465033918152339079282710),(1015,3121529),(1016,53198639728292136364343429),(1017,21476155440),(1018,136901613240372),(1019,1396185707164614694),(1020,33854018585810625662386222),(1022,3137879),(1023,1724930340168548422),(1024,3449161),(1025,9664012297),(1026,3320765255821304053764),(1027,122060556427421),(1028,139100905971886),(1029,100615448477828),(1030,169328482099236),(1031,178676679950412),(1032,14021128846213328445508),(1033,114861087508182335874703396),(1034,12618144956902162448454),(1035,7674638247921714266145),(1036,108210298332287599078989862),(1037,1396149973036736550),(1038,139100905914525),(1039,12618144958002345205830),(1040,10920927384338698674214),(1041,1711437685778645084),(1042,1396185707164639270),(1043,23689936928),(1044,136901614182452),(1045,1540282755446382662),(1046,279252317310844960),(1047,279252317310812180),(1048,1585329197751697440),(1049,38386973855493775927328800),(1050,26297162157928486757777430),(1051,1711436586065731629),(1052,945901042652929931547968520241),(1053,1531279404817883218),(1054,1585381974309830688),(1055,1477242806694625288),(1056,140202498285725),(1057,3984951637365066612804),(1058,10920981453922841731110),(1059,101167217877140),(1060,13577366650332836921392),(1061,12618144956902162473030),(1062,945824577910313307724025806892),(1063,1044961021926867077),(1064,1540278906014556182),(1065,572025878327255072),(1067,1616862093603905637),(1068,76473745654672370307825840),(1069,8117553784115428565140),(1070,1720444885033271351),(1071,14093884498192760496183),(1072,990910679572709445),(1073,1612349146651090982),(1074,1603340847750209572),(1075,12987079838376621506589),(1076,77077913344508114605703313),(1077,4612235505416387600413),(1078,945894393560854486646461612094),(1079,1612349146651058246),(1080,15237506057473788264470),(1081,7674638264415596716168),(1082,14093884496544566927454),(1083,633900261706276086064218374240),(1084,9445746396616224669777),(1085,66497856833787026402869393),(1086,38387564200843730533793814),(1087,8781474434586324025489),(1088,38387490413869084560539692),(1089,1612345297018077222),(1090,7748766889280406320438368174661726),(1091,34156213174254881468710950),(1092,1855545176266244144),(1093,68727665008732),(1094,69827377963100),(1095,13209409044479287418887),(1097,544992186069606422),(1098,544987237797502998),(1099,572025880273731646),(1100,1153060609002873020),(1101,8191210148874247389329),(1102,1612349146651205670),(1103,4612231001816760033300),(1104,13577375657532561612848),(1105,1612345298226176038),(1106,208915733127260),(1107,38387453520385336395939878),(1108,1139534415280119956),(1109,1720444885033402430),(1110,1135032458745126981),(1111,1396161518378606614),(1112,887303695062114436),(1113,13208332681418425950249),(1114,1139529467276206237),(1115,13208440776058035019846),(1116,29058531360),(1117,1396183508611162150),(1118,11437229051169969717255),(1119,1657454962584436816),(1120,12987016787981905797152),(1122,1711437685778686053),(1123,208915598639163),(1124,1720444884831576111),(1125,307038147393944828785136803868),(1126,37480832969667857997201457),(1127,14094708658021262041135),(1128,6653392949172609306163152945586199),(1129,3320805793169309999122),(1130,108210298300744259745538086),(1132,1878069770868924493),(1133,1612345298024325127),(1134,1612345298225864751),(1135,4464575992129231691817),(1136,1612345298024915023),(1138,1603340847884836932),(1139,1603336998922854436),(1140,200664764760108),(1141,307042983687456031321362907180),(1142,1720444882952634427),(1143,210015244501051),(1145,1612345298225651719),(1147,7748752081750438496603893685411872),(1148,1711436586065633325),(1149,175930383753248),(1151,14021128846212858257453),(1152,1333088032240345093),(1153,1711436584051941421),(1154,972895727079120967),(1156,14610325770565971460142),(1157,14093884496543492988990),(1158,1720444884026376251),(1159,2941049),(1160,9445872508948650041518),(1161,1148557009375109293),(1162,222105241526313),(1163,572024229194088480),(1165,945824576877196547209141010476),(1166,1531292599561445461),(1169,2941239),(1170,1824027674583752780),(1171,1878047779361161236),(1172,1585335794821480477),(1173,1441185968370745361),(1174,1711436585126035547),(1175,1720444885033402462),(1176,66498484090639526938181777),(1177,1153060609002741965),(1178,959367887847800989),(1179,6493974569610130817159),(1180,544988887534764064),(1181,108210667235642776366735392),(1182,1603350193599430733),(1183,132503634845865),(1184,130307430326404),(1185,108211847827261846859669536),(1186,2990405),(1187,1396172513025081391),(1188,11437445226701466550279),(1189,1612345298024800335),(1190,14462814868921438027822),(1191,7674638256168252850309),(1192,10773389459995748507652),(1193,68727597662291),(1194,544997683829129248),(1195,1585320401456857105),(1196,1914091971422290000),(1197,38387564200847579160395838),(1198,1914091971422060592),(1199,14093884491596093440062),(1200,13209409044479757443110),(1201,3375225),(1202,100615448576132),(1203,12282159236),(1204,1860043277731553318),(1205,1544795152240623686),(1206,120960776314949),(1207,1013430876867567764),(1208,1603340847884836900),(1209,14020966716625668907040),(1210,572025880273862718),(1211,544969643463712806),(1212,115457101791187840623108118),(1213,169328482099220),(1214,120960776315013),(1215,544986138151632964),(1216,15237582615368918777926),(1217,3800484193329906098217),(1218,76473450434700800018350225),(1219,1387155418031472669),(1220,1153061708313141438),(1221,1153061708514320574),(1222,1139540462392541341),(1223,4501446951832146821140),(1224,1139547610023633044),(1225,1720444884832075831),(1226,1139543212447015076),(1227,1396185707164614678),(1228,1396185707164639254),(1229,1950128461331185702),(1230,572025880273731639),(1231,15385134050509878386741),(1232,1139534415481462938),(1233,175930383720496),(1234,1148541614803345562),(1235,202317723713553),(1236,1135039063399170237),(1237,1657386792661942313),(1238,12618144960201368461394),(1239,72845344589573134576918664),(1240,77380144848956864486310063),(1241,66526963433501),(1242,175928370511901),(1243,633902378027517763353822347440),(1245,200662080077828),(1246,126035018141776923609833493),(1247,1148557009039925461),(1249,846777347407683732),(1250,1031424932129874068),(1251,6287802009404685512048074960191492),(1252,886464203846024866999950450725),(1253,1837528577726980174),(1254,38386715538020300621275180),(1255,886453927976544622506294968326),(1256,114860054490519156277485638),(1257,1842018980395655174),(1258,8744693534779314937998),(1259,1153060607593275566),(1260,63144577091463314241497409947485487110),(1261,66528037117984),(1263,15385147558008279416877),(1265,1603336999258464292),(1266,959367338091946117),(1267,828762948495523990),(1268,572023676820930598),(1269,1477240606530576454),(1270,1153061705090981983),(1271,1657386792662081584),(1272,130306356584580),(1273,14093884498193632993367),(1276,38085295888482371839295534),(1277,12987016787981436035104),(1278,15385156568508619440178),(1279,911161349783844494285801390108),(1280,1837521980522930254),(1281,1153060607123431581),(1282,1950114167680049193),(1283,886454532439467932373360123940),(1284,180333933281288),(1287,108210298300736012535848998),(1288,1612349146651181143),(1289,1612349146651205719),(1290,13909835940602944553030),(1291,9445872508950931742893),(1292,4649011904371877331020),(1293,1540287703248683030),(1294,1396163716931960851),(1295,15385147574503101579341),(1299,8412706206641256824964),(1300,26296165952668867930267652),(1301,1657386790648406055),(1302,93702007797182400056147986),(1303,1720444884026613847),(1304,38386900045993434027507756),(1305,29058646064),(1306,1585320401457225760),(1307,16710942774),(1308,30829305680793252013326340),(1309,191870819483724),(1310,2039862),(1312,161079661477892),(1313,762601289300864691053749485574),(1314,17531416839961858464342022),(1315,1032246),(1316,948300457214053257685785829461),(1317,1819630175009447968),(1318,1477234009930588228),(1319,71939646596761015184359593),(1320,1540300897388216399),(1322,103915929854108),(1323,544991083806212141),(1324,846777347407683748),(1326,1783478785128718412),(1327,13503521126143398363185),(1328,27203967239140392348729348),(1329,14093884498193834369086),(1330,309519165997544756920166334510),(1331,1612349146651090995),(1332,1477237308465479748),(1333,13577366650333441073200),(1334,12617996332616565317651),(1335,4685909891719534927894),(1336,12617964804669589348371),(1337,230282539858673816226593030148),(1338,4686017981958345646118),(1339,1612356293946564695),(1340,945894393560868001294238539838),(1341,13909417045360365723689),(1342,10773132750418941878293),(1343,13577375657532226019376),(1344,15237582618667923464254),(1345,11843381709105365966910),(1346,13909417045359224873001),(1347,161082346160172),(1348,1711436585126027349),(1349,1153061708313141311),(1350,130881457447797740938911782),(1351,4686017986906684842025),(1352,544992185599803414),(1353,3136189716049103593478),(1354,1860043277261791270),(1355,208915733127276),(1356,4686036006804967055413),(1357,13209409048328652177495),(1358,4686036005155699957847),(1359,12987079847173117673559),(1360,34156176249234388490338350),(1361,37783433354955438108090450),(1362,4686022496006085263447),(1363,1387164214124494889),(1364,1531279404348096532),(1365,140202765762656),(1366,169328750534692),(1367,14093884496543895789647),(1368,1540300898462031959),(1369,1333121018059104264),(1370,13208332683068834127879),(1371,107607384908447333017559072),(1372,210015244632123),(1373,1657386792527724585),(1374,175929444253737),(1375,1787976886391980036),(1376,1711436585126060123),(1377,208915598770235),(1378,11363685297294435328050),(1379,14093884498193834369118),(1380,175929444253741),(1381,1657386792661942317),(1383,21476401184),(1384,13909408048608216727629),(1385,4686036011203685048382),(1386,30829748429675369062522886),(1387,222109872152620),(1388,13208440776058034765862),(1389,945894393560868001294238400574),(1390,15385147574503235821645),(1391,309517956776577237111638802478),(1392,141304224555134),(1394,1612356293946564646),(1395,3431477246561202905094),(1398,15237474527328594223145),(1399,1585335794821341216),(1400,240189082819664412155060797484),(1401,27203708975712865108738092),(1402,14647106637931078631428),(1403,1612345298024652847),(1404,767548818549701475573201682436),(1405,1441205211233591313),(1406,1657386791655301168),(1407,1477228511097069575),(1410,15089828495700107870212),(1411,1139543211976859805),(1412,123322977801042947761389646),(1413,14093884498192559104071),(1414,37480242601799905253621788),(1415,12839492374438441771036),(1416,1531279404482338836),(1418,9408979009256022736924),(1422,76472970819332340091953300),(1426,4237311747515499285785303751199466134327099420),(1429,1477224662806208517),(1434,1837518131695304773),(1437,1657386792527724561),(1438,1819520773803810848),(1440,1387164214124421140),(1441,17531416866987303042596868),(1442,633900261816965561004399952029),(1443,126045569810015116986081365),(1444,567521729212481564),(1445,2089014),(1447,2089062),(1448,108202919603131817482592293),(1451,13429788191944442880044),(1454,1333091880732368901),(1455,1783494178157273166),(1456,1139479981400162332),(1458,3136266277794537988117),(1459,1711436584052170821),(1460,1387137825308483604),(1461,123324527485173324740878398),(1462,10920963408737201324040),(1463,68623971363843204829874295471754878982),(1466,243207025671061508),(1467,846779399838063845499870552068),(1469,140203034198116),(1472,1441182120549867543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752941,get4 s2752941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc12fc4130249 0xe7e19a81f503ee 0x107406e868908dd 0x58c0b481f10c0a) (w 0x6fc0e88a430536 0x22b41f985cd128e 0xd44257839f0676 0x15bc2c5820d053a)) (q (w 0x6fc33b852d02e6 0x1ec03a81c90226 0x12c12d871b0e12 0x15042e585e100fe) (w 0x1a343ef87630d32 0x1e5c18e831b002a 0xc3429a84c70d1e 0x2944e2834e841b))) (q (q (w 0x1a3c3cb80cf00de 0x836106830d098e 0x1b1c2538ac509dd 0x1da434c854108d6) (w 0x131c34787970636 0x1b4a12dc30d041a 0x39c20b840d0846 0x10c40e882cd05a6)) (q (w 0x129c25184ef1432 0x1fc23586c70da2 0x1f7c3b486990a82 0x1e5c18d824d0d1a) (w 0x83418684c70d1e 0x1da45b3825b014a 0x131c34787970636 0xd44235407f861a)))) (q (q (q (w 0x131c347876900fe 0x8840f2407f8db2 0x1fc10480d90d86 0x29408c86d1020a) (w 0x1a3c3cb831d00de 0x1032104c30d099a 0x1b4a106c4290892 0xcd425c825b9436)) (q (w 0x133434687630db6 0x114c153434f861a 0x904287847d0816 0xecc1a481e51012) (w 0xcec04a852d0c62 0x1a343b183a1069e 0x1b3c28a801500de 0x8245a480730db6))) (q (q (w 0xc6c126820d0daa 0x29408c86d1020a 0xc740e6807f09ca 0x1b24266868f0f2e) (w 0x26ec2234349861a 0xcec24581a7012a 0xb3416482d315fa 0x2d2403983490532)) (q (w 0x93410686d50412 0x19fc18e831b002a 0x1a3434a87970ec6 0x1b4408284cd0d1e) (w 0x1fc272830d0d92 0x138c08c80a5039a 0x25413b833a8233 0x8361f783fc8413))))) (q (q (q (q (w 0xe8c36381c91669 0xc74364831b074e 0xc34266868f0f2e 0x1b0c03d86c68693) (w 0xe5428a8b44869f 0xe842628331062e 0x1b6c1a486cf069e 0x13343478797063a)) (q (w 0x1fe03f830d0232 0x1fa08cc81d09ed 0x191a03fc6db097a 0x69c16a83498456) (w 0x2c541108771033e 0xd5436c86c90d86 0xf4c1e8836706ca 0x1a5433f86970f36))) (q (q (w 0x1fc1d38a01098e 0x144c146847286a3 0xd4625e8350851b 0x133434b85f70321) (w 0xc641b7834b1432 0x414205439f80fe 0x5ec24586d10862 0x93436780e1022a)) (q (w 0x19fc361839f063e 0x1a3c34a87970ed2 0x286416482d3099a 0x13141868331062e) (w 0x2941a583550742 0x45636c807f06de 0x1fc08a83730db1 0x10c44ac8694822b)))) (q (q (q (w 0x145436a84f3099a 0xb2416986cf051a 0xe845b083711432 0x45403f834b06aa) (w 0x10cc1ff411586a2 0xd46082854c82f7 0x16a08ac1150d8d 0x29c035439f80a2)) (q (w 0xc7c00b852d078e 0x44c0df81c903aa 0x15042e58697061a 0x159c34787970d32) (w 0xe9c5008b4b00d7 0xd9c263836314ba 0x1b3c08a807f0696 0x11c056815e814f))) (q (q (w 0x72640e80c50182 0xc7a209c1ad13fd 0xecc158863913a6 0x18a21d9c34b1432) (w 0xecc587862d00d6 0x1e5c18681130696 0xc640c8406b8d1e 0xecc468831e8767)) (q (w 0x286416682c90676 0x15041e7834b061a 0x1d8c34787970d32 0x133434b85f70d1a) (w 0x45403f836f014e 0x97e12f85428767 0xf3c03f83b300d5 0x45452384c9014e)))))) (q (q (q (q (q (w 0x6fc34c8541130e 0x1ae08a8a470992 0x57a03fc10514b1 0x273a053c23f0476) (w 0x1ac36d411587de 0x8ee5b2833680d7 0x1b0a11fc80909ed 0xb8414b43b38a76)) (q (w 0xcdc13a81ec888f 0xc34266868d0ec6 0xf34153406b80d6 0x234c07e41ed8792) (w 0x3f61af830d04e2 0x8ea1afc0f503a1 0x4921e4c68d0ec6 0x3fc0ef4535830e))) (q (q (w 0x77e097858881ff 0x7dc280823704bd 0x29c3e8425f83ea 0x150e10f853b9012) (w 0x1cc57385371611 0x62c092407380f2 0x3f40d389fe8a93 0x2d1c12e846d0636)) (q (w 0x168416885310cee 0xbc09285850b1a 0x7e420a818b038a 0xc3419d897903ea) (w 0xc7c006829281fb 0x95c530454d84ae 0x1cc1568b0c8a9f 0x2caa039c31b051e)))) (q (q (q (w 0x974236831f05d6 0x16342d082d10cee 0x10540c581250b0a 0x142c3ec84dd059e) (w 0x12c11887a90126 0x17dc3be868f0f2e 0xc3419b802d0d2e 0x2254263868d0ec6)) (q (w 0x259c29d425d80d6 0x9a613489c3108e 0xff41fc801312a1 0x14ee36886d307de) (w 0x1b2412dc4c104b5 0x131c186868d0ec6 0x9a613486d88aa3 0x4522a9c54f063d))) (q (q (w 0x45636886d311e6 0x1a3c0258b470b1a 0x1ac263868d0fbe 0x154426089c5066a) (w 0x39413480a50d92 0x3f2134c0a50d92 0x1d8c34787970096 0x1a5433f868d0efa)) (q (w 0xf1c1d783ad0752 0x131c34c85cb0462 0x297c4d140fd80d6 0x1b4429d817b081e) (w 0x13ac0b289a282f7 0x11a4592453b89ae 0x8740f2455194c6 0x17340e58a3102fe))))) (q (q (q (q (w 0x5ec1f981050aa2 0x1e4009831b0d86 0x1e5c025830d002a 0x294346877d0ebe) (w 0x14dc2c089750752 0x172c11883c7168e 0x16a433a80fd012a 0xebc1d684d715ba)) (q (w 0x1a3c3b482690a76 0x1ac26386990bc2 0x1a3c3cb830d0aa6 0x8c41e383af075a) (w 0x1ac26386990b96 0x1e613480fd012a 0x1ca0bdc2ad051d 0x1a3c3cb830d0a9e))) (q (q (w 0xeb41d486970bee 0x172c11883c7075e 0x25419a84c70d32 0x9a407e807900d6) (w 0xf1c07e80950aa6 0x172c18682690462 0x131c34787970d32 0x1ce03583af075a)) (q (w 0x34c053821d01fd 0x3940ef809f01c2 0x1b3c36483b30d86 0x1bc1d483a1113e) (w 0x150c03f407980d6 0x34e26086d2813f 0x1b243b1830d04b5 0x130404f811481ff)))) (q (q (q (w 0x39407f8091066a 0x1f7c02586c90db2 0xebc1d685a90b16 0xac4346807900d6) (w 0xc34037831f019e 0x1e6263868f0f2e 0x3f41e380950a9d 0x1bc18f80790462)) (q (w 0x1a642e5830d00e6 0x294263868f0f2e 0x1ce03583af075a 0xa4a03cc4650a0d) (w 0x1d8c13b833b004a 0x27e34b85f70d1a 0x17dc34787970a99 0x34c36440a58d2e))) (q (q (w 0xc3419b827501cb 0x1cc263868d0ec6 0x1ce363807304ba 0x3f620e802b1525) (w 0xfc28e84130da9 0x151c1f386d9052e 0xb44070836f055a 0x1f41a786cf000e)) (q (w 0x19fc18f807500f6 0x27c3cb87630bee 0x1a3c34686970d2a 0x734025830d098e) (w 0xeb41d483a100e6 0xcc41a2835500d6 0x21da04fc317098a 0xc5c1a786cf01c2))))))) (q (q (q (q (q (q (w 0x27c4bf40ff839a 0x5a40e8409f861a 0x141c2428244822b 0x135c275883715ae) (w 0x141c52f824484b7 0x1b5428e80fe84d3 0xece17e83e881ff 0x16e40af44138a3a)) (q (w 0x123417d453b814e 0x9406b8503052a 0x59c19d80b9048a 0x234c054816902c6) (w 0x70c0e080fb0a9e 0x17dc33f898703ae 0x17842a085690ec6 0x1a6434686970d2a))) (q (q (w 0x1cc025830d098e 0x168430583190752 0xa7c2c085a70aca 0x1ac1d783ad0562) (w 0x2a6586825504ae 0x2a205cc8c90489 0xea41d783ad0562 0x5a422140a980d6)) (q (w 0x96c27581d707ee 0x15042f080730632 0x1a343be87690d32 0x1a3c56e85a90cd2) (w 0xeb41d784d7098e 0x12320b3c09f00d6 0x59c235425b88ca 0x1a3c26b876909ca)))) (q (q (q (w 0x27a0b3c06b098e 0x2822054c1670152 0xd1419d83e5004a 0xc34198831711a6) (w 0x11740694025898a 0xbee15582b30916 0x27c1d68025000d 0x1a5c2fb868d0ec6)) (q (w 0xe540708075099a 0x59c36c81cd069e 0xea405480cf0d9e 0xbec03983a100d6) (w 0x19fc1a7839501fe 0x1b642668695019e 0xcc40b380a90d9e 0xe8403981cd098a))) (q (q (w 0x1b2404f806b0752 0x1f42968b5e800f 0x9618f831b00ea 0x1e5c3b1823b063d) (w 0x131c44a868f0d1a 0x27e0038073061a 0xcdc34c854109c1 0xc34263868d0ec6)) (q (w 0x2a60398007112a 0x1b6436a878b0da1 0x27e054809e819f 0x1c26383c91129) (w 0x27c18687eb063a 0x295c2d9400780e6 0x140411a8531095e 0x7d42c2858d030e))))) (q (q (q (q (w 0xcd413a825f03ee 0xa7a04fc1bf061a 0x24c29b854f02f6 0x12c04f833b014a) (w 0x172c347830d0226 0x17dc34687630d32 0x1cc00384c90d2e 0x12e03583af075a)) (q (w 0x27e40d85490a15 0x12e003804b04b9 0x1ac1d683af0a9d 0xc7403a81130636) (w 0x1a3c3cb830d0096 0x97403980070992 0x1e4c50d4007800e 0x1ae00386d68097))) (q (q (w 0x40422a4073896e 0x2a60e28a30814b 0xa9a07fc0db05e9 0xf0c20941138786) (w 0x13cc15b83e882cf 0x8ee28a83c50c8a 0x9761d487750eb5 0x73e18681cf1075)) (q (w 0x13b212fc2af051d 0xd9414142f58f46 0x6440068a728507 0x1f4c41582931076) (w 0x192c32987630bee 0x186c1fe8093012a 0xc341f782750f9e 0x1e6454f419184aa)))) (q (q (q (w 0x20521a2c83b05f7 0x1b521e1ca9f0f1e 0xc7c30787df116e 0xf26186825504ea) (w 0x284a1f2c4b10db5 0x116c29e44558f26 0x1b4c13a8a13051e 0x95425988110862)) (q (w 0x17d432886ab0db2 0x183c30a87d30fbe 0x147c1868255063e 0x11ae0f1806f085a) (w 0x10cc36d83c90e89 0x1aac30a86511022 0xc3412a831f0fa6 0x1d4c1e4874889c3))) (q (q (w 0x12cc258846b09c2 0xf2603581e300de 0x1c7438889ad146d 0x12c414186da88d7) (w 0x1d2413a884a89c3 0x11ac36784e10ea6 0x95418f860f0ec6 0xf2425984b1061a)) (q (w 0x1cc0f1806f0da2 0x64436943c980d6 0x1cc25980e70d92 0xf26368806b0792) (w 0x78a235c4b30da5 0x19a422244e180de 0x3c157848302e6 0x284c149828f0126)))))) (q (q (q (q (q (w 0x1f7c2fa82091436 0x183c30a81690ec6 0x39c270831f0c46 0x954272830d0322) (w 0x1ac235827507de 0x1b441e480730d92 0x101c01089f08323 0x414010c1e30812)) (q (w 0x1ac18b81910856 0x9f409081fa8323 0x7d4253850683f7 0x1d621e4c5cb0efa) (w 0x10e453244458466 0x6460c886c689c3 0x1b5a280ca2b1471 0x64600381910406))) (q (q (w 0x80e24882cb0919 0x14f610482770ec9 0x21b20c8c1910d8d 0x1884326865d0d72) (w 0x9ec1d78467066e 0x197453381f48a87 0x286c31286210b96 0x193410480248a93)) (q (w 0x170c2e483af0f2e 0x6fc11881f50d02 0x274c07b87ca8a9b 0xdbc5af829f0a5a) (w 0x1ff4415455186ba 0xebc138885d0aa7 0x24c04a85510ab7 0x1536186854c8aa3)))) (q (q (q (w 0x154612a830d0aa1 0x96a05cc2330171 0x116c20f419f833e 0x158613a88b684b7) (w 0x19342ff8a1b0b61 0x93c1d783ad095e 0x153434085c30b92 0x135c0df830d03ea)) (q (w 0x150414d454d8462 0xd742a745638bc2 0x18643568025114a 0x254049855b0ac6) (w 0x6fc18682310a9a 0x7441fa84ea804b 0x15963e38769095e 0x22722a8c55105e9))) (q (q (w 0x11543aa45678f9a 0x14f4013883488ab 0x158c312453d84ee 0x29bc4258093012a) (w 0x6440df81370462 0xd743db456384ea 0x23a4221456b86de 0x1d54251896a8adb)) (q (w 0xea42b8caa504ea 0x15942e1457388ba 0x135c186854d03ea 0x922a6c231037e) (w 0x153426b830d0aa2 0xfb618083ec804b 0x64409b80250d91 0x1aa012c6db00e6))))) (q (q (q (q (w 0x9636c80250962 0x1582039c0af017d 0xdcc361454d90ae 0x96e137825a8aa3) (w 0x1f222b2c00f0525 0x13745524579837e 0x24c2bc854f075a 0x11742a18549012a)) (q (w 0x123a2bdc231061a 0xbac14f42f985f2 0x82414d457d93a6 0x17242e0864d0bb2) (w 0x6fc09b830d03ea 0x64403a87c70462 0xa3c2f9848a8537 0xad415684ff0aff))) (q (q (w 0x16cc14f831b095e 0x25419a89d30a9e 0xebc0df830d0536 0x64403a8797075a) (w 0xad4156857e8537 0x274c2a7829f0636 0x9d422e8549012a 0x64418680750536)) (q (w 0x1e5c1d683af0462 0xc741278b0c8537 0xc343cb829b063e 0xeb41d7802509ca) (w 0xa3c2be85788537 0xf1c10483350a9e 0x170c2f8861d03ea 0xc341d783ad0536)))) (q (q (q (w 0xa6e1188191037e 0xc7c18e88cb0675 0x1f1c3cb864d130e 0xc340fa85c30b92) (w 0x19fc2484549837e 0x183c20a89808afb 0x292418d850b013e 0x604519457f861a)) (q (w 0x150c04f8a390d76 0xc34412857f1402 0x16144e98231026e 0x1f412e809505a2) (w 0x2daa2bfc19100ea 0x1aec18d884b06c6 0x17242e587970c9a 0xc3a2c0c30d0b86))) (q (q (w 0x16042bf869f0d5e 0x97404a89d30462 0x19043ad430f8322 0x142c20a809e8aff) (w 0x16143b1877d1096 0x3dc2e582d1104a 0xc7c3e586190c1e 0x24c04a8231061a)) (q (w 0x2a1c07d409f84ba 0x48413e883481f7 0xc3e12a830e84bb 0x54a04fc255013d) (w 0x8c42a441538456 0x24fc4d84549875a 0x112444c821b103a 0x146c367421b8852)))))))) (q (q (q (q (q (q (q (w 0xa5a2c0c06b004a 0x27fc15681ad007e 0x19fc14f85451076 0x274c29287970bea) (w 0x266429e85c30b8e 0x942728137061a 0x1d40df83ad075e 0x1ec14d825500fa)) (q (w 0x144436d453d8322 0xc342b9846a8a8b 0x146436a858100d6 0x144436d802500d6) (w 0x11aa2c0c06b004a 0x26642e4864d1436 0x162625b86c9061a 0x15c05f82230011))) (q (q (w 0x261415380af09ee 0x1b0c1ca80e102ce 0xa7c15486cf0daa 0x1624048809513a6) (w 0xebc1d0807b00de 0x160425b86c9075a 0x1ac0c883a9004a 0xc6c1758b0c8013)) (q (w 0x15e30785ef051e 0x67a05fca3d00d5 0xa3c51c85f70d06 0xbac21a88250ac2) (w 0x15c14f85c10fbe 0x25419a825513a6 0xc3405f853d0536 0x1d401284e5026e)))) (q (q (q (w 0xea40c8807d00f6 0x2600483ad075e 0xab420889fd1619 0x209418d828f10da) (w 0x1e5c2fa865d0d72 0x1874310864d0b96 0x9d42a1882b0c4a 0x139418684b30da6)) (q (w 0x1b240df80090462 0x1ec012806b096e 0x95406740578322 0x1b0c1ca84e500ae) (w 0x942c086cf00f6 0x11742b840578322 0x1ac186846b00f7 0x158a02bc0570012))) (q (q (w 0x1b2425986d3061e 0x15c004806b096e 0x15e2a785788013 0xeb42a480950126) (w 0x13940c8830d075e 0x2092067c009004a 0x1ae4257850d0822 0x187432684dd0b96)) (q (w 0x150c41580570c4a 0x33c364419f84ea 0x16ca067c06b096e 0x263c12b82550a6e) (w 0x189a12bc4dd0f92 0xc741bd80170a4a 0x1e5c4c381d5063e 0x20ac312861d0a82))))) (q (q (q (q (w 0x95c02b829904e2 0x2401284e5061a 0x6fc2bf8093012a 0x24c0cf81910462) (w 0x6fc118857f012a 0x64418684b70d92 0x96067806b0012 0x11aa02bc3a9013d)) (q (w 0x4dc05f80570ac6 0x9403580090322 0x1db2004c06b07ca 0x25412e402581da) (w 0x1f7c2e7833680af 0x221204fc5c10ec6 0x1f7c3be83390122 0xbec18e40bf8ec6))) (q (q (w 0xc341a240cf861a 0x7563e38b40833f 0x171c293865d140d 0x113c250425781de) (w 0xa6e11e815e84bb 0x5b6228816d0935 0x1efa17dc1b510e5 0x1b24369823104ae)) (q (w 0x11240b8889884af 0x96a0b8c4270a32 0x8b4440425b8222 0x1a1a187c5090a0a) (w 0x9d43de431d847a 0xf942598256868b 0x95e36386d1096e 0x95a1bdc1e90fe9)))) (q (q (q (w 0x5c636b86c502e2 0x1a4212bc421080d 0x12864e985990ec6 0x1d8c2ed8b810eb5) (w 0x7442db85b50f8e 0x14360df80ef0356 0xce4231895d0c41 0x274c5498a010d42)) (q (w 0x14f61ab83a9061a 0x18342c8861d0d21 0x6ac18683190a7a 0x14361d480ef0a1a) (w 0x74229ec45d08d5 0x12ac4cd4549804a 0x1efa2b1c8a70d76 0x293415c45718452))) (q (q (w 0x191215cc31915fe 0x8441124319856e 0xc6618c84f28423 0x15ce36a85730da5) (w 0x150416b8b690f6d 0x12cc18685728af3 0x28f22b9c3e50d9e 0x12cc36a86d30af6)) (q (w 0x14340cf457b87ca 0x2dbc0df8a92833f 0x1e5c3b1831b0eb6 0xf0c31e863b04ee) (w 0xf0e1d4830d153e 0x1f7c04f80fd10e1 0xfa417089ab0cf2 0x117403d83a101c2)))))) (q (q (q (q (q (w 0xd3c369839504ea 0x15cc259830d0daa 0x3f636283e50af6 0x153c4698039107d) (w 0xc6c1ec83a70746 0x1e5c400879b0572 0xc3433d867d0d06 0x15e21a7c07505e6)) (q (w 0x1a1433c822d0466 0x6ac29e89ef0f66 0xd8c1ab83a905e6 0x146c2a286cf019e) (w 0x17bc07484a0819f 0x118c04e829f0bf2 0x12441b183570572 0xc341a783c31356))) (q (q (w 0x67c17981ab09ca 0xae63b08aba833f 0xb9416b84631111 0x33c0cf86ce869f) (w 0x3f428d85450daa 0x33e0b886c70d8a 0x75a07ec0e903a1 0x1e840e941718f42)) (q (w 0x22c20cfc1bf0462 0x594475401d803a 0x7ee04a81fa86af 0x283a011c4270045) (w 0x2340f04363823e 0x25f413543c38442 0xc9c15d84d50802 0x146c1c684f30686)))) (q (q (q (w 0x128611e89108803 0x143618686111551 0x14f622e856312bd 0x176a2a2c34508d5) (w 0x24c2a78245124e 0x7ec4ad887d075a 0x46c28645638236 0x28f425986d30da2)) (q (w 0x158a286c3170046 0x1b5436981ab069e 0x14342598231061a 0x3e21a7c6c5147a) (w 0xd3c1f240f99482 0x14ea035c06b0012 0x183a1a7c0a71136 0x106a286c619151a))) (q (q (w 0xf14146453b9246 0x15ce30984708ac7 0x1b222bcc0d90d85 0x12dc36286db0a8a) (w 0x150c573457b8d9e 0x2b620fdc98303f6 0x1b5a2a1c2750236 0x15ee36b84b10af6)) (q (w 0x1b4436181fb0da5 0x1b6c11886c50966 0x1bc1868b1d147a 0x1ae067857b00d6) (w 0x1f7c25985430da5 0x1b540d582450bb2 0x1b6c36282310046 0x12c40358317147a))))) (q (q (q (q (w 0x197446a40238dae 0x1ae31286210b96 0x8a067cae50edd 0x20240f040098012) (w 0x1f6412d850a8047 0x1df43b183a9102a 0x1c00441e18d1a 0x96e11881e083f7)) (q (w 0xd4a086c10d04ad 0xcc52742578162 0x4b60ae8475025a 0x21322a1c5e902a5) (w 0x1f1c0eb457b9566 0x49a2bfc1450b22 0x10dc1054127804e 0x19fc4228abb024e))) (q (q (w 0x16ec11682330a4e 0x6ac07781d702e2 0x6ac077857f05e6 0xe141cb82a682e3) (w 0x149e25986d68417 0x127a042c0850f85 0x12f43a7449f88ea 0x160632184f28aff)) (q (w 0x1ce22c4c4c10d91 0x1e22c5c51d0a26 0x98c20540798466 0x69c56b440b88a6) (w 0x16ce1d489548b23 0x92a083c107109d 0x1af22c8c2470b22 0x74a2dbc98501ae)))) (q (q (q (w 0x109412d45b98382 0x8c41d485230eba 0x16ee346877d09fa 0x1b5a2e3c2f31575) (w 0x172636385890b4a 0x1a343be875d03c1 0xbc19e41e18752 0xf6a017c09503ee)) (q (w 0x12cc2e445cd8af2 0x173e13182a68b93 0xb841f08861052d 0x199416789088ba3) (w 0x9822e9c33d0f4a 0x63c3ae45e58bca 0x174e2e987a50672 0x1fb22f9c39b100d))) (q (q (w 0x8c44cc87750b8a 0x1df42e945c58752 0x84c11245d38ec6 0x17f600981d08bf3) (w 0x16da305c2310c8d 0x2ddc2e945b781aa 0x174e3b183ad0626 0x74446781390249)) (q (w 0x17841688585048a 0x6fc346877d0a82 0x1a642e588250462 0x25404985fd0996) (w 0x130436481bf1332 0x15042e585c9081e 0x1b1c36b84cb0d32 0x152c04041258db6))))))) (q (q (q (q (q (q (w 0xc5453640818a4a 0x72606f81c88273 0x165a2a5c4ad03a1 0x9dc01c833d0056) (w 0x2dd418a833884ef 0x12cc09245978102 0x17260d589b2824b 0x4922fec9b50d85)) (q (w 0x25445e460f8972 0x184e4328aa68c23 0x754306806f0d15 0x294434888048c2b) (w 0x70c00a82510ba6 0x2a9c30681d7095a 0x15042cc868f01de 0x132c34687630d32))) (q (q (w 0x186616a86c08ba7 0x2a7a135c26b0509 0x1084086428586aa 0x25a4346410d8892) (w 0x262a30dc11b0992 0x82c0af823d847a 0x244c0f6828d0512 0x18a612089d68c47)) (q (w 0x13cc4be8941064d 0x2a9c25688148c5b 0x195432585410ec6 0x19c419184048c5f) (w 0x134c31643238892 0x7dc254853a880b 0x285c05344d3906a 0x1a3c1c686148a77)))) (q (q (q (w 0x18b608d88a28c2b 0x133434687df1556 0x1bcc39884bd0e22 0xf3414446318e6e) (w 0xe342b186da8c67 0x3c412c83fc8ac7 0x18e618987548c6f 0x1b4a31ec20b0f15)) (q (w 0xa240af46419426 0xa9c1dc89a50426 0x1b6c49987ab0b02 0x18a428743b9871a) (w 0x1b6c23b83c10c53 0x25f41354643871a 0x1144112426b871a 0xd4c0cb84f70426))) (q (q (w 0x11fc2874197871a 0x18f2109ca550422 0x76c27b421b8436 0xe3418c4225871a) (w 0x192e1c6878a88ff 0x21e2326c38d09ed 0x220c04f465181aa 0x9d4266868d0fbe)) (q (w 0x1a2c1fc409f8236 0xb62278c43109e2 0x12641cd820b0422 0x25ec03784f109e6) (w 0xa6a16cc1cd02da 0x82c14dc98b0c66 0xb6427a84f708a2 0x15041f78a1308b6))))) (q (q (q (q (w 0x1f7c347875f0d32 0x27b216cc4c90d1a 0x1efc3018a950452 0xb6437a82750236) (w 0x1a642e584c5085e 0x103c264868d0fbe 0x45c470846e85b3 0x228c50987550cda)) (q (w 0x12b4032801505a2 0x2ad446f8aa703ae 0x1a642a084fd01de 0x132434687df0ec6) (w 0x12f4377406587de 0xb642cd848100ca 0x12e455386f680cb 0x1c5216cc1bf16f6))) (q (q (w 0x1a440b9442f897a 0x7040e18015122a 0x2a9c30681d7095a 0x12e4217445181de) (w 0x1a642a0806505b2 0xe8c31c40658996 0x2adc237866d0b42 0x47c36e80d91286)) (q (w 0x1bb44518a131406 0xa2425042d987de 0x18b416c442f8a1e 0x1a3c3af84fd0902) (w 0x1e6c34687df0ec6 0xa9a16cc4cb0d2e 0xa241c28911047a 0x188c381423d851a)))) (q (q (q (w 0xb64144c4b91266 0xa343118700851b 0x12f437f428d9266 0x10be0f6842e85b3) (w 0xb64217845b1425 0x1314318828d1266 0x132c34687df00ca 0xa342cd80650512)) (q (w 0x19626280650c62 0x224c3aa81f10eb9 0xcc437e86f1152a 0x132c346877d0ec6) (w 0x132c34c8a050de6 0x1d542568aa68513 0x6fc55386fc851b 0xb3c0c5861885b3))) (q (q (w 0x23bc3ae850b102a 0xb641d48231104a 0x172c0df828906be 0x1df43b186990a82) (w 0x2912144c4cb0d1a 0x23cc16cc4ad06be 0x284c449875508d2 0x1d8c34c85411146)) (q (w 0x1a343be88ef0fbe 0x1b6c1d4828d0996 0x1a343b186990a82 0x4943a5442f8996) (w 0x1bda24cc42f039a 0x174a278c1cd024a 0x10bc24c84f10902 0xa2603284810512)))))) (q (q (q (q (q (w 0x284c28184510489 0x1ce43078733051a 0x73403282890de6 0x1a642a085990bc2) (w 0x1a343ef87630d1e 0x3b40e842898996 0x47425683150a56 0x27c54a88930eaa)) (q (w 0x1bd41d487630a82 0x27e26586990d1a 0x1d0c04f81250e75 0x1940e682890e62) (w 0xa261b583de813f 0x16a459e428d85d2 0x207a24cc867085f 0x58c1ff83fb050e))) (q (q (w 0x5fc3db860506ae 0xf6c1718355047e 0x364433828d07ba 0x1bf437886dd11de) (w 0x1d7c240833109ca 0x1a343be87630d1e 0xa1e26586970f36 0xf7417184990d85)) (q (w 0x15e41d48a03146a 0xa1c36d83a911de 0x1a343be86c71406 0x27c26586970f36) (w 0xec559428780ca 0x11b433682d10a62 0x142c3ec8a510316 0x8c409c80950eba)))) (q (q (q (w 0x1a642cc862d0ee6 0x1df447787df0ec6 0x1b3a1abc4cb0d1a 0xb8c2174287850e) (w 0x23bc51a83dd10ce 0x1a3434b877d0f36 0xea437280d9099e 0x1bd438087431406)) (q (w 0x19404f82870e62 0x13cc218861280cb 0x12f4370409f81de 0x10be1cd82878dd6) (w 0x82c4c586330941 0x13c65a889708943 0x19222cdcb5d0b2d 0x91c116850316a2))) (q (q (w 0x1d7c34c85e10c0a 0x132c34687df0d1e 0x8d42a445d387de 0x15260df86110272) (w 0x74430888ed0049 0x960df81390a92 0x5de02e81770031 0x2a543aa813b0a95)) (q (w 0x2b3c4c5413b8ec6 0x1bf410586dd01b2 0x11dc36d45498736 0x66c170849d054e) (w 0x262a2a5c6050c7e 0x82c373842f0ae2 0x152a217c39b0dd6 0x4342a4842f01b2))))) (q (q (q (q (w 0x7341cb83850892 0x132c34c85cb0bc2 0x112427a878b06aa 0x4341d485cc821b) (w 0xd5426586970f36 0x26da086c78b0736 0x1814323819b0452 0x112438582a708ee)) (q (w 0x11ee23d8808885f 0x66c3cd883d0939 0x11ec26786050d2e 0xd54224842f054e) (w 0x1e2c0868397070a 0x1bac25086de885f 0x226223dc39b01b2 0x4343c5847b085e))) (q (q (w 0x11ee1d48938885f 0x15417f81b502ed 0x1b7c10582df1012 0x11ec06a80d901b6) (w 0xe5c1cd835509ca 0x1e2c086842f1132 0x6d40af405580ca 0x15602a86ce80cb)) (q (w 0x14aa086c47d0a1d 0x70c3bb80150d22 0x3bc55381d7095a 0x1be2012c0250c1a) (w 0x1144382417792aa 0x1bba217c1ab0e7a 0x114625e85a902a6 0xe8c154c6450552)))) (q (q (q (w 0x1bf40bb81a7074e 0x1664347842f0df2 0x92c34687630a82 0x133c34c85e1048e) (w 0xb9c1ad845082ef 0x1be437e86dd034e 0x6ac36a42e79406 0xf6c1ee8a3505ce)) (q (w 0x92c12386970f36 0x5dc26786990bc2 0x69c154417780aa 0x1d12154c6f90dfa) (w 0x12e4218845b09e2 0x1cf43a784f30a1e 0xe9c1d182a90356 0x91c11481770742))) (q (q (w 0x1d7c34c85e10496 0x133c34687df0d1e 0x27c382417780aa 0x10c42e3409f8e7a) (w 0x1504279809f0553 0x19fc347875f0d32 0x1b0a04fc4cf0d2a 0x1b1404f82e79406)) (q (w 0x27e02a817701b2 0x12f43db822b0ddd 0x1be437e81a705de 0x43440441778306) (w 0x6ac217874f054e 0xe841d383a302ee 0x91c1ed83df0452 0x16642f0868f0496))))))))) (q (q (q (q (q (q (q (q (w 0x1a343b186990a82 0x43626786970f36 0x12e422d86b10dcd 0x6ac12282290a1e) (w 0x1bac37483cd050e 0x36410586dd0dca 0xe6c1c28397021a 0x1a642f0809f06aa)) (q (w 0x154267868d0fbe 0x121c51785a8813f 0x1ba2086c24b0b22 0x1be421784991406) (w 0xf7451a88f7021a 0x16642f0868f0496 0x1a5c3cd86990a82 0x1df41d488ef0ec6))) (q (q (w 0x1c12086c4cf0d1a 0x1cf437480251406 0x15042cc85cb0d1e 0x1a343be87630d32) (w 0x5c43684287899e 0x27bc2cd845d0d8e 0x19fc2cc81fb04ee 0xa1c0d589a30d2a)) (q (w 0x1a343b1810d01b2 0x1a642f086c50752 0x43406c82e7099e 0x160a04fc055013e) (w 0x1d3c2bf87170c36 0x1b144ed86c50e7a 0x14c17089d4821b 0xb7c1058abb08ae)))) (q (q (q (w 0x13d427b8431057e 0x35406c80db0daa 0x1a5433f84e5021a 0x13ea086c6c5099e) (w 0x133c34a867f0552 0x1b1408686d5050a 0x133c34b879b013e 0x2874040409f80aa)) (q (w 0x24040df86110236 0x2fa086c11b0b4a 0x1ea05fc875094a 0x1b5203dcaa5094a) (w 0x22fc279417180aa 0x5dc22d83df06aa 0xe841d383a30a1e 0x19fc123822912aa))) (q (q (w 0x1a5c34a85e10f36 0x1bf426586050d32 0x276c2d9817100aa 0x7b4287405582e2) (w 0x10c4229848d08b6 0x1b6c361839b09e6 0x8a434a867f01b2 0x133c34c85e1048a)) (q (w 0x2fc36941778356 0x1b245018125040e 0x13f41d489a30d86 0x1a342f0877d02ee) (w 0x1b140d584cf0d32 0x13140b8805501b2 0x54a02ac6cf013e 0x27e1258247034e))))) (q (q (q (q (w 0x55a05fc2ef0511 0xdf20abc39b011a 0x70455341719476 0x7b609c8b0482ef) (w 0x14dc0f68777005d 0x1d8c09c86990b96 0xdac1ec402f8d1a 0x9ec3c041ed85de)) (q (w 0x1d8c47b83dc840f 0x1e6c346820b8efa 0x1df447784990d2e 0x1e6c06c8a350d1a) (w 0x166a13bc4cb0d2e 0x7544108145004e 0x1634093402781de 0x3ac5598677027e))) (q (q (w 0x49e3d4884d08da 0x4fc03480f11685 0x49c1f78415095e 0xcdc0168243004a) (w 0x9611987a90672 0x49e3aa828b0af5 0x3ac25183ef1099 0xad447382b107f2)) (q (w 0x90e11082bc83ab 0x211451581771541 0x10d455d41779576 0x9de13b86da850b) (w 0x9dc143c3a90db5 0xf3c02a851304ef 0xc5419d42898d8a 0xa242e486d48517)))) (q (q (q (w 0x90c36342898d8a 0x35448a8357004e 0x1b0c1ed88ef0736 0x13940b885a90db6) (w 0x1a642cc86c503f6 0xa2434b879b0d1e 0x15428987630902 0x132c346877d079e)) (q (w 0x14244778024804f 0xf641a686db0a0a 0x16642e5868f07ba 0x1e6c3be86990a82) (w 0x132c34687630d2e 0x49c36d42438626 0xcdc3be86990b32 0x90c34687630626))) (q (q (w 0x12041e780550a26 0x1e6c1ed834d0d8a 0x49e01384cb0d2e 0x137434f8025145d) (w 0xc4c09386db11de 0x172c34786c5004e 0x1df434c85410b32 0xf3c02a85130902)) (q (w 0x96265868d0ec6 0x1a5c3cd82e307b9 0x6a013c0250996 0x6e1cd808d0442) (w 0x4943698467040d 0x35436d86c30036 0x1a343ef8025004e 0x15428982890996)))))) (q (q (q (q (q (w 0xaac3034025879e 0x6c1ec86c7055e 0x35436d86c303aa 0x1b140128299146a) (w 0x1a343be868f0ebe 0xa2426586970f36 0xf3c02a85130902 0xf3c02a8513050e)) (q (w 0x2d2a012c6d50037 0x1b0c0ab86c7140a 0x1a64012895501aa 0x148c36284cb0512) (w 0xf3c02a84c50036 0x1b541778284804b 0x1b540b88830804f 0x6c1d386970f36))) (q (q (w 0x941d182890996 0x1b1a093c4e503f6 0xf54361817702ae 0x166436a812701aa) (w 0x19fc14486990a82 0x148c36284cb0d2a 0xf3c02a84c50036 0x9c01283a3074e)) (q (w 0x132c34a867f0036 0xa4a00dc6d10d8a 0xcf2012c27512da 0x1d5413a84a905b6) (w 0xe8c1ad83da804f 0x144c13b86c4824f 0x55e1e780550daa 0x1b541d485130db5)))) (q (q (q (w 0x55c4ed86c482ef 0x1084099841e82af 0x139417181708267 0x1e6c51a83dd03f6) (w 0x2a0eac4cf0d2e 0x1b4c22d86c90266 0x28bc3d4808504ce 0x1d8c36d86c30eaa)) (q (w 0xcc41a383130efa 0xd341aa83cf098a 0x754189833704de 0x1d8c34b879b07b6) (w 0x1b5428984cf0d1a 0x55c00d83cf00aa 0x276c0bb408592aa 0xf3c02a80850d8a))) (q (q (w 0xc5401c8524810b 0x189c19b82950022 0x5c41be8271149a 0x5a43d882388267) (w 0x178c2ea8b5702aa 0x1d54238866d0cee 0xa74189818f0672 0x2aec15a8133048a)) (q (w 0x139417989ef07b2 0x13f40d580d903f6 0x1b4c09d80248267 0x1f0c04681250d8e) (w 0xf3c2628331068e 0x17dc34686990a82 0x1b0c1cd84cf0d2e 0x1b52012c51301b2))))) (q (q (q (q (w 0x1b1401285230266 0xfcc1e78055098a 0x1a642cc85e10036 0x1e6c2fb868d0ec6) (w 0x133c34a867f0d2e 0x434369401b810a 0x1b24110860f0d8e 0x2aec21884bd131a)) (q (w 0x1b0c36d85130daa 0x6c1d483d50d8a 0x166433f808501b2 0x133c34c86950b96) (w 0x6e1e7805503f6 0x12a418989f91421 0x1d8c54a8755023e 0x273428440258fbe))) (q (q (w 0xff41ff84a3086e 0xbc12c869b001e 0xb5c54f835b053e 0x1df42fb868f0ebe) (w 0x1a5c3cd81ed0d1a 0x4c040402f899e 0x961718024810b 0xc4c2c38aaf0bfd)) (q (w 0x1d8c3aa8027094a 0x27a013c77d0fbe 0x1dc2d2409f8b52 0x4960498af4821b) (w 0xa9c2f985f906a5 0x160412382291316 0x734289893308e6 0x16840c5894c8267)))) (q (q (q (w 0x98209dca131146 0x55e14a828f0022 0x29720b8c22b0a61 0xac40bbc1570bce) (w 0x1a5c2fb863f051e 0x49414541d5898e 0x9641288a5d0a5a 0x1d8c13a888f051e)) (q (w 0x1a5c2fb868d0fbe 0x81e18a8a7083db 0x1d8c13a888f0102 0x81c16842398fbe) (w 0xa54008803f0a8e 0xfe13a888f051e 0x22d205fc0bf013d 0x223c2df4207868e))) (q (q (w 0x1c4117822b02c6 0x169432381d10da6 0x150406c8605021a 0x1a343ef87630d32) (w 0x92086c1bf099e 0x28d41ee868d12aa 0x90e26786970f36 0x73430786d309fa)) (q (w 0x9d40f681d484cf 0xbcc09986d483ab 0x1a642f081fb03aa 0x1b0c1cd84cf0da6) (w 0xe840e6860f021a 0xbcc012410d84ce 0x1f7c3b1803f05d2 0x17dc27e801b026e))))))) (q (q (q (q (q (q (w 0x1b4c34680db0d2e 0x734307810d099e 0x941ea803e804b 0x183c08680db0da6) (w 0x1d8c00d8137039a 0x1a5c2fb868d0fbe 0x90c5a74025899e 0x49c05f410d89fa)) (q (w 0x144c499823c824f 0x75610386c28267 0xe9c09986d5024e 0xcc4363810d0742) (w 0x1a642f083cf098a 0x9426786970f36 0x3640ea86c6821b 0x13141988025021a))) (q (q (w 0xbc36a4025879e 0x280c21286d10d86 0x183c2dd825b0846 0x142c19b84150da6) (w 0xea411887d90eba 0x6c1e784c50db6 0x1a343be8763004a 0xbe5a58025899e)) (q (w 0x28d401780270db5 0x1a3434b86d30f36 0x4dc0e684cf0c1e 0x24e2086c0250036) (w 0x8a013c02706d6 0x7f43e8812f0f72 0x202a011c9e503fe 0x27940ff802303be)))) (q (q (q (w 0x1b0c09b80268047 0x1b2400d81ff0786 0x1b1c01786db004a 0x1b240698963021a) (w 0xbc36d4027804a 0x165a013c0270752 0xbe0e981d10026 0x4363bb833d04fa)) (q (w 0x12b425488db005d 0x1d8c3ef8755021a 0x133c34c868d0a82 0x7ec30786c70da6) (w 0xbe01380d9004a 0x138a086c1ff0785 0x1b0c086802f0752 0x6c364802701b2))) (q (q (w 0x29c0ef401b804a 0x9e30786d2804b 0xbe11f81b3093d 0x29e36286150da1) (w 0x1c4413a8a8f0b15 0x6c39980550de6 0x1b4c31686d080ab 0x1a343ef86c50d92)) (q (w 0x29c363410d899e 0x49e06a8646814f 0x4be1f48301054d 0x434099c38d0d4d) (w 0xc54295405580aa 0x1b3a086c7551126 0x29c26741d58036 0x29e0ea813303aa))))) (q (q (q (q (w 0xe841d685b70ba5 0x5fc2338637021a 0x8fc1f78ab50c82 0x1b4c3688a470d86) (w 0x1474501838d03d2 0x1f7c3b1868f0ebe 0x15405384cf0d1a 0xe3435386c503aa)) (q (w 0x38c1f4405583aa 0x91422d8a8a814f 0x1b6c4df8431091a 0x1a5433f86990bc2) (w 0x1fcc1f4410d8356 0x1ec4d583a105c2 0x1b540d5810d08ba 0x1a642f0838d0d8a))) (q (q (w 0x15426786950cfe 0x1584368410d83aa 0x754570810c82ff 0x1a343ef86d502fe) (w 0x16820bfc055099e 0x1614450848f055e 0x8c45228123034e 0xac3b7822d0466)) (q (w 0x21c420e8a2f0946 0x1bf416b845d1422 0x1df43ef82750df2 0x19c05d80dc83bf) (w 0x25c1bb824b00c6 0x157c2ba862b02d6 0x47414f85a7013a 0x107451789ab055e)))) (q (q (q (w 0x117445089a710e2 0x29ec36a81ab05ae 0x1df433f81df0db6 0x1a542f085690fbe) (w 0x9d426786990d1a 0x145400d81fb09ca 0x154086817f07e6 0x190202ac6d303aa)) (q (w 0x140c4494097921e 0xccc25740bb9426 0xfbc5098a8109fe 0x22bc50d410d8fbe) (w 0x5ac0f7810c82d7 0x8c43ef87631146 0x77e243803e82ff 0x25220f4c33512f1))) (q (q (w 0x54c2cf8173024a 0xcd44af41ed8456 0x7a44af41ef916e 0x105a0f4c45d116e) (w 0xee20fec4a3066a 0x2662103c51d0c86 0x6fc1038231021a 0x5fc2b1410d8da2)) (q (w 0x436368810d0d8e 0x191407082a10425 0x1eac2c0823b078a 0x26620bfc38d0a2a) (w 0x5fc36d823103de 0x5fe36a86d1039a 0xf14314845b0c81 0xe3411886db0a2a)))))) (q (q (q (q (q (w 0x5c07c41ef8da2 0x25c4472824502c6 0x1b6a07cc9bf0862 0x7bc1e380f903d2) (w 0x1b4408686d502fe 0x1d8c3ef877d111e 0x1a342f085cb0ebe 0x4dc26786990d1e)) (q (w 0x1b1a07cc1d500aa 0x8c479875505b2 0x8a411680bb0a06 0x228c3b186c9026e) (w 0x65a05dc4690fbe 0x4ba086c51d0be6 0x434093851d02ce 0x8a086c38d039a))) (q (q (w 0x2ec50940238a76 0xe8408640bb8fbe 0x8c36380bb1502 0x131c34c868d0a82) (w 0x1b44364851d071a 0x3e40ea8055040e 0x2ee07c8a468047 0x1b4436a845d012d)) (q (w 0x18f2011c0230176 0x25e2c587391316 0x13d423b816d0421 0x1ce410d863d012e) (w 0x10a4224858b0266 0x4c11c4097839a 0x150434685a503a2 0x2ee0df84c90d32)))) (q (q (q (w 0x116c52181a70919 0xf1405d862900e2 0x145421885a50daa 0x15041f981fb137e) (w 0xe3434a867f0d32 0x1d8c3ef888f037e 0x1b6c5a584c90d1a 0x8c04b813703aa)) (q (w 0x107200dc01b00aa 0x25e3ef887103e2 0x26643b781fd12bd 0x228205dc45d0462) (w 0x16140d385a1087a 0x10740158123148a 0x1f7c13a82d710e2 0x8b43be845d145e))) (q (q (w 0x2844251876f0466 0x4cc36a845d0176 0x1f7c3be867f03aa 0x1a6434686950b96) (w 0x8c02a81370992 0x1df453c401b8036 0x1a4a05dc45d0fbe 0x116c24582e1014e)) (q (w 0x19fc12083c50a1e 0x8fc36a84c70d2a 0x1b6c4df85150862 0x3e636380a7871a) (w 0x1a3407c82310175 0x2a05dc6d5099e 0x7fc043821f004a 0x1b244e289e500fe))))) (q (q (q (q (w 0x75409986c70176 0x1b4c01180550036 0x792011c60f0037 0x16da012c4f902ea) (w 0x1b4436183570742 0x8c432384810d8a 0x1b24260801a80ab 0x1542b181d48177)) (q (w 0x75428e8a03071a 0x15600d85890046 0x1b5407c81ab1345 0x1a642f081cd0d8a) (w 0x1540ea80f9899e 0x268a02ac0bb0046 0x6ac086c6990bc2 0x57411f4123899e))) (q (q (w 0xcc0ec814c825f 0x11d417e841f025a 0x13dc11f802f127e 0x285c09786a9084a) (w 0x6c198851d071a 0xbe02a802303aa 0xbc01180a703a9 0x13cc160805c8067)) (q (w 0x1af402886450632 0x191c0cd81ad01aa 0xe3427b88091346 0x131c34c85e10daa) (w 0xbc01181d50462 0x29e00d85890066 0x174402e801d0659 0x7640a7405d806e)))) (q (q (q (w 0x743ee412d829a 0x17402f805b07c2 0x6b406a86bd00a2 0x20244d186470336) (w 0x8c41c6821f0442 0x1a5c2fb86990bc2 0xb04030401d899e 0x9427c8149056e)) (q (w 0x1763058032804b 0x1af2012c1470049 0xe3401284f90efe 0x29c01786d5003a) (w 0x75401180550066 0x9aa00ec05d01aa 0x66c40b83e10606 0x1af4020804f021a))) (q (q (w 0x2c361860b01ae 0x74043808f011a 0x15401181d5099e 0x6c2c480a70066) (w 0x960318080803b 0xbe27c840303c9 0x1a9c0ea80f90045 0x2ec0ea838d003a)) (q (w 0x6401b84468067 0x1af40cd8051025a 0x17dc06a80d7048a 0x1a6434b86470bc2) (w 0x1b6c36184cf0462 0x1aa41a8824d0442 0x1b2421180a50432 0x271401780199012)))))))) (q (q (q (q (q (q (w 0x75425c840b071a 0xcc011810506a2 0x62017c01b003a 0x1040a640198982) (w 0x91406b819b0d7a 0x133c34c85e10c8e 0x41436d86c30462 0x1fc36481310846)) (q (w 0x21c046800b0032 0x102c08384b9005e 0xcc0118423020a 0x198200cc01b003a) (w 0x1d1c383862d140a 0x6e00c873f0df6 0x18ba00ec2b912e1 0x233445c402384ea))) (q (q (w 0x11541ad862508ce 0x1ec13a8833102a 0x2332017c0d90752 0xbc162879d0626) (w 0xea403d402f81b2 0x6e258801a8067 0x1b1436983450db5 0x1c6200dc01b0d9e)) (q (w 0x1562588019097a 0x15202ec0190dad 0x14a42d5401b8036 0xbc1534055835e) (w 0xe6c1c283970d86 0x10c412884f306aa 0xea4011897107fa 0x1b4436d83ef01de)))) (q (q (q (w 0x1b14369848109ca 0xbe01986d48047 0x8c369807f8db6 0x1fa00dc01b0d9e) (w 0x6436b85110a32 0x1b1c36786d30036 0x146c20284008037 0x6c1c680190dae)) (q (w 0xf943de8a3c8037 0x9d4362805d0d9e 0x8b43db40238da6 0x100411288a880ff) (w 0x8c00d805d0686 0x16a456b82448037 0x28bc17582e5086e 0x19e435b89ab091a))) (q (q (w 0x19843ef865d0bc2 0x1d440d5845d0ac2 0x1cfc37d87470e9a 0x6c28d851d0a2a) (w 0x91a00dc0190046 0x73430740238bc2 0x174259801a814b 0x28e407b81d08037)) (q (w 0x206c1e381f5012a 0x29e0df85cb0a82 0x4fa05dc7ef0991 0xd8404040f9801e) (w 0x41e29685ff16be 0x15043be86ad1071 0x6fc0e9819f0b6a 0xacc221410d89ae))))) (q (q (q (q (w 0xb242548336825b 0xdb43b5412f9296 0x8dc08f8566828f 0xa942eb830a8293) (w 0x576392814f8546 0x9541f784311085 0x9bc39f84f30e8e 0xc2c19f86a7097e)) (q (w 0x7ec39789a1018e 0xb8415182a502ba 0xe041f380e307c6 0x59e25a86cc82bb) (w 0x59c004814f0d95 0xf9c07183e302ba 0x6436540098702 0x57a0aec1fb029f))) (q (q (w 0xcfc25f80350332 0x125c24986cd054a 0x31c06580c90616 0x57415182a50162) (w 0xf8c1f380e30012 0xe0427984f702f2 0xd44d086cc806b 0x2392004c00902ba)) (q (w 0xedc004403584aa 0xeac231850a8013 0x31e1c388408163 0xa7a064c10b109d) (w 0x2344b740cb86b2 0x1c3c0fd870c82bb 0x5d6470875482db 0x116c28783a112c1)))) (q (q (q (w 0xd2c19b4179883a 0xac40bd417f8626 0x10cc244815682f7 0x66615a8378832f) (w 0x119c0cdc78d0761 0x1d403e8af8833f 0xb343db41d5837e 0x7a62d681ae83b3)) (q (w 0x48609082790839 0x24320f7c4330af9 0xdfc1f341fd846a 0x572108c3b7040f) (w 0x28c1a7415d871e 0x84e1ae84ec8147 0x2f210cc78312bd 0x2b0419b40bd808e))) (q (q (w 0xe8c1ec421b8626 0x129419d421f85e6 0xfbc57b893a844b 0x1e5c3af87948473) (w 0x18416e805a8477 0x46c13a84d280b7 0x8fe1c583ec847b 0x1e9a121c1650c09)) (q (w 0xaac130424d837e 0x2174169850684a3 0x1c4015877d020e 0xcac1ba85d90026) (w 0x214c123882d105e 0x8c426b81bf0f5e 0x96e22d898880e3 0x46c45d87cd0d61)))))) (w 0x99e35886610b96 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,9445872500154771898583),(12,139102516093015),(13,1139536064345866327),(14,34156139364759487774007332),(16,8560320691076481851556),(17,29058646048),(18,3099179117818564100100),(19,12080431191),(23,1080933736470290519),(25,572019281996030039),(26,1603340847884836949),(31,7261949488229886841417075192561680),(37,1616848896913981462),(38,1585320401457291293),(42,33852062992223840661471248),(43,3800421137435417001991),(45,7637744768020833730696),(46,139104865656919),(50,1085469776657350801),(53,12654930343813439741990),(54,118209647976595),(56,4686035974915774218269),(57,8117553768722064375948),(60,1720444884832100399),(61,572019281996005463),(63,38386715538020300621201452),(64,3099179116718851145732),(66,3099219652963989602310),(75,124825649622825273462874167),(77,117110270566547),(78,37480722248671019093557292),(79,96718234938697844852711456),(81,67103315912816914850881681),(82,15502860341),(83,8782535928677774469136868375380008),(84,314465485176778209904411656236),(88,14093884491595690663998),(92,1720550988039798831),(93,3121273),(94,56825896815999337094086801),(95,7140200496266264110435792838721565),(99,140202431127709),(100,1044961021927006341),(101,15053106167432971141196),(103,945894393560868001294238335014),(105,1499238),(114,835638),(124,10920688686960706920453),(125,30225285519868054475153412),(126,1387137825644060713),(127,193520556802065),(131,309513120224685469469543284740),(132,828761848849604741),(134,38388006967723750129573908),(135,68629144009654251201440942259461283910),(137,123710025187532),(138,1387168612171005997),(140,1153060607593136285),(144,1612349146650828807),(145,572023680713285673),(146,1787976884513071108),(147,10805518398),(150,13429734148748914237484),(151,108211478892374324280942662),(153,1139543212245655765),(156,1540282755446136851),(157,7261414632850921361004237825884236),(163,4612194980717127794717),(164,38387896273771052065546287),(167,139096341798996),(169,222105577119788),(171,99143871148965503710101574),(172,192968183365676),(174,1013428127954018461),(179,2039894),(181,103374595022295088895549462),(182,1139528367697477686),(184,1769949291864244268),(185,222652312633348),(186,108211478892380371997573199),(187,6652877967325561373997792987021382),(188,7261949466474830362435565902151718),(189,180326148710470),(191,1540282205959020614),(196,1396146124410445839),(198,1387138925356941332),(200,92914571714612),(201,1612345298226036774),(202,1139542110049312935),(203,6653432572926306143529197095141425),(204,32946770778245046251143196),(205,3542202753600629358668),(207,314470321470442572765213671500),(210,66523473641489),(228,9335043388883103547537),(229,15237573608719084118071),(231,3800484193329906098198),(234,767548819398283230912360652806),(236,28715308972093318854197292),(239,487341180580513842831237386019495892811792),(240,933476915841682148304714448951),(244,119687788433222472697184272),(246,51509674140275275643758341775834628100),(247,15680295474735725805616),(253,16979255381),(254,1720444884026351671),(256,9187437916045448609949),(257,1657386792527716400),(258,136351858475049),(259,77379554490088964776173728),(260,1540278906819895303),(261,1022644862607760090003017424928),(262,1603338098971279396),(263,15385134030717125541914),(264,77379554476576516559511712),(265,1711436586065551445),(266,1148517422460141725),(268,4686017992406457892926),(269,114860570999345522087223366),(270,103915996954781),(271,12987016787981905911895),(274,1540298698364862486),(275,1135011021691650204),(284,13209309965288424726560),(285,15385039471619370156068),(286,3800421122591674408982),(287,77380144799408472895103136),(289,66527768715296),(294,66524144902180),(296,11953940565911451246596),(299,122060556427451),(301,1153061707440439407),(302,77380587593332631719747760),(303,1477240606329192516),(307,38387453520386983515840553),(308,7748786737422446591974866388893758),(309,9335079445721628975308),(320,1085494518219399313),(321,4686035998007800537143),(326,1585320400316006429),(333,1153061708514320556),(335,224306412503116),(350,68916889244796382031904925),(360,216055242866692),(362,224854020571180),(363,1860056472676393039),(376,12987070831176427241489),(378,4612235513113439019090),(380,13577312605487772336145),(381,8892267488468502978696),(391,945824577910272770929064509484),(398,17114325164),(401,76473745654669071571689685),(402,8560320693827206938773),(404,118761551667348),(418,4685936918815998140457),(420,66524413354016),(431,1387164214124494893),(433,13209264929289064030255),(444,29017651170518961356374044),(445,136901614297140),(452,139102919516317),(456,139103322218702),(457,77380144799411770892746909),(462,139103053660317),(463,6494042131851214160008),(473,77380144799411771899764896),(481,1139527816062607517),(483,1396163717401862163),(484,130881457555906122228359190),(498,2039934),(501,77380144799408473029337248),(504,169333045501988),(512,1139547610023633080),(514,77380587629359230520828089),(521,76473450434700800018735264),(524,1441203012210237461),(546,1720444885033271343),(565,2039910),(572,9445881516150320775343),(575,77380587588826834210037969),(624,37783101318059662709833774),(625,1499262),(640,7464206539423253271344979938164740),(646,12581143367518601535526),(659,1892472),(660,213858904293420),(661,243207025469734916),(662,218254266122244),(663,563000536660877332),(664,216057927548972),(665,128452426897000134244352014),(666,10847144917140509089798),(667,224851335888900),(668,15385071001765033975876),(670,38387564200847577482453030),(671,31131795439656287464644612),(672,3547445),(673,178674867822636),(674,9187050559192185626665),(678,4686036006804967432279),(679,3320796782121629925382),(680,85770296336469),(681,1724930340168572998),(682,3186967),(684,3252503),(685,4686035992510108131383),(686,1607847196626649136),(690,1477219165248200709),(693,37782363340203724858834988),(694,33853944789819433645621292),(697,38085258954455229361668140),(700,10469777441),(712,1819630179841876000),(713,38387195049768031000723464),(714,38388006967749042118557776),(716,3547433),(718,213861052039244),(719,217707194990636),(720,216060075294796),(721,222105241501740),(722,66524144902164),(724,222657145061452),(727,3350833),(728,218259904036963),(732,169328750534676),(736,3383607),(738,4685909891718528278550),(741,3547447),(743,1031444175731146949),(750,201766424133708),(752,3547457),(754,14315123807345938309124),(755,3252549),(756,3318085),(758,3318087),(762,3481929),(763,3514697),(765,13208364209365737463849),(766,175932330221630),(767,217709342736460),(768,3318111),(772,33853465129440271045066768),(773,69827108986912),(776,11437373169107428777991),(779,14020088513049064480837),(780,33854018585804027250196524),(783,3449175),(790,13208332683068834242601),(794,93089243672388033121927172),(796,1540287703718518871),(799,544988887400448032),(803,8120680480),(805,9445872508951536083157),(806,1153060607929000124),(807,196271215165548),(808,9445746396616224022561),(811,31133566412661804285370376),(813,3449191),(814,3481959),(815,1612356293946564678),(825,77380144799411771899838671),(831,3481969),(845,1477242806694608904),(846,126037453499358650271760469),(847,1720444883154198590),(848,1837530776884428881),(849,544961945942671368),(850,563017030878871584),(863,33853944789827131569438764),(922,1477224662940442631),(938,1540287703718486098),(940,1720444885033271358),(942,1720444882952806462),(943,3416421),(945,3383639),(947,108210298300744259275636758),(948,3416445),(951,14093884496544566927422),(956,1396149973036736534),(958,3383679),(960,1612349146651205702),(962,77380144799411771631329440),(964,563017030140674077),(968,1544781406935744532),(971,3416405),(973,3514721),(975,1445708813008764960),(980,1720444884831944759),(982,103366442385460),(987,3320765255823988736044),(989,544965795038658580),(992,1153060607593193629),(994,121510330744989),(995,3416373),(1001,3514709),(1002,138544975421525),(1004,13909417040410885677094),(1007,3383655),(1008,2941285),(1010,77380587521269540660576461),(1011,13134545706772720951337),(1016,53198639728292136364343429),(1018,136901613240372),(1019,1396185707164614694),(1020,33854018585810625662386222),(1023,1724930340168548422),(1024,3449161),(1025,9664012297),(1026,3320765255821304053764),(1030,169328482099236),(1031,178676679950412),(1033,114861087508182335874703396),(1034,12618144956902162448454),(1036,108210298332287599078989862),(1037,1396149973036736550),(1041,1711437685778645084),(1042,1396185707164639270),(1043,23689936928),(1044,136901614182452),(1047,279252317310812180),(1051,1711436586065731629),(1060,13577366650332836921392),(1062,945824577910313307724025806892),(1063,1044961021926867077),(1064,1540278906014556182),(1068,76473745654672370307825840),(1069,8117553784115428565140),(1070,1720444885033271351),(1071,14093884498192760496183),(1073,1612349146651090982),(1076,77077913344508114605703313),(1077,4612235505416387600413),(1079,1612349146651058246),(1080,15237506057473788264470),(1081,7674638264415596716168),(1085,66497856833787026402869393),(1087,8781474434586324025489),(1088,38387490413869084560539692),(1091,34156213174254881468710950),(1093,68727665008732),(1094,69827377963100),(1095,13209409044479287418887),(1099,572025880273731646),(1104,13577375657532561612848),(1105,1612345298226176038),(1106,208915733127260),(1109,1720444885033402430),(1113,13208332681418425950249),(1120,12987016787981905797152),(1122,1711437685778686053),(1123,208915598639163),(1124,1720444884831576111),(1127,14094708658021262041135),(1132,1878069770868924493),(1134,1612345298225864751),(1143,210015244501051),(1145,1612345298225651719),(1148,1711436586065633325),(1149,175930383753248),(1151,14021128846212858257453),(1153,1711436584051941421),(1154,972895727079120967),(1157,14093884496543492988990),(1163,572024229194088480),(1165,945824576877196547209141010476),(1166,1531292599561445461),(1170,1824027674583752780),(1172,1585335794821480477),(1173,1441185968370745361),(1174,1711436585126035547),(1175,1720444885033402462),(1176,66498484090639526938181777),(1178,959367887847800989),(1179,6493974569610130817159),(1182,1603350193599430733),(1185,108211847827261846859669536),(1186,2990405),(1187,1396172513025081391),(1191,7674638256168252850309),(1193,68727597662291),(1194,544997683829129248),(1195,1585320401456857105),(1199,14093884491596093440062),(1202,100615448576132),(1208,1603340847884836900),(1209,14020966716625668907040),(1210,572025880273862718),(1211,544969643463712806),(1213,169328482099220),(1217,3800484193329906098217),(1218,76473450434700800018350225),(1222,1139540462392541341),(1224,1139547610023633044),(1225,1720444884832075831),(1226,1139543212447015076),(1227,1396185707164614678),(1228,1396185707164639254),(1230,572025880273731639),(1231,15385134050509878386741),(1233,175930383720496),(1235,202317723713553),(1236,1135039063399170237),(1237,1657386792661942313),(1239,72845344589573134576918664),(1242,175928370511901),(1246,126035018141776923609833493),(1250,1031424932129874068),(1251,6287802009404685512048074960191492),(1252,886464203846024866999950450725),(1253,1837528577726980174),(1256,114860054490519156277485638),(1260,63144577091463314241497409947485487110),(1263,15385147558008279416877),(1265,1603336999258464292),(1267,828762948495523990),(1268,572023676820930598),(1269,1477240606530576454),(1271,1657386792662081584),(1273,14093884498193632993367),(1277,12987016787981436035104),(1281,1153060607123431581),(1288,1612349146651181143),(1289,1612349146651205719),(1290,13909835940602944553030),(1292,4649011904371877331020),(1293,1540287703248683030),(1294,1396163716931960851),(1295,15385147574503101579341),(1299,8412706206641256824964),(1300,26296165952668867930267652),(1301,1657386790648406055),(1302,93702007797182400056147986),(1304,38386900045993434027507756),(1310,2039862),(1314,17531416839961858464342022),(1315,1032246),(1317,1819630175009447968),(1329,14093884498193834369086),(1332,1477237308465479748),(1333,13577366650333441073200),(1338,4686017981958345646118),(1339,1612356293946564695),(1341,13909417045360365723689),(1342,10773132750418941878293),(1343,13577375657532226019376),(1344,15237582618667923464254),(1345,11843381709105365966910),(1346,13909417045359224873001),(1348,1711436585126027349),(1352,544992185599803414),(1355,208915733127276),(1356,4686036006804967055413),(1357,13209409048328652177495),(1358,4686036005155699957847),(1361,37783433354955438108090450),(1363,1387164214124494889),(1364,1531279404348096532),(1366,169328750534692),(1367,14093884496543895789647),(1368,1540300898462031959),(1372,210015244632123),(1373,1657386792527724585),(1374,175929444253737),(1375,1787976886391980036),(1377,208915598770235),(1379,14093884498193834369118),(1380,175929444253741),(1381,1657386792661942317),(1384,13909408048608216727629),(1385,4686036011203685048382),(1386,30829748429675369062522886),(1387,222109872152620),(1389,945894393560868001294238400574),(1390,15385147574503235821645),(1391,309517956776577237111638802478),(1394,1612356293946564646),(1398,15237474527328594223145),(1399,1585335794821341216),(1400,240189082819664412155060797484),(1401,27203708975712865108738092),(1403,1612345298024652847),(1405,1441205211233591313),(1406,1657386791655301168),(1407,1477228511097069575),(1411,1139543211976859805),(1413,14093884498192559104071),(1416,1531279404482338836),(1437,1657386792527724561),(1445,2089014),(1447,2089062),(1451,13429788191944442880044),(1454,1333091880732368901),(1455,1783494178157273166),(1459,1711436584052170821),(1460,1387137825308483604),(1462,10920963408737201324040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9be118811b0a79 0x206212ec30504b9 0x25c213bc5cb0cb6 0x9f621b88a102c6) (w 0x141c35d82770d69 0x68e0d1849084ef 0x55a142c0bb1045 0x1df456d42878bce)) (q (w 0xa3a144c45d0fbe 0xeac1718505059e 0xa5c014827e8517 0x37c0514029851e) (w 0x1d5455f85fe8147 0x195a13fc3a908ce 0xe2c153429d8352 0x1ce1c380728543))) (q (q (w 0x2bea150c37f0541 0xb1c09742a38462 0x82e1d4820a825f 0x942152c431152d) (w 0x5a41fb812d128a 0x23cc13f4251802e 0x1d5419e82590626 0x187c32d893d07fa)) (q (w 0xea435986b50ebe 0xaa654e827507de 0xc4c13f82590ac9 0x284c19e893d0056) (w 0x9d415488a30eaa 0x187c359875f0752 0xfbc35a865b1002 0x42c427800a84ff)))) (q (q (q (w 0x7ec366410b8016 0xaae21186c48553 0x1fe2154c2a90d95 0x61424282d30696) (w 0x178412285090a0e 0xad4346877d0d32 0x1da445284d709d6 0xabc3db42b38d1e)) (q (w 0x92c12384ef0306 0x27a20c1c973118e 0xad42ee42b9894e 0x135c44684eb04d2) (w 0x178426b84ed0696 0x1df434787690d32 0x225c16984c90d1a 0x12b4104426992ea))) (q (q (w 0x7d429a81f6857f 0x208c129825e8583 0x22042d1817b02e6 0x594275425388d2) (w 0x10440f9425f848a 0x94c19981c50396 0x225c1e3816b075a 0x1a3c3b486990b96)) (q (w 0x223c13a86970bee 0x132434687df0ec6 0x1d54189825282d7 0x5ac11a85030272) (w 0x1a3c3b48275111e 0x17dc34687df0ec6 0xa3a0b5c4c90d2e 0xb5c165844304b2))))) (q (q (q (q (w 0xabc4f542538b52 0x1a3c3b4817b1046 0xb1626386970bee 0x94c16587350a59) (w 0xcdc18983150f6e 0x28c4335892f067a 0x1d8c2d182d50b3e 0x146c32642538efa)) (q (w 0xb3e2688404858f 0x89a11dc2550475 0xd2c276422782b6 0xbf415342d989b2) (w 0x8c413b42db8602 0xb7e06b892a85bb 0xb9e0fd80190e41 0x2232166c2cd1615))) (q (q (w 0xb2449742ef816e 0x63c20e42cb8596 0xeec1034187830e 0xc343c88a1a840f) (w 0x99e22e826685fb 0x1a342e587df0ecd 0xc0e08d84cd0d32 0xc2e057838306a5)) (q (w 0x14da0f6c94703d9 0x110454b431981da 0xea4222432b8ed2 0xbac2ae893c8667) (w 0xdbc551433b8866 0x21440fa433d887e 0x19219fc5c10ec6 0x15ac27440658376)))) (q (q (q (w 0x177c3cd820a8377 0x3640a3420b8bb2 0x12b402588b2828f 0x26d2025c23d0956) (w 0x110c544423d8462 0x2a5a1a6c66b053e 0x36c4ab434f8486 0xd4e097829e86a3)) (q (w 0x13a20c1c18307bd 0xabe1b483d9055e 0x68a1a6c2d50699 0xea44ce41a38876) (w 0xc6018813486af 0x185a09ac3c10765 0xae413b435b8562 0x84213bc2310236))) (q (q (w 0x8d410742118682 0x1842107c4df038a 0xc940f34235857e 0x64003871e83cf) (w 0xafe28e87e48573 0xc9615c83570e81 0xb0a1b5c38710b5 0xc2a161c305089e)) (q (w 0x233c29943058776 0x640fd87228617 0xdf616483de86ef 0x75a05dc0bb152d) (w 0x1caa0ebca9702d2 0xae439442e785ce 0xdfe25f86cc8573 0x1b621c0c9250b21)))))) (q (q (q (q (q (w 0x51c36143838552 0x1d7c3b48812828f 0x9c412943858866 0x6ac5354387909a) (w 0xe5e04381e48717 0x54c04a801302e5 0x28740e881d306be 0x172c2a0881b03ee)) (q (w 0xac0ea41f7837e 0x7560df81f503e6 0x7d6118822f0ae5 0x3421d9c1810489) (w 0x2f2028c0510482 0x2ac0288215043a 0x13740cd40518106 0x2f6169819a8107))) (q (q (w 0x118c27040d19326 0x9062ce85e48337 0x74a08ac11509d5 0x6fc03888a5016e) (w 0x6fc118882e816f 0xc9e2e783268773 0xeee219843902ad 0xa9a1a7c34f15ad)) (q (w 0x114196826500e6 0x1a32039c0df0f8a 0x99611886990792 0x1b1a0aec15d0d8d) (w 0xc0415f408d811a 0xc062568114857f 0xcb623288c9091d 0x92c275816307e1)))) (q (q (q (w 0x78c36342438486 0x42608486c683c7 0x1b1a0f2c1e50d8d 0x21c36340898112) (w 0x76e0ed86c6810f 0x1b1a047c08f0d8d 0x7fc36341038206 0x85e10b86c683ff)) (q (w 0x1b1a082c1050d8d 0x88436341dd83ba 0x92e3e086c68443 0x1b1a10ec21d0d8d) (w 0xaf4363406d80da 0x6560ca86c6857b 0x1b1a1e0c9350d8d 0x80436343c9938a))) (q (q (w 0xf6650186c68403 0x1b1a1f0cb070d8d 0x843634215842a 0xf0e1e186c68043) (w 0x1b1a013c1cd004d 0x42c36340c98192 0x7360f386c68217 0x1b1a0f3c3970d8d)) (q (w 0x14436343978d3a 0x1c94259872080a3 0x141c05e875887cf 0xb3c26a40bd89ae) (w 0xfb602987f0859f 0x17840fb81530765 0xf9c0fd872a8767 0x87443d821487e3))))) (q (q (q (q (w 0x79610b81e4842b 0x164a193c341064d 0xd840cf43f78352 0x67e4468975112e) (w 0x67e0cf83751119 0x22ca1c9c0e10725 0x7ce3ef81f30956 0xfe634c868d0b96)) (q (w 0xff611884b90e4d 0xfe21ffc1fb0db1 0x3a45b643f98236 0x8e11880228807) (w 0x110a133c23104cd 0x6ac53f42b5856a 0xb7608d82dc880b 0x25da205c0d90dc5))) (q (q (w 0x3ea0c5c18b031e 0x277c27784db0866 0x26207dc7691116 0x1fdc0fc802d038e) (w 0x18642ac811b07f2 0x8c434c85cb0b3e 0x2b0c07782b4805b 0x1a642a08155155a)) (q (w 0x20520e3c68f0ed2 0x120c32f42b5882a 0xcda208c4ef09da 0x9ec3b187df10de) (w 0xd3a20ac3a708be 0x1784123868f0ed2 0xe1a1a7c4cb0d32 0xf6a1c3c4d70efa)))) (q (q (q (w 0x24c220bc3a506b2 0x5a4246441d8732 0x3120d3c1a703a2 0x2032044c0450112) (w 0x28ac57240c582c6 0x1df43ef845d065a 0x58e34a867f0d1a 0x1afc2b682d31571)) (q (w 0x23240c08ae483a3 0x206c01587788303 0x20a420082a885a7 0xaa402e86cc883f) (w 0x64154441f883e 0x1ec1e286da8843 0xf8c01383a10daa 0xd0c167842d08fe))) (q (q (w 0x1b3436b838d0a36 0x5c203dc2a9083e 0xb043bc8585045e 0x160df800500c6) (w 0x7b40f883151435 0x35c0ef81ae82e3 0xf1c09280810b5a 0x5c419f8247048a)) (q (w 0x251c44782751426 0xeca040c7df0ec6 0xff416980a702e6 0x3dc04082e7000a) (w 0x1a344bd880d03ee 0x1a5c2fb85cb0bc2 0x133434c854106be 0x1b340fd8019037e))))))) (q (q (q (q (q (q (w 0x4dc20f807b0572 0x1b3400d82a8800b 0x22c0394005800a 0x2ae41198a308037) (w 0x11745318ac715a2 0x1da441b868d0efa 0x34c039c4d70d1e 0xe1a03dc6db0992)) (q (w 0xea41bc40819462 0x284c47c8467061e 0x944149408b89ae 0x6a44018145052a) (w 0x22c36883c90d8a 0xb1444680bb02fe 0x1da434c859904ea 0x1df43ef87630d1e))) (q (q (w 0x133434b85f70d1a 0x29e35e84c10da6 0x14c17f806500bd 0x107406082a7015a) (w 0x1b3a032c0df06d6 0x21fc183845b13e6 0x19410e82fb036a 0x51409f80370222)) (q (w 0x914116825302d2 0x1df405c80df011a 0x744187406589ae 0xf2436280650342) (w 0xd540bf808b0da2 0x29c44680bb0172 0x1b5426b80b3011a 0x178413a82c5062e)))) (q (q (q (w 0x1a3c3b486990b32 0x17dc3be87df0ec6 0x1b4c266868d0d2e 0x4f40d740658982) (w 0x18240c985af052a 0xc3c1d781d11396 0xa1a045c27502ca 0x43a053c5ff0c12)) (q (w 0x1d8c1658467075e 0x23e456b40ad8efa 0x35c04580a7048a 0xdb405685a9069e) (w 0x223405d80b902fe 0x1df42fb80650d86 0x17843b487630fbe 0x1a64347868d0d2e))) (q (q (w 0xc5c13a84cd058a 0x1b6426086d309ae 0x22e00386ca80cb 0x1b6c36c807b00ca) (w 0x1b32032c3310842 0x1df4067407b8986 0x6ea060c45d0fbe 0xdbc35f40cf9586)) (q (w 0x11a4067888d05b2 0x97c284850708ce 0x1a342f087690efa 0x33e26586990d1e) (w 0x168a069c4d90425 0x15c2d840f79586 0x34c2ff83f5020e 0x267c40684eb114a))))) (q (q (q (q (w 0x135c3e3876915ba 0x1d403e81bf061a 0xbb402c829080af 0x15bc2ff854f01ba) (w 0x1ea409283ad066a 0x91c12289990412 0x170c2f8861d0d66 0x1f403a80570bb6)) (q (w 0xa0c26b886b061a 0x97c09640578ab6 0x198c554831f09d6 0x16743e985db0d5a) (w 0xdbc2de87c70a82 0x14bc4bd810d06ba 0xc3426b855b00ae 0x1d617b8b3a80af))) (q (q (w 0x1da434c85e10305 0x1f634b879b0d1e 0xbc420b85a9069d 0x132c34b879b01b6) (w 0x3760a886c481a7 0x1b12086ca1f0699 0xb2c50a4105820a 0x1652087c68d0efa)) (q (w 0x92088c43906d2 0x15e436740258026 0x1b3425e8064825b 0x36c36740658986) (w 0x4fe25b86d6826f 0x178455e406580ca 0x51636a84c90d32 0xb0a087c271021d)))) (q (q (q (w 0x640b6415184da 0xb9c1f841658e1e 0x60e09b86bc82e7 0x52209ac5170269) (w 0x156c1ff414988d2 0x6060c281808327 0x2e20c2c4650335 0x37c10a40b989ae)) (q (w 0x2b613d80ac8337 0x26f20cbc439032d 0xfbc0e7803509ce 0x17d44e486c50322) (w 0x83417e86210cba 0xc3450d861d0ebe 0x1b1201ac25507fe 0x6dc3624191885a))) (q (q (w 0x6be0dc86c48353 0x1b120dac42b0d89 0x109436241b78852 0x6ee0de86c48373) (w 0x1b120d9c1b30d89 0x10c36241b18362 0x10602086c48087 0x1b12081c1030d89)) (q (w 0x4a436241bd83fe 0x4ae09586c48253 0x1b12098c1310d89 0x20a436241018202) (w 0x52e0a586c4839f 0x2a5a0a6c14d0d89 0x41420441d18806 0x228c3f089e283bf)))))) (q (q (q (q (q (w 0xb6403e41ed87de 0xf7c164868f0ed2 0x1eda03ec6970f36 0xda41d583d1065a) (w 0x6cc0af41f789ae 0x98c20641af835e 0x53c36c41fb8896 0x1ce03984cc829f)) (q (w 0x7fe1cc8263065d 0x1df44af89050511 0x8c402b83fe8413 0x8361568a1880af) (w 0x63204ec2eb0139 0xa7a00ac017002a 0x138421c8aad0632 0x2bfc2f38260831b))) (q (q (w 0x10e40c685ff0002 0x7ac0b840018866 0x636020893682e3 0x7ae11984691155) (w 0x1e044978af703b1 0x135c1f788810a0e 0x110407a83fa83b3 0x19ca07ac4410c9e)) (q (w 0x4144ca4213877a 0x17ec3694215836e 0x84411f82a684a3 0x44a108c34107d6) (w 0x12ec3664113840e 0x9b6365800704a7 0x2bca141c0650d91 0x91421d818f08be)))) (q (q (q (w 0x63e0d68075134e 0x4bc50c8139020d 0x5fc0bd818f007e 0x150a07dc01301f6) (w 0xbdc03a83bb0876 0x63e02982a68273 0x25e114825b012d 0x1a6c007800d0f75)) (q (w 0x6b417c400d802a 0x5f415b8308801f 0x56023806100b6 0x140202dc3ff0d99) (w 0x1a642a0800d05e6 0x1a5433f86970bee 0xdf404f40618996 0x1364fd8367009a))) (q (q (w 0x230204fc2bb1351 0x83419c417d86d2 0x136455d820309de 0x6ac41b843b094a) (w 0x3e607c86a2841b 0x3f20f8c1f1024a 0x1bc4bd425b837e 0x10c005406f8652)) (q (w 0x17a40ab42878082 0x24a41b6807c8523 0x63203ec6970f36 0x6c153800b0092) (w 0x4140db814c853f 0xade02183ec855b 0x2b0a03ec0d900f9 0x1b0a15cc1550d7e))))) (q (q (q (q (w 0x12fc36942c180fa 0xb2649289548587 0x1b22165c4bb0db5 0x18c0e942cf8986) (w 0x63c02f42e78a5a 0xa9a02fc0df135e 0x6ec4d7805f05fe 0x8c40ea85a480bf)) (q (w 0x133434c82cf0b96 0x2b520c7c2cb0662 0x19c03042ed9592 0x1a3c26f820f0ede) (w 0xac118868d0efa 0x1a642e58997104a 0x1b2a030c1bf098e 0x4740a04067831e))) (q (q (w 0x98414540398072 0x19a407686bf0bd2 0x2b0c0e38aad154e 0x1a642a081550382) (w 0x1a343be868f0ed2 0xda426b86970bee 0x12c436b40ed86b2 0x17e06f805e823b)) (q (w 0x101a0aac4b50dad 0x11ac36b418f8556 0x2c00f80148383 0x30c0c680ab050e) (w 0x88c0ad80df0392 0x1b2200ac0470352 0x104c153401f9532 0x14741df80e10726)))) (q (q (q (w 0x2ae020800a808f 0x4d428b8393054d 0x84c15340c381c2 0x2628e82bf0012) (w 0x1b2a09ac1b1073d 0xef4193415b8faa 0x9cc1d8418d876e 0x7262a886ca8353)) (q (w 0x8dc0c48a2b0615 0xa7c0d881188313 0xe2400a80a30796 0x2200ac0df0736) (w 0x261a0838d031a 0x28e08b81810285 0xe9449286a10221 0x52c01880dc8223))) (q (q (w 0xe3c06380c28063 0x22940cc84ea8187 0xd5443440dd89ae 0xeec22f880e822f) (w 0x141208cc491091e 0x1e7c11e41438ffe 0x1374402418181b2 0x245c10582e900ee)) (q (w 0x36411e81810772 0x25404982310752 0x209c1a840778b8a 0x2a0c4da418181b6) (w 0x4d40af418d8752 0x666012880c826b 0x153a092c12516bd 0x1434035831b1562)))))))) (q (q (q (q (q (q (q (w 0x1b4a035c275061a 0x1b6c105c4b3005e 0x1b3c36b81550d9a 0x1b32109c6d70962) (w 0x1294275422382aa 0x98620086ca846f 0x19e412386510915 0x117411882890bb2)) (q (w 0x12c427986db0862 0x146c1a1838d0d92 0x11ac13a82a908d6 0x55436686d70db2) (w 0xf9400f846a8517 0x4fc10986d70516 0x1e14153401f8daa 0xd0c11f82070226))) (q (q (w 0x50a070c0e10227 0x4fe1d7846704f6 0x1352070c51f01c1 0x21440641438646) (w 0x16d4042c1bf03a6 0x1dc5408093012a 0x1b241d482310b8a 0x70436b86db096e)) (q (w 0x28f203bc1550d9a 0x5da0e0c6d3068a 0x113420341d387a2 0x12c403b41018202) (w 0xe9c09d40778dae 0x4cc00242078746 0x35436180710db2 0x1b6c364811301c2)))) (q (q (q (w 0x7c28f84b1096e 0x7e36b81550d9e 0x7a038c51f0c95 0xf9200fc6cb00ee) (w 0x1b3400f86d700ae 0x7e36b8a3d02aa 0xb2202bc0710009 0x62c0c44077851a)) (q (w 0x1df434c85cb037e 0x132c34a867f0d1a 0xb4c17640e1803e 0x8c4030882501c2) (w 0x1b5436786db05e6 0x132c34c85cb0bc2 0xd8c4f74061803e 0x1f7c34c85cb0316))) (q (q (w 0x132c34a867f0d1a 0x44456340e1803e 0x167c17389968223 0x384565812103fa) (w 0x1b6c179800d08ba 0x19fc03086d50d9e 0x15043ef877d0bee 0x1a3434b86950b96)) (q (w 0x7c0df84cb0d32 0x118c1d58504801b 0x17b4158802880c3 0x52014c3810756) (w 0xea401440158136 0xbcc4aa859107be 0x540334029803e 0x29600f80a50d9a))))) (q (q (q (q (w 0x2e441b806100fd 0x135c159836906b2 0x60c05286d9114a 0x1b4c29180290af2) (w 0x1b2436786d5098a 0x1da434c85e1001a 0x17dc346877d0d1e 0x1b6c26686970f36)) (q (w 0x1dc3614029803e 0x44436c80150af2 0x148c2d182d50d7a 0x2b2c0338ab9001e) (w 0xcc22e81630d9a 0x1df43cd867f0052 0xbcc34686970d2a 0x1b3c36d86c9099a))) (q (q (w 0x7c262800d0daa 0x3e2d2801e801b 0x56369802706fd 0x1a5433f86db080a) (w 0x7c00686cf099a 0x9e5a7800d8daa 0x55a014c359043d 0x23fc07b406184e2)) (q (w 0x9042f388dd032e 0x442ff85a90232 0xfc5224011852a 0x16420d802b027a) (w 0x128c11284611206 0x2744463848b0922 0x441b4843902fa 0x105413a8a69052a)))) (q (q (q (w 0x1e6c33f8029004e 0x1da43b187df0bee 0x1a3434b86950ebe 0xbcc0a784cd0d1e) (w 0xc5c36a86cf0d9a 0x7c006826d0976 0xbac041895e801b 0x58c119807905ca)) (q (w 0x6a2008c68d0efa 0x8c44c9828909ba 0xce2013c45d0efa 0x25d2014c31305b2) (w 0x75c44087b7030e 0x1d8c0568ab1058a 0x7c2dc82750fbe 0x257c30080268057))) (q (q (w 0x251c11881a70b46 0x15042e583cf037e 0x2ae434a867f0d32 0x131c346877d001a) (w 0x1b3425d86db08ba 0xb3c00a86d5003e 0x1cc0a740598d9a 0x7c00a86d5000e)) (q (w 0x3ec126407380b2 0x6fc447897b128e 0x1784347800d079e 0x1d8c34c85410b96) (w 0x1a5c2fb868d0fbe 0x9d426386950cfe 0x5436a8007029e 0x2d2c0398059003e)))))) (q (q (q (q (q (w 0x53a006c0730db6 0x7c02c8073800e 0x12a44ec875480ef 0x22cc50e845f0946) (w 0x6fc11a811b04a2 0x1da434c85410b96 0x1a343ef87630d1e 0x1dc207800d099a)) (q (w 0x16413a801f0daa 0x18c0004079802a 0x2b4c05d8871030e 0xb5c558802b08ba) (w 0x1a3c3b486990a82 0x17dc34687df0ec6 0x7c00384cd0d2e 0x1dc02c84e304ea))) (q (q (w 0x1b2436a800d002a 0xe24023400180f2 0x1c3c25d871c801b 0x1660b2871a808f) (w 0x1a642e5823103a9 0x268a03bc01f0992 0x18c31a4079818a 0x14c42ab8a2d0006)) (q (w 0x26640df89470a82 0x1a642e5823105a6 0x12ec36d80150992 0x16e2001c01f0d9a) (w 0x178411e80030332 0x8c416989990a82 0x172c36684bb0db6 0xc5c00f84c90d32)))) (q (q (q (w 0xd04037826a8007 0xc36740098012 0x1b342a080010012 0x19c00f84c90d32) (w 0x1b64167801f0d9a 0x1dc01240038d9a 0x2dc4bd880d05a6 0x23ea004c2311332)) (q (w 0xd6448d87b707a6 0xb3a012c4d7155e 0x15043b480030012 0x132434c868f0b96) (w 0x7c36684bb0db6 0x261f780f48007 0x17842a08079059d 0x1b6c00184c90d32))) (q (q (w 0xe00f86cd0976 0x128c2528175020d 0x277c08a80f302f6 0x223c007824d0126) (w 0x1a642a08275037e 0x1f7c3b1868f0ed2 0x133434b85f70d1a 0x35c0f4400f803e)) (q (w 0x91c12280850a5a 0x4c4e38171078e 0x223c4a3897b049a 0x172c2f08007037e) (w 0x1f7c3b186990a82 0x4e00f84cd0d1a 0x9456b841901b9 0x22340f5802b0b52))))) (q (q (q (q (w 0x9d405682c51562 0x1a642a085e1000e 0x1df43b1868f0ed2 0x9600f84cd0d1a) (w 0xba41b48b67051d 0x1b2401284e280c7 0x53c00084810026 0x7c00a8003000e)) (q (w 0x135c18088148027 0xf5c4a98754804b 0x17c01b829507aa 0x60c01286db018e) (w 0x9d400083cf0582 0x17dc34687630d96 0x1da400982430d2e 0x1a642f085410d1e))) (q (q (w 0x54003814f099a 0x37201bc01f0006 0x2b4558802b05de 0x1da434c8541000e) (w 0x133434687630d1e 0x89408a402b803e 0x150413a81bf001e 0x1d8c34787690d32)) (q (w 0x2d2c00f84cd0d1a 0x90c01b802b0db6 0x17842a087690026 0x1c34c868f029e) (w 0x7c00a8003099a 0x1da407688c6801f 0x168c00f84c90d1e 0x1a343be80070666)))) (q (q (q (w 0x1eda009c01f099a 0x29c15c803d0146 0x762015c01f058a 0x4c01580ef155a) (w 0x2ac405682c50b52 0x1a642a08599000e 0x1f7c3b1868f0ed2 0x1a5c2fb868d0efa)) (q (w 0x4e13a801f099a 0x15b40ab821b06a5 0x1d8c3478769000e 0x1a5c2fb868d0fbe) (w 0x17ac13a801f099a 0x4bc148402b85aa 0x5fc0e386bf0cd2 0x1c4638ac302f6))) (q (q (w 0x1f7c3b1868f0ed2 0x133434b85f70d1a 0x5e201bc275003e 0xf4053406784ea) (w 0x4c00481d1004a 0x135c55880ad058a 0x1a642a08599000e 0x1a343b1868f0ed2)) (q (w 0x7c26686970bee 0x61c122400984ea 0x11bc53b4013833a 0xa640bd867709da) (w 0x1da401b802b05aa 0x17dc34687df0d1e 0x9d400f84cd0d2e 0x96429f40098012))))))) (q (q (q (q (q (q (w 0x243f388a3154e 0x1a3c3af86990a82 0x7c266868d0fbe 0x2d742958a908013) (w 0x68401c84ad0386 0x3a45b4825b01fa 0x5413a80130012 0x17842cc85410fbe)) (q (w 0x1c34c868d029e 0x12040078003099a 0x21ca000c01f0002 0x7dc14240038362) (w 0x22ac3ac869f030a 0x1a5433f868d0efa 0x9b439340098996 0x4e1b480ca801f))) (q (q (w 0x24b200ac3c50185 0x4e16a87b70026 0x1df4285875d0569 0x7e34687d90ec6) (w 0x965098ab11101 0x155c0d080f905a1 0x7140348099005a 0x11a43fb81f904f2)) (q (w 0x9dc233811b150a 0x133c34c85990b96 0xf64205402b8462 0x13f411885230492) (w 0x2632016c001079e 0xed201bc0010442 0x18fc300834b15fa 0x1b8c06c8a4b12aa)))) (q (q (q (w 0x2aec218802d006e 0x1a6434a85e10cfe 0x6ac26282f3099e 0x8f2016c0190e5a) (w 0x1a6436180378bc2 0xf600082148073 0x1a3413280910411 0x2fa034c45d0462)) (q (w 0x1a7c1ec86c3025a 0x131436785230162 0x12ec36d82310daa 0x1be00080190d9a) (w 0x1bc1a080690585 0x6436684bb0db6 0x1a343be86990bc2 0x1b5426386970f36))) (q (q (w 0xb3c36c803d00d3 0x1de36c80190d9a 0x6cc09580410559 0xac36940798002) (w 0x64240807f897e 0xb3c03484bb0db6 0x6436680770db2 0x1de0aa80698db2)) (q (w 0x50a034c0690dad 0x40da81cf0a32 0x12c436786db005e 0x12cc36981cf0802) (w 0xd143fa402f8002 0x109c03881430d9e 0xbc25986d30a32 0x76c163402f8002))))) (q (q (q (q (w 0x1c600089910802 0x1b3c366802f0415 0x1dc36c806900e2 0x126a017c06907ca) (w 0x2340f281af054a 0x1a3c361845b0ed2 0x1b5c264878912ea 0xbc0db800109ae)) (q (w 0xb0a034c001020a 0xbc36b86d515a6 0x148411880690462 0x13f401784e5079e) (w 0x5740cf86c280d3 0x12fc36b86cf0da6 0x1a400086cd005e 0x1b5a034c6cd0462))) (q (q (w 0xa940c7407186ae 0x1da412f816b0da6 0x25d434c868f0bc2 0xbc08284d70996) (w 0x2ea03bc0010462 0x1dc36b40838862 0x117416e406980d2 0x21611483f880ef)) (q (w 0x2462648a7b04d1 0x1fc36640998462 0x8c40a2807f8902 0xbc24080908147) (w 0x8c40a280a30462 0x1022034c0690dae 0x1394155818f013e 0x2460008105005e)))) (q (q (q (w 0x11bc33680630b41 0xe9c1d183f9045e 0x46c576827510c6 0x1a343ef868f0ed2) (w 0x18e26586970bee 0x7ca04fc2750605 0x2bbc0e940a38b82 0x29609b80ff06a2)) (q (w 0x14417f894f0155 0x1af402f80df00a6 0x6bc3698275014a 0xbc18b83f30972) (w 0x31c25d86cd0d9e 0xf34082808d03ca 0x29401f40538002 0xbcc5a786cf04ea))) (q (q (w 0x7fc15380530daa 0x1f4361808d018e 0x1f7c3b1831707e6 0x1a5c3cd85f70d1a) (w 0x1b3c1a3802f0996 0x1a436d84bb0d9a 0x57a029c0010dae 0x11e415082a704ae)) (q (w 0x40418e829b078a 0x4140db851703f6 0x4e4122407d8002 0xa1c00140a5835a) (w 0x2341c780510336 0xe00080e3078a 0x2a6c19b8483046d 0x1b0c20883611432)))))) (q (q (q (q (q (w 0xb8417582e50006 0x9d405286bd007e 0x1a642f083cf062e 0x1f7c3b1868f0ed2) (w 0x19fc34b85f70d1a 0x12ec36684cb0d2a 0x532001c6d50db6 0x42c35e81310082)) (q (w 0x11640f3807502de 0x2440ef84310576 0xc36982ab031e 0x414272807d0daa) (w 0x1b6c26586950cfe 0x1a40298001005e 0x18c5a740518dae 0x12ec366848100a7))) (q (q (w 0x128c1ad40638db6 0x2bb453488b302ee 0x2d3c17987df04ea 0x1a5c2fb80630daa) (w 0x132c346868f0ed2 0x12ec36680510d9e 0xfcc18b802f0dae 0x19a031c0690db6)) (q (w 0x1b4c08d8275010a 0x1d8c36684b90a2e 0x167a033c68d0fbe 0x6ac115883703e2) (w 0x22cc1fc84610946 0x103c13a809f04a2 0x1a642cc84bb0d9a 0x1a343ef868f0ed2)))) (q (q (q (w 0x10e42f4806080eb 0x26ac55d815303ea 0x20da030c22b0346 0x1f62ff859f09b2) (w 0x7c410680290f6d 0x18417582e500fa 0x6ac55e822f0456 0x16642f083cf062e)) (q (w 0x1d8c34787690d32 0x19fc34b85f70d1a 0x1b3426680750d2a 0x1b5436b86db0976) (w 0x14403184cd00ce 0xfcc36b86db0976 0x78a014c069005e 0x8c45694051810e))) (q (q (w 0x146000805080c3 0xa0a031c07b0d91 0xa601480678002 0x1b52032c00100c9) (w 0x1a636486d300ee 0xc203ac1670051 0x98c11389a9092a 0x78c2048407011a)) (q (w 0x73c0da87ad09aa 0x12cc01784e5020a 0x872018c0010052 0x1b5436186bd00f2) (w 0xcc1d4818d0302 0x324028800b0462 0x73c0da8105039a 0xd0c36784b30da6))))) (q (q (q (q (w 0x1b241f280010052 0xc6014803100ea 0x38c35e880307ed 0x147c369811301aa) (w 0x1d425985450d9e 0x1a2028c0290062 0x135c01880290966 0xa2017c051005e)) (q (w 0x9d4025403187ca 0x1b2401780308097 0x50400b8292805f 0x5e2f7858f0076) (w 0xa601784b70051 0xbe2bc804d0d85 0x612018c2310bf9 0xd944118975118e))) (q (q (w 0x13601486ca8077 0x14600082170f59 0x1d6118811b0181 0x42203cc00103c5) (w 0x4046407d8002 0x21e000808e810b 0x882046c00103b9 0x4125408f8002)) (q (w 0x27e00087f48123 0xaf2036c00100d9 0x40ca40a58002 0x2ae00083c0814f) (w 0x28a2056c0010401 0x41f040b18002 0x860008020816f 0xf0a05dc00102b9)))) (q (q (q (w 0x41cb40bf8002 0x316000837a8187 0x73a044c0010111 0x408240c78002) (w 0x32e00081028193 0x29f206cc0010379 0xf436a40018002 0xac36b403d8db2)) (q (w 0x1b6401482a9096a 0xf601e804d07fe 0x1b6401482cb0551 0xfcc067403d807a) (w 0xa413686db09ae 0x1b5c13686db0462 0x13401e8029096a 0x860638020819f))) (q (q (w 0x33c36680070dae 0x13401480c9036e 0x28e08d80a2819f 0x97c25681c50219) (w 0x8c43fb81eb059a 0x178426b811b150a 0x1a3c3b486990b96 0x1b6c264868d0efa)) (q (w 0xfcc25a86d704da 0x33c026803d0052 0x1ac00b812481c3 0x135c09f82310146) (w 0x25413a830d0236 0x1b6c00bc04b0126 0x1b3400386d70962 0xf402680cf01c2))))))))) (q (q (q (q (q (q (q (w 0x1c1bf403d8daa 0x13436984b30dae 0xd2c284403d807a 0xf4364404b89ba) (w 0x2b2457e809c807b 0x19e44d5848d09ba 0x117413780770bb2 0x1ae0d5823100ea)) (q (w 0x198c2458b570635 0x1edc29482eb049e 0x129426e8273023e 0x2b243b782890182) (w 0x1e5c34c85e10462 0x7f434a867f0d1e 0x1324346877d08ba 0x1b4c026803d07e6))) (q (q (w 0x1b4a026c155097e 0x1b5c01e804d00c2 0x20c36b4061896a 0x13403082ab080e) (w 0xf2026c4b50192 0x182026c04d0246 0x22a026c04d0a4e 0x1b5c02686cd0052)) (q (w 0x1840da802080c3 0x5ca010c0290192 0x12cc1f986d900d6 0xf4026802100c2) (w 0x1204034404d8052 0x8403084d70966 0x1c92010c04d007a 0x9b436d400f801e)))) (q (q (q (w 0x1b5c0108029007b 0x1b5a010c02107ca 0x843644029807a 0x2bc02f402180ca) (w 0x2840278041019a 0xadc00d403d81be 0x6ec06f803d0016 0x242c1d080d30d7a)) (q (w 0x132c346877d10ba 0x1e2436a86c300da 0x81436c84d70462 0x29406a80228037) (w 0x1784018839b011e 0x8400d84c90d32 0x2fc01c84c88037 0x11402881348047))) (q (q (w 0x2c065807d0086 0x34c35e80df007a 0x225c03f83a10756 0x135c3c486c300da) (w 0x6c36a80230db2 0x1b5c36586c90462 0x1e2005c6cf0d9a 0x2a00dc0870196)) (q (w 0x22005c6cd0986 0x262198ac91586 0x1e6c004806f0db1 0x1a5c2f087690efa) (w 0x132434c868f0d1a 0x120436486d10462 0x1b2c36b800b0042 0x2636684c30d9e))))) (q (q (q (q (w 0x2e26580370d31 0xc5c36c815b1149 0x8e265868f0ed2 0x182c0c1828700bd) (w 0x1b0c03680230712 0x1b2400486d50016 0xac11882688017 0xa5c09e89a28047)) (q (w 0x17841e983d714ea 0x8c434b85f70d32 0x12404481508063 0x37c14082a7073a) (w 0x1af4369808f0712 0x8c36c86d50072 0x178418b82a30056 0x2c00484cb0d32))) (q (q (w 0x1d72005c6c90042 0x106455484a501a2 0x8e11883710096 0x451685550aed) (w 0x8ec256831102d2 0x1e5c18d83210a72 0x236405e400184aa 0x1b3a01bc797123a)) (q (w 0xd54048400b8016 0x1a642e5868f0002 0x8436882310996 0x95401880c28073) (w 0xe40d582050492 0xbc01d86d9011e 0x148c118869f0da2 0x178427e800b0902)))) (q (q (q (w 0x1e6c34787690d32 0x132c346877d0d2e 0x1b3c36480210012 0x12d436684c30dae) (w 0x135c48b40098d9a 0x84368400b8462 0x1b4413386d2805f 0xc9439f40318042)) (q (w 0x8c400f40398042 0x241d487250996 0x2436c83ff00ba 0x2413f885e803f) (w 0x7e0048039003e 0x132c11881b903c1 0x17400487250e42 0x241ff86d9003e))) (q (q (w 0x7c1bb874c803f 0x2403880090db2 0xe603986d6803f 0xabc012403b8012) (w 0xcac3b187df0f36 0x1a3434b822d0ed2 0xea426388970d1e 0x84368802589ae)) (q (w 0x2401d86d701ca 0x4a44f3401f803e 0x2340a5403d81b2 0x97442c8a27014e) (w 0xb8435e84f70376 0xf6c1ee835106aa 0x1b4c0968a810c76 0x64428c82310036)))))) (q (q (q (q (q (w 0x2fc00484b30752 0x1b6436a8021018e 0xcc402d86cb003e 0x10600f8a3d0012) (w 0x2174368827f0da5 0x8425980090752 0x7a020c041003e 0x20200fc041147a)) (q (w 0x1c4c54b802511f2 0xccc47782af00ca 0x1da43be85f70f36 0x132c347868d0d2e) (w 0x135c00483a906ae 0x9601d86d70042 0x12cc00f81c10011 0xcc41c1401f804a))) (q (q (w 0x10602c8718804b 0x133c34787691189 0xbc022c6d70087 0x2201dc03b003e) (w 0x12cc369801f0066 0xf2004c6cf0076 0x6c055809b12ca 0x31c0c884d48037)) (q (w 0x1b340938210803f 0x1b32019c6d50a3a 0xf3c0cf86c30176 0x1b6413482310012) (w 0x18c00482310066 0x1b0c01180008067 0x1df436a86cb016e 0x1a342f085cb0f2e)))) (q (q (q (w 0xf3c26486990d1e 0x1b64019802f0012 0xe5400640018462 0xa041c88984801b) (w 0x1b0c16f86bd01c6 0xefc01586d3001a 0x132434c85e10daa 0x1b3436c82310002)) (q (w 0x636682cf0012 0x241e78231006d 0x1a3c346877d0d96 0xcc000802f0992) (w 0x611186cd059e 0x1c1e780b301b9 0x83a006c0730012 0x9a40ec8023816a))) (q (q (w 0x1b0c45283750c8e 0x1f7c3be825f001a 0xebc1d685e10ed2 0x225c34c868f0d1a) (w 0x1b24118802f0992 0x403984d701b2 0x21741d680dc801b 0x6c1c786c9021e)) (q (w 0x1da41e780b3010a 0x2400386cb0d1e 0x1324346877d00e6 0x191c0118a308037) (w 0xdd4347823110ba 0x1df434c85e10172 0x229403384c90d1a 0x135c47c801b0d86))))) (q (q (q (q (w 0x1a3c3b4800d00e6 0x1b5c000802f0992 0x6e0028718801b 0x2011c0730001) (w 0x8c03286c90132 0x12006c6d7001a 0x2c1ff40238042 0x176447d400b8002)) (q (w 0xeb43528adf0396 0x8c418683ef0016 0x41ff84d70292 0x154c3ac400b805e) (w 0xc1416d402b87fe 0xbd41aa81c907d2 0x2c06a802b0742 0x135c1188193067a))) (q (q (w 0x1b2413a83ff061a 0x401786d30d96 0x12dc00f83430966 0x2e00680090a3e) (w 0x1fdc42e81eb0151 0x1adc26b893d04be 0x17842e5875f0ed2 0x198432c865d0db2)) (q (w 0x18b408d823100ae 0xbc36986c907de 0x3425980010662 0x5b200fc00b0012) (w 0x2172015c021000a 0x97c3fb893d0152 0x172c3af87690d6e 0x198432c865d0bc2)))) (q (q (q (w 0xfbc316811b0292 0xbc26b800107ce 0x5c36940338462 0x131425980010066) (w 0x1b64364800b001a 0xcc4004801f0056 0x2c458840018002 0x19641b980f10f2e)) (q (w 0x18b401a898303da 0x425b800c8017 0x56401340018daa 0x86413e80111572) (w 0x8c400483cf08ba 0x1a343be868f0ebe 0x426486950cfe 0x8c36886d70586))) (q (q (w 0x1b2401086d90012 0x3402286d0801b 0x59c03d80210002 0x2008c073001b) (w 0x4601780110086 0x3419880c70035 0x5e01080090022 0x2400b84010035)) (q (w 0x84008800d0662 0x342a68000802f 0x5c36c802f0037 0x4600886d6802f) (w 0x5e008801708d5 0x42598031013d 0x1b6426b8068803f 0x44259801f0802))))))) (q (q (q (q (q (w 0x400b80090902 0x5e012800c8003 0x5c017801b0da5 0x600880010966) (w 0x241ff82610db1 0x400880c5001a 0x12cc36986d10036 0x1b32000c0210022)) (q (w 0xe4004c0010596 0xd640d287b6801b 0xf6c4b98af08023 0x8e44a182f10022) (w 0x1a642f083ef0692 0x1a343ef868f0ed2 0x36c26486970f36 0x4ec10386388023))) (q (q (w 0x4401f82e305e6 0x24f434b85f70ec6 0x1f7c1f7868f0ebe 0x4600084c90d1a) (w 0x1b3c36d80150005 0x1c007800d0022 0x56000802f0012 0x15435e8117118d)) (q (w 0x9140b080d501ae 0x143c04b831d0c8e 0x1b0c1e284810a2e 0x47c22d86db0006) (w 0x1b3c13a88a31422 0x341f780150022 0x1a642f08007001e 0x1a343ef868f0ed2)))) (q (q (q (w 0x401780090992 0xe03286d70d92 0x2d3a003c0010db5 0x1a001c0070006) (w 0xe001800f8962 0x94c00c80530db1 0x400180070d9e 0x12f4003811d0d92)) (q (w 0x2d3a008c6cb000e 0x1f7c36886c90c5a 0xc12984cd0d1a 0x200c14e40158042) (w 0x9d408980e30d7a 0x1b2436b84b30da6 0x1b2c12980150da2 0xc00880070a2e))) (q (q (w 0x4636a80650042 0xe1412280eb03e9 0xc25d802c802b 0x11c24086d90dae) (w 0x1b3c00380390002 0x3200bc00f0022 0xba006c017096e 0x6ac263869503de)) (q (w 0x1b5c001801105e6 0x4a00bc00d0d9e 0x1da422f84611586 0x19ec19d888701d6) (w 0x21241f7811b003a 0x1b4436486d30866 0x8400182f30356 0x39c05681468027))))) (q (q (q (w 0x4c21982f3003a 0x12cc36886cf0da6 0xc008800d002e 0x102006c6cb0042) (w 0x1a002c021000a 0x1b6400280078976 0x17843168014800b 0x2b0c34687df0d32)) (q (w 0x10cc101868f0ed2 0x1a5433f838b0356 0x1b240018005099a 0x44004802f0dae) (w 0x160078065001a 0x360008029062e 0xc002811b0015 0x1c02d8009005e))) (q (w 0x3425986d3000a 0x1148e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2752941 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1424,Z2579,Z3666⟩,⟨(R Z481 u12 12),Z1808,Z2859,Z3830⟩,⟨Z922,Z2051,Z3227,Z4042⟩,⟨(R u21 Z1130 21),Z2358,Z3496,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1545,Z2674,Z3721⟩,⟨(R u79 Z556 79),(R u101 Z1889 101),Z2911,Z3872⟩,⟨Z956,(R (R Z2143 u44 44) u58 58),(R Z3313 u96 96),Z4117⟩,⟨(R u32 Z1193 32),Z2382,Z3522,(R u32 Z1193 32)⟩⟩,⟨⟨Z173,(R u79 Z1599 79),Z2771,Z3763⟩,⟨Z720,(R u101 Z1941 101),(R u123 (R u121 Z3040 121) 123),Z3916⟩,⟨(R (R Z1013 u28 28) u52 52),Z2250,Z3339,Z4146⟩,⟨(R u57 Z1242 57),Z2416,Z3572,(R u57 Z1242 57)⟩⟩,⟨⟨Z405,(R Z1737 u33 33),Z2813,Z3792⟩,⟨(R u79 Z807 79),Z2011,(R u57 Z3124 57),Z3945⟩,⟨Z1076,Z2339,Z3441,Z1076⟩,⟨(R (R Z1337 u89 89) u122 122),Z2478,Z3619,(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1458 21),(R (R Z2591 u113 113) u122 122),Z3689⟩,⟨Z502,(R u36 Z1822 36),Z2875,Z3835⟩,⟨Z926,(R Z2058 u100 100),(R (R Z3234 u59 59) u64 64),Z4048⟩,⟨(R u21 Z1141 21),Z2365,Z3503,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1553,Z2686,Z3745⟩,⟨(R (R Z644 u5 5) u15 15),Z1905,(R u57 Z2926 57),Z3876⟩,⟨Z967,(R (R Z2166 u105 105) u122 122),Z3319,Z4125⟩,⟨(R u32 Z1199 32),Z2388,Z3543,(R u32 Z1199 32)⟩⟩,⟨⟨Z288,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2790,Z3774⟩,⟨(R u79 Z752 79),(R u37 Z1960 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1029,Z2276,Z3408,Z4152⟩,⟨(R u57 Z1254 57),(R u79 Z2424 79),Z3578,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1760 u97 97) u100 100),Z2824,Z3816⟩,⟨Z894,(R u36 Z2022 36),(R (R Z3179 u58 58) u64 64),Z3957⟩,⟨(R u21 Z1083 21),Z2343,Z3458,(R u21 Z1083 21)⟩,⟨Z1341,Z2485,Z3639,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1475 85),Z2607,Z3708⟩,⟨Z512,(R (R u36 Z1840 36) u44 44),(R (R Z2885 u52 52) u64 64),Z3860⟩,⟨Z936,(R u57 Z2074 57),Z3291,Z4056⟩,⟨Z1154,Z2369,Z3509,Z1154⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1560 32),Z2753,Z3753⟩,⟨(R u79 Z660 79),(R u37 Z1910 37),(R u123 (R u121 Z3026 121) 123),Z3881⟩,⟨Z972,Z2170,Z3323,Z4133⟩,⟨Z1214,(R Z2404 u15 15),Z3557,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1724 36),Z2794,Z3780⟩,⟨(R u79 Z774 79),(R u37 Z1971 37),(R u123 Z3085 123),(R (R Z3932 u12 12) u76 76)⟩,⟨Z1041,(R u37 Z2290 37),Z3418,Z4166⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2437,Z3610,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z465,(R u36 Z1770 36),(R Z2832 u53 53),Z3822⟩,⟨Z899,Z2026,Z3204,Z4024⟩,⟨(R u85 Z1107 85),Z2347,Z3472,(R u85 Z1107 85)⟩,⟨Z1358,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3653,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1533,(R (R Z2616 u52 52) u59 59),Z3715⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1873 37),Z2906,Z3864⟩,⟨Z944,Z2135,Z3301,Z4062⟩,⟨Z1180,Z2373,Z3515,Z1180⟩⟩,⟨⟨(R u36 Z151 36),(R Z1579 u15 15),Z2767,Z3757⟩,⟨(R Z692 u30 30),(R u101 Z1936 101),(R u123 (R u121 Z3036 121) 123),Z3885⟩,⟨Z990,(R (R Z2193 u44 44) u59 59),Z3328,Z4140⟩,⟨Z1221,Z2411,Z3566,Z1221⟩⟩,⟨⟨Z370,(R u36 Z1728 36),(R Z2803 u117 117),Z3786⟩,⟨(R u32 Z793 32),(R u101 Z1986 101),(R u57 Z3111 57),(R (R Z3938 u12 12) u76 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2332,Z3425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1325,(R (R Z2456 u44 44) u64 64),Z3614,Z1325⟩⟩,⟨⟨Z477,(R u36 Z1775 36),Z2841,Z3826⟩,⟨(R Z904 u17 17),Z2031,(R (R Z3209 u122 122) u125 125),Z4030⟩,⟨(R u85 Z1111 85),Z2351,Z3489,(R u85 Z1111 85)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z3660,(R (R Z1366 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1435,Z2586,Z3668⟩,⟨Z491,(R (R Z1813 u97 97) u100 100),Z2862,Z3831⟩,⟨Z923,Z2052,Z3231,Z4043⟩,⟨(R u21 Z1131 21),Z2359,Z3498,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1546,Z2677,Z3722⟩,⟨(R u79 Z557 79),(R u101 Z1891 101),(R u57 Z2923 57),Z3873⟩,⟨(R Z957 u17 17),Z2154,(R Z3315 u96 96),Z4120⟩,⟨Z1195,Z2383,Z3524,Z1195⟩⟩,⟨⟨Z179,(R u32 Z1614 32),(R Z2776 u53 53),Z3765⟩,⟨Z721,Z1957,(R u123 (R u121 Z3041 121) 123),(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2261,Z3341,Z4147⟩,⟨(R u57 Z1245 57),(R u79 Z2417 79),Z3574,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1755,Z2814,Z3810⟩,⟨(R u79 Z812 79),(R u36 Z2016 36),(R Z3129 u53 53),Z3951⟩,⟨(R u21 Z1077 21),Z2340,Z3443,(R u21 Z1077 21)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2482,Z3620,(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1461 21),(R (R Z2592 u113 113) u122 122),Z3690⟩,⟨Z503,(R u36 Z1825 36),(R (R Z2880 u52 52) u64 64),Z3854⟩,⟨Z929,(R Z2060 u100 100),(R (R Z3236 u59 59) u64 64),Z4049⟩,⟨(R u21 Z1142 21),Z2366,Z3505,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1554 32),Z2688,Z3746⟩,⟨(R u79 Z645 79),(R u37 Z1906 37),(R u57 Z2927 57),Z3878⟩,⟨Z968,(R (R Z2167 u105 105) u122 122),Z3320,Z4126⟩,⟨(R u32 Z1200 32),Z2390,Z3545,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z296 u69 69),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2791,Z3775⟩,⟨(R u79 Z753 79),(R u37 Z1961 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z3929 u12 12) u76 76)⟩,⟨Z1037,(R u37 Z2278 37),Z3412,Z4153⟩,⟨(R Z1256 u17 17),(R u79 Z2426 79),Z3579,(R Z1256 u17 17)⟩⟩,⟨⟨Z429,(R (R Z1761 u97 97) u100 100),(R Z2827 u53 53),Z3817⟩,⟨Z896,(R u36 Z2023 36),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3960⟩,⟨(R u21 Z1086 21),Z2344,Z3469,(R u21 Z1086 21)⟩,⟨Z1352,Z2486,Z3641,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1481 85),Z2610,Z3710⟩,⟨Z528,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2888,Z3861⟩,⟨Z941,(R u57 Z2076 57),Z3292,Z4057⟩,⟨(R u85 Z1167 85),Z2370,Z3510,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1562 32),Z2764,Z3754⟩,⟨Z671,(R u37 Z1911 37),(R u123 (R u121 Z3027 121) 123),Z3882⟩,⟨Z982,Z2183,Z3325,Z4134⟩,⟨Z1215,(R Z2406 u15 15),Z3560,Z1215⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1725 36),Z2796,Z3782⟩,⟨(R u79 Z775 79),(R u37 Z1972 37),(R u123 Z3088 123),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1044 21),(R (R Z2325 u105 105) u125 125),Z3420,Z4167⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2439,Z3611,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z466,(R u36 Z1771 36),Z2838,Z3823⟩,⟨Z900,(R u36 Z2028 36),(R (R Z3205 u122 122) u125 125),Z4025⟩,⟨(R u85 Z1108 85),Z2348,Z3473,(R u85 Z1108 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2541,Z3654,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1536,(R (R Z2618 u52 52) u59 59),Z3716⟩,⟨(R u79 Z550 79),(R u37 Z1875 37),Z2907,Z3866⟩,⟨Z945,(R (R Z2138 u44 44) u58 58),Z3302,Z4063⟩,⟨Z1182,Z2374,Z3517,Z1182⟩⟩,⟨⟨(R u36 Z157 36),(R u79 Z1591 79),Z2768,Z3758⟩,⟨(R Z696 u30 30),(R u101 Z1937 101),(R u123 (R u121 Z3037 121) 123),Z3886⟩,⟨Z992,(R (R Z2194 u44 44) u59 59),Z3331,Z4141⟩,⟨Z1224,(R u79 Z2412 79),Z3568,Z1224⟩⟩,⟨⟨Z400,Z1729,Z2806,Z3787⟩,⟨(R u32 Z797 32),(R u101 Z1987 101),(R u57 Z3112 57),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u85 Z1060 85),Z2333,Z3427,(R u85 Z1060 85)⟩,⟨Z1326,(R (R Z2458 u44 44) u64 64),Z3615,Z1326⟩⟩,⟨⟨Z478,Z1782,Z2842,Z3827⟩,⟨(R Z906 u17 17),Z2035,(R Z3210 u122 122),Z4031⟩,⟨(R u85 Z1112 85),Z2353,Z3491,(R u85 Z1112 85)⟩,⟨(R Z1367 u59 59),(R (R Z2563 u52 52) u58 58),Z3661,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1445 u76 76) u96 96),(R (R Z2588 u113 113) u122 122),Z3670⟩,⟨Z492,(R (R Z1814 u97 97) u100 100),Z2863,Z3832⟩,⟨Z924,Z2053,(R (R Z3232 u59 59) u64 64),Z4046⟩,⟨(R u21 Z1133 21),Z2361,Z3500,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1547 u96 96),Z2680,Z3724⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1895 101),(R u57 Z2924 57),Z3874⟩,⟨(R Z959 u17 17),Z2158,Z3317,Z4121⟩,⟨(R u32 Z1196 32),Z2385,Z3525,(R u32 Z1196 32)⟩⟩,⟨⟨Z284,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2777 u53 53),Z3769⟩,⟨Z723,Z1958,Z3052,(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2273 u76 76) u100 100),Z3351,Z4150⟩,⟨(R u57 Z1248 57),(R u79 Z2418 79),Z3575,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z414 1),Z1756,Z2815,Z3811⟩,⟨Z818,(R u36 Z2017 36),Z3158,Z3953⟩,⟨(R u21 Z1080 21),Z2341,Z3446,(R u21 Z1080 21)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2483,Z3632,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1462 21),(R Z2593 u122 122),Z3694⟩,⟨Z504,(R u36 Z1831 36),(R (R Z2881 u52 52) u64 64),Z3858⟩,⟨(R Z930 u81 81),(R u57 Z2067 57),(R Z3237 u59 59),Z4054⟩,⟨(R u21 Z1143 21),Z2367,Z3506,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1557 32),Z2691,Z3749⟩,⟨(R u79 Z647 79),(R u37 Z1907 37),(R u57 Z2928 57),Z3879⟩,⟨Z969,(R (R Z2168 u105 105) u122 122),Z3321,Z4129⟩,⟨(R u32 Z1202 32),Z2394,Z3547,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1712,Z2792,Z3776⟩,⟨(R u79 Z772 79),(R u37 Z1969 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z3930 u12 12) u76 76)⟩,⟨Z1038,(R u37 Z2284 37),Z3415,Z4162⟩,⟨Z1288,(R u79 Z2428 79),Z3589,Z1288⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R Z1762 u97 97) u100 100),(R Z2829 u53 53),Z3820⟩,⟨Z897,(R u36 Z2024 36),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4017⟩,⟨(R u85 Z1104 85),Z2345,Z3470,(R u85 Z1104 85)⟩,⟨Z1353,Z2487,Z3649,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1496 u89 89) u125 125),Z2613,Z3712⟩,⟨Z532,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2900,Z3862⟩,⟨Z942,(R u57 Z2080 57),Z3293,Z4058⟩,⟨(R u85 Z1168 85),Z2371,Z3512,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,Z2765,Z3755⟩,⟨Z675,(R u37 Z1913 37),(R u123 (R u121 Z3028 121) 123),Z3883⟩,⟨(R Z988 u81 81),Z2188,Z3326,Z4137⟩,⟨Z1218,(R Z2408 u15 15),Z3563,Z1218⟩⟩,⟨⟨(R u79 Z346 79),(R u36 Z1726 36),Z2797,Z3783⟩,⟨Z777,(R u37 Z1974 37),(R Z3104 u122 122),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u21 Z1046 21),Z2329,Z3422,(R u21 Z1046 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2444,Z3612,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z469,(R u36 Z1773 36),Z2839,Z3824⟩,⟨Z901,(R u36 Z2029 36),(R (R Z3206 u122 122) u125 125),Z4026⟩,⟨(R u85 Z1109 85),Z2349,Z3475,(R u85 Z1109 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2548,Z3656,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1543,(R (R Z2619 u52 52) u59 59),Z3718⟩,⟨(R u79 Z551 79),(R u37 Z1879 37),Z2909,Z3868⟩,⟨Z946,(R (R Z2140 u44 44) u58 58),Z3304,Z4064⟩,⟨(R u32 Z1187 32),Z2375,Z3519,(R u32 Z1187 32)⟩⟩,⟨⟨(R u36 Z160 36),(R u79 Z1595 79),Z2769,Z3759⟩,⟨Z718,(R u101 Z1938 101),(R u123 (R u121 Z3038 121) 123),(R (R Z3895 u12 12) u76 76)⟩,⟨Z995,(R (R Z2195 u44 44) u59 59),Z3333,Z4144⟩,⟨Z1227,Z2413,Z3569,Z1227⟩⟩,⟨⟨Z403,Z1730,Z2811,Z3789⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1988 101),(R u57 Z3117 57),Z3943⟩,⟨(R u85 Z1066 85),Z2335,Z3428,(R u85 Z1066 85)⟩,⟨Z1331,(R (R Z2460 u44 44) u64 64),Z3616,Z1331⟩⟩,⟨⟨Z479,Z1785,Z2852,Z3828⟩,⟨(R Z908 u17 17),Z2045,Z3211,Z4033⟩,⟨Z1128,Z2354,Z3493,Z1128⟩,⟨(R Z1388 u89 89),(R (R Z2565 u52 52) u58 58),Z3663,(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1446 u76 76) u96 96),(R (R Z2589 u113 113) u122 122),Z3680⟩,⟨Z495,(R u36 Z1819 36),Z2869,Z3833⟩,⟨Z925,Z2057,(R (R Z3233 u59 59) u64 64),Z4047⟩,⟨(R u21 Z1140 21),Z2362,Z3501,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1550 u96 96),Z2684,Z3742⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2925 57),Z3875⟩,⟨(R Z962 u17 17),(R (R Z2164 u105 105) u122 122),Z3318,Z4123⟩,⟨(R u32 Z1197 32),Z2387,Z3540,(R u32 Z1197 32)⟩⟩,⟨⟨Z287,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2778 u53 53),Z3773⟩,⟨(R u79 Z751 79),(R u37 Z1959 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3923 u12 12) u76 76)⟩,⟨Z1026,(R (R Z2274 u76 76) u100 100),Z3352,Z4151⟩,⟨(R u57 Z1251 57),(R u79 Z2421 79),Z3577,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z417 1),Z1758,Z2823,Z3813⟩,⟨Z883,Z2019,Z3166,Z3954⟩,⟨(R u21 Z1082 21),Z2342,Z3449,(R u21 Z1082 21)⟩,⟨(R Z1340 u122 122),Z2484,Z3635,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1470 u30 30),Z2594,Z3707⟩,⟨Z505,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3859⟩,⟨(R Z932 u81 81),(R u57 Z2070 57),(R Z3261 u125 125),Z4055⟩,⟨(R u21 Z1144 21),Z2368,Z3508,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1558 32),(R Z2697 u100 100),Z3752⟩,⟨(R u79 Z648 79),(R u37 Z1908 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3880⟩,⟨Z970,(R Z2169 u122 122),Z3322,Z4130⟩,⟨Z1205,Z2399,Z3551,Z1205⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1723 36),Z2793,Z3778⟩,⟨(R u79 Z773 79),(R u37 Z1970 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1040,(R u37 Z2287 37),Z3417,Z4164⟩,⟨Z1296,Z2435,Z3591,Z1296⟩⟩,⟨⟨Z459,Z1765,(R Z2830 u53 53),Z3821⟩,⟨Z898,Z2025,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4018⟩,⟨(R u85 Z1106 85),Z2346,Z3471,(R u85 Z1106 85)⟩,⟨Z1355,(R u57 Z2490 57),Z3652,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1532,(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2901,Z3863⟩,⟨Z943,Z2117,Z3298,Z4061⟩,⟨(R u85 Z1169 85),Z2372,Z3514,(R u85 Z1169 85)⟩⟩,⟨⟨Z141,Z1571,Z2766,Z3756⟩,⟨Z684,(R u101 Z1934 101),(R u123 (R u121 Z3029 121) 123),Z3884⟩,⟨Z989,(R (R Z2191 u44 44) u59 59),Z3327,Z4138⟩,⟨Z1220,Z2409,Z3564,Z1220⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1727 36),(R Z2802 u117 117),Z3784⟩,⟨(R u32 Z791 32),Z1983,(R u57 Z3106 57),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u21 Z1050 21),Z2330,Z3424,(R u21 Z1050 21)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2450,Z3613,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z476,(R u36 Z1774 36),Z2840,Z3825⟩,⟨Z903,(R u36 Z2030 36),(R (R Z3207 u122 122) u125 125),Z4027⟩,⟨(R u85 Z1110 85),Z2350,Z3488,(R u85 Z1110 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2560,Z3658,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1544,(R Z2643 u113 113),Z3719⟩,⟨(R u79 Z555 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2910,Z3871⟩,⟨Z954,(R (R Z2141 u44 44) u58 58),Z3307,Z4116⟩,⟨(R u32 Z1191 32),Z2377,Z3521,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z162 u12 12),(R u79 Z1596 79),Z2770,Z3762⟩,⟨Z719,(R u101 Z1939 101),(R u123 (R u121 Z3039 121) 123),Z3896⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2218 u105 105),Z3337,Z4145⟩,⟨(R u57 Z1239 57),(R u79 Z2415 79),Z3570,(R u57 Z1239 57)⟩⟩,⟨⟨Z404,Z1732,Z2812,Z3791⟩,⟨(R u79 Z805 79),Z2009,(R u57 Z3118 57),Z3944⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2336,Z3430,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z2461 u44 44) u64 64),Z3618,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R Z480 u12 12),(R Z1791 u33 33),(R Z2855 u117 117),Z3829⟩,⟨Z920,Z2047,Z3225,Z4034⟩,⟨Z1129,Z2356,Z3495,Z1129⟩,⟨Z1422,(R (R Z2567 u52 52) u58 58),Z3665,Z1422⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
