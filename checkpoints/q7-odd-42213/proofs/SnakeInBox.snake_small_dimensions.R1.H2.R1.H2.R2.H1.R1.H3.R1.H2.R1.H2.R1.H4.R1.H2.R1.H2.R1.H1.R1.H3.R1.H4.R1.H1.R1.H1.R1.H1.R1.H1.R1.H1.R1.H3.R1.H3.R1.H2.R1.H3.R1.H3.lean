import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2733369 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15772057652) (lf 548869) (lf 548869)) (lf 468396903785332744) (lf 1035941177349128326) (lf 15638241449)) (node (lf 42333143965709) (lf 12819243183) (lf 16040714383) (lf 1859795)) (node (lf 47830433718279) (lf 4161060886) (lf 16846119067) (lf 3309861)) (node (lf 35736342732817) (lf 8523341883) (lf 53332488618016) (lf 10469212184))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123400) (lf 876635) (lf 16980484325)) (node (lf 26939175854089) (lf 11215908654132681342992) (lf 1728595) (lf 17114816731)) (node (lf 1269787) (lf 35738222026781) (lf 14832853149) (lf 3326269)) (node (lf 811043) (lf 35738289143840) (lf 1876069) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 6241755205) (lf 16040911023)) (node (lf 10403094675) (lf 7084346957107568115856) (lf 120960776290452) (lf 1139548160517701820)) (node (lf 2213753419977885646860) (lf 95509714830349899919622172) (lf 6510338139) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 869298094524989600) (lf 1062975421309026468) (lf 12886237248))) (node (node (node (lf 13745036271623) (lf 15772467302) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 6376005711) (lf 130857454665904)) (node (lf 99516339626131) (lf 32988905898004) (lf 9076798002144061571222) (lf 3187075)) (node (lf 279240770828025870) (lf 139100905971869) (lf 123710025162959) (lf 3187075)) (node (lf 6912548903) (lf 13758931077) (lf 9076870068535266164902) (lf 117659019165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335525) (lf 5436399625) (lf 909419)) (node (lf 112711552868493) (lf 12819226767) (lf 6510223437) (lf 17114783975)) (node (lf 5838659603) (lf 12886417576) (lf 53332555816989) (lf 3162411)) (node (lf 53328528744465) (lf 1040447) (lf 123709890896033) (lf 12080021528))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 876589) (lf 1794253) (lf 16980484269)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 12470404365078690807826) (lf 68727732019293)) (node (lf 120407060603027) (lf 68723570860061) (lf 15101304989) (lf 3342661)) (node (lf 1859747) (lf 106115691421873) (lf 486445941139456068) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 14027432133) (lf 140203773452495)) (node (lf 12013756563) (lf 3557187603) (lf 1761367) (lf 69826438225983)) (node (lf 86322065875085) (lf 139101174472891) (lf 69825498701903) (lf 3195235)) (node (lf 125906229469349) (lf 680003) (lf 61029808365607) (lf 14362632278))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 1433647) (lf 5302181903) (lf 1007667)) (node (lf 10537312389) (lf 101716973625493) (lf 15101272279) (lf 3260675)) (node (lf 2214830105) (lf 9298010295745849426076) (lf 140202699579599) (lf 10939924496)) (node (lf 88859811084653856798556166) (lf 5839118407) (lf 7047274597) (lf 11275165736)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 43985163288584) (lf 1958123)) (node (lf 918828892453707908) (lf 1450033) (lf 15101206735) (lf 8523849851)) (node (lf 5838659591) (lf 4501284810151336230938) (lf 68725987057693) (lf 3309867)) (node (lf 123705863938193) (lf 105565935583406) (lf 1013431976714764448) (lf 14362001432))) (node (node (node (lf 11074084997) (lf 1925315) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 1925327) (lf 9298226494919463764140)) (node (lf 7674638256168252850312) (lf 11879686313) (lf 14698602707) (lf 68727664902204)) (node (lf 119859250954395) (lf 35738221912093) (lf 16980353229) (lf 3244363)) (node (lf 29139809902597) (lf 106115557171377) (lf 486445941139210276) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 14832738501) (lf 16040960233)) (node (lf 29138736029715) (lf 12148170899) (lf 51682885648406) (lf 69826371108926)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 6376087639) (lf 3342701)) (node (lf 6641602578041397330052) (lf 1728707) (lf 495453140528414758) (lf 1335403))) (node (node (lf 2751537157) (lf 7449485359) (lf 14027448519) (lf 67076786634802)) (node (lf 1237015) (lf 828761849185206420) (lf 6376087635) (lf 3244301)) (node (lf 4362346521) (lf 69823350956091) (lf 1843297) (lf 9664225296)) (node (lf 127005338427527) (lf 6912794631) (lf 7047274537) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 139650862661696) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 630851) (lf 68726792429645)) (node (lf 113809185431687) (lf 26941055115281) (lf 123709085556881) (lf 8523833403)) (node (lf 17593863946260) (lf 12550824091) (lf 15101305051) (lf 3244337)) (node (lf 123156108116112) (lf 35738356162593) (lf 1859683) (lf 876568))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 1925293) (lf 1679437) (lf 13503516619794991923246)) (node (lf 3422724115) (lf 106114751733905) (lf 14832836757) (lf 139104127525053)) (node (lf 33537051025429) (lf 68723570810925) (lf 9298167940976811278492) (lf 3178833)) (node (lf 55528894341157) (lf 869299194305118384) (lf 130307497435301) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 14832738445) (lf 130857723298000)) (node (lf 29138736029701) (lf 33538661720085) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 8523604055) (lf 3285391)) (node (lf 1368103) (lf 5167947781) (lf 9076870068535266394310) (lf 98967321215016))) (node (node (lf 2751668233) (lf 4228243471) (lf 14966972615) (lf 2023603)) (node (lf 1677910023) (lf 4228177943) (lf 14832853147) (lf 3277077)) (node (lf 6510092321) (lf 4362592303) (lf 53332622934096) (lf 126453501706256)) (node (lf 26940786663461) (lf 127008023109831) (lf 860201) (lf 123157382692916))))) (node (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (lf 468400752277372936) (lf 1035945575395639430) (lf 128108541542568)) (node (lf 9887797121270329483268) (lf 11879702671) (lf 8781650092566125265038) (lf 1859763)) (node (lf 5838675991) (lf 106115288703145) (lf 9224371956933029675162) (lf 3211559)) (node (lf 53328528777233) (lf 8523341883) (lf 123710025212065) (lf 286744))) (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 15906676941)) (node (lf 44531361898505) (lf 106114751783081) (lf 6107619411) (lf 17114816699)) (node (lf 3959660571) (lf 68723839311931) (lf 139103053766813) (lf 3350935)) (node (lf 1351843) (lf 35738289045536) (lf 59930162520133) (lf 92369446043676))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 7315497029) (lf 17114718415)) (node (lf 12013707411) (lf 1466419) (lf 118761350267028) (lf 139104060407996)) (node (lf 3394345040695296950284) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3277149)) (node (lf 99517413531813) (lf 1597507) (lf 1062977070777794724) (lf 548899))) (node (node (node (lf 22541129293831) (lf 138553901154406) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 7449747535) (lf 129757943038128)) (node (lf 10537312403) (lf 99517816152213) (lf 9076770979996205891734) (lf 3195139)) (node (lf 423355958903881742) (lf 139100905906333) (lf 140202833862871) (lf 3219847)) (node (lf 56627600613383) (lf 15369543813) (lf 9076870067985174806694) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 5436383241) (lf 876643)) (node (lf 112710479093893) (lf 16040583343) (lf 5436448785) (lf 17114783959)) (node (lf 188423) (lf 4228358203) (lf 68725718605853) (lf 3195179)) (node (lf 53330676293657) (lf 8523341871) (lf 123709622460577) (lf 12885426200))) (node (node (node (lf 4630814725) (lf 876611) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 1925325) (lf 15906480301)) (node (lf 7674566190327676371080) (lf 12953460911) (lf 1761491) (lf 68727731888189)) (node (lf 120409073885339) (lf 35738221977645) (lf 139103322218701) (lf 3227975)) (node (lf 1351717) (lf 106115691421857) (lf 486445941139456036) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 14832771277) (lf 140203773452463)) (node (lf 7748434236364146507923) (lf 483379) (lf 52232641470487) (lf 69827176546398)) (node (lf 121506572230797) (lf 103916399665309) (lf 6510338127) (lf 3178861)) (node (lf 125905424130181) (lf 811075) (lf 56631493189671) (lf 15033720928))) (node (node (node (lf 13745036271621) (lf 17046683755) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 7449862223) (lf 811091)) (node (lf 12147990677) (lf 103915996881045) (lf 15034163414) (lf 3293443)) (node (lf 4362346525) (lf 1564735) (lf 1008928926708973774) (lf 92368640737296)) (node (lf 96218610196615) (lf 6912860231) (lf 57731273498665) (lf 15771959336)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 57179302821896) (lf 1925347)) (node (lf 1171471) (lf 35737416622121) (lf 123709085573265) (lf 8389615707)) (node (lf 10134634630) (lf 12819341499) (lf 68725718491165) (lf 3326251)) (node (lf 123708011454621) (lf 139650796044462) (lf 1013431976714698912) (lf 15033171992))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 1794243) (lf 1957999)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 14430134419) (lf 68727664771132)) (node (lf 981886983818403986) (lf 68723839311917) (lf 14832738461) (lf 3260747)) (node (lf 55528894308389) (lf 106115557171361) (lf 125909316706469) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 15906480325) (lf 16040960209)) (node (lf 29139004465171) (lf 12550824083) (lf 47834259308566) (lf 1148555360443678942)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 8523604059) (lf 3211631)) (node (lf 8412490009117514285188) (lf 1859779) (lf 468430992672604198) (lf 1925283))) (node (node (lf 22541666230281) (lf 4228243495) (lf 14966989007) (lf 2056439)) (node (lf 1677910035) (lf 846776247694688404) (lf 4501428942933745877018) (lf 3211535)) (node (lf 6509830169) (lf 4362592303) (lf 53332690051153) (lf 13087408144)) (node (lf 783718705347707014) (lf 56630687948871) (lf 860261) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 745549) (lf 68726792429613)) (node (lf 113811198713999) (lf 35737416605713) (lf 14027432081) (lf 17114833147)) (node (lf 13745371906056) (lf 16845856923) (lf 139103322218715) (lf 3178813)) (node (lf 303139) (lf 35738221944865) (lf 6913040483) (lf 1925144))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 5436448837) (lf 13503584176538449985582)) (node (lf 5570207763) (lf 12953460905) (lf 14564237461) (lf 139105000063196)) (node (lf 33537319477269) (lf 68723570810909) (lf 1826911) (lf 3293521)) (node (lf 55528894275589) (lf 869299194305118368) (lf 1062977070778040516) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 15906480269) (lf 130857723297968)) (node (lf 29139004465157) (lf 32988906012708) (lf 135804250415255) (lf 1148553160883421374)) (node (lf 4228128795) (lf 139101174472861) (lf 8523604047) (lf 3309935)) (node (lf 3154452519) (lf 6778560517) (lf 9076870068535266394278) (lf 105564391079976))) (node (node (lf 92918464454791) (lf 7449600047) (lf 16040714439) (lf 2056419)) (node (lf 204823) (lf 4161159206) (lf 16846151899) (lf 3326229)) (node (lf 18143888220177) (lf 69823350956079) (lf 436900847076114464) (lf 15771762704)) (node (lf 22542605918217) (lf 118211393151111) (lf 15638257893) (lf 125356405981236))))) (node (node (node (node (node (lf 548871) (lf 139650057355316) (lf 548871) (lf 548871)) (lf 468400752277356552) (lf 5436399685) (lf 1925227)) (node (lf 95118293082253) (lf 12819226791) (lf 1712209) (lf 1728691)) (node (lf 188435) (lf 12886417588) (lf 1810525) (lf 3227943)) (node (lf 53330676293661) (lf 516143) (lf 123710025179297) (lf 1335320))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 1695949) (lf 15906676909)) (node (lf 44531361882121) (lf 97318524493969) (lf 5839151123) (lf 16846119099)) (node (lf 6107144219) (lf 33539064504349) (lf 15101305037) (lf 3227973)) (node (lf 1368227) (lf 35738154827808) (lf 59930162520101) (lf 98966515908636))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 1053944579064430754) (lf 7315628109) (lf 17114718383)) (node (lf 10403111059) (lf 434227) (lf 120960373522580) (lf 2089087)) (node (lf 88521223397525) (lf 106115557187765) (lf 69825498701911) (lf 3342685)) (node (lf 125905692598437) (lf 565315) (lf 1892455) (lf 1335363))) (node (node (node (lf 22541666164743) (lf 139653412798566) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 6375989319) (lf 1007715)) (node (lf 12147925139) (lf 103916265447589) (lf 9076798002144061472918) (lf 3227907)) (node (lf 423372451980984342) (lf 7084401006900703232156) (lf 140202833862863) (lf 9663873040)) (node (lf 6912598055) (lf 1026932878448541828) (lf 1908841) (lf 125355600674856)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 7047094281) (lf 1007723)) (node (lf 112711552966797) (lf 16040452239) (lf 6510223377) (lf 16577781975)) (node (lf 5838659591) (lf 8254890043) (lf 68725987057741) (lf 3244331)) (node (lf 53330676293649) (lf 140200686117051) (lf 1013431976714764496) (lf 548888))) (node (node (node (lf 9463472261) (lf 1925187) (lf 9463472261) (lf 9463472261)) (lf 876591) (lf 1695939) (lf 139104127590605)) (node (lf 7674638247921714299016) (lf 11879702673) (lf 1794259) (lf 68726792364093)) (node (lf 102265051635858) (lf 35738221977629) (lf 123709890863261) (lf 3162443)) (node (lf 29140078370853) (lf 106115691389105) (lf 468429893160960036) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 15033262176) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 15906513101) (lf 131407143362735)) (node (lf 1220629) (lf 417811) (lf 52232641372183) (lf 69827176546366)) (node (lf 103914654638229) (lf 139100906021045) (lf 8523620447) (lf 3244397)) (node (lf 125906229502117) (lf 1614019) (lf 61029808136231) (lf 15302156388))) (node (node (node (lf 22541666164741) (lf 17047576702) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 7449731087) (lf 811059)) (node (lf 12147925125) (lf 846777897163571364) (lf 1794139) (lf 3326211)) (node (lf 6509830173) (lf 4362592315) (lf 1144037465621479630) (lf 98965710602256)) (node (lf 127005338443943) (lf 6912925767) (lf 860263) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 15772155968) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 57179973926920) (lf 2056427)) (node (lf 9961593105863934074886) (lf 35737416622097) (lf 14027448465) (lf 8389615675)) (node (lf 18143619768341) (lf 12685107355) (lf 12839366271999406604316) (lf 3178801)) (node (lf 123708011454609) (lf 1581121) (lf 1013431976446263456) (lf 15301640216))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 1925339) (lf 69826438291535)) (node (lf 1204243) (lf 12953460909) (lf 14698569875) (lf 563017030879117372)) (node (lf 119859250946194) (lf 68723839311901) (lf 16980353181) (lf 3293515)) (node (lf 55528088969221) (lf 106115557105825) (lf 130307766132933) (lf 10469859356))) (node (node (node (lf 10134610055) (lf 126459138850916) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 13758931085) (lf 15906709713)) (node (lf 15944596496389) (lf 837768498751226002) (lf 51682885550102) (lf 1148555360443678910)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 69825364418639) (lf 3244399)) (node (lf 8412526037914533249156) (lf 1613893) (lf 495453140528185382) (lf 16912769148))) (node (node (lf 1677860873) (lf 3154436111) (lf 16040730831) (lf 2023651)) (node (lf 1677910035) (lf 846777897163456660) (lf 14967087323) (lf 3178773)) (node (lf 4362346513) (lf 532543) (lf 53332690051105) (lf 117657408552976)) (node (lf 1035923583015338118) (lf 56630687883271) (lf 7047258153) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 876621) (lf 13429720636300764741676)) (node (lf 113261375774854) (lf 35737416572945) (lf 15101206673) (lf 16980599003)) (node (lf 17593863946248) (lf 1548349) (lf 123709890977949) (lf 3244349)) (node (lf 319523) (lf 292768064666468384) (lf 106993846205060452603936802) (lf 16912449560))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 6241787981) (lf 17114718439)) (node (lf 5570224147) (lf 11879653521) (lf 14832672917) (lf 139105000063164)) (node (lf 51129505521685) (lf 68723570745373) (lf 53332690034775) (lf 3227987)) (node (lf 88253503491431971867082756) (lf 869299194305052832) (lf 1062977070778040484) (lf 11275624488))) (node (node (node (lf 13356032135) (lf 139653278580836) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 1695823) (lf 1071986469257216176)) (node (lf 10182728842672787832836) (lf 32988906012692) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 6375612439) (lf 103915996946589) (lf 123710025195735) (lf 3342703)) (node (lf 56628003282983) (lf 11953940561512599404548) (lf 8781695141208057757862) (lf 11274838056))) (node (node (lf 79174032212100) (lf 4058562945784431820814) (lf 13893165199) (lf 2056403)) (node (lf 5838675991) (lf 4161159190) (lf 14967070875) (lf 3178789)) (node (lf 35736342732825) (lf 8523358271) (lf 53332622934048) (lf 138548129792016)) (node (lf 26940786663433) (lf 127008023044231) (lf 128108608659625) (lf 126455917625396))))) (node (node (node (node (node (lf 548883) (lf 12885450816) (lf 548883) (lf 548883)) (lf 97318121824421) (lf 4765294601) (lf 893035)) (node (lf 112710479126669) (lf 16040452263) (lf 6510223439) (lf 1126035161941164210)) (node (lf 5838659603) (lf 12416614568) (lf 68725987057755) (lf 3309863)) (node (lf 35736342700049) (lf 8523341871) (lf 123709890961569) (lf 11274616856))) (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 1679555) (lf 16980484301)) (node (lf 44533509529617) (lf 11879702697) (lf 6107586579) (lf 2072701)) (node (lf 102814874558611) (lf 68723570860085) (lf 16980386013) (lf 3293509)) (node (lf 1466531) (lf 106115691421881) (lf 59930162274341) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 3984911095072614285324) (lf 16040714415)) (node (lf 12013723795) (lf 3959857203) (lf 120960776175764) (lf 69827243532351)) (node (lf 103914654638235) (lf 106115557187741) (lf 6510338135) (lf 3318163)) (node (lf 99517145063557) (lf 581699) (lf 57731273252903) (lf 1597603))) (node (node (node (lf 1677795335) (lf 16912449643) (lf 1677795335) (lf 1677795335)) (lf 8707709976289488437388) (lf 7449731143) (lf 1007699)) (node (lf 99516339626117) (lf 103916265447573) (lf 9076798001593970114710) (lf 3252619)) (node (lf 1318945) (lf 9298023808194401632412) (lf 140202699612375) (lf 85771570872336)) (node (lf 6912532487) (lf 1630279) (lf 7047274597) (lf 126455112319016)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 57179973926980) (lf 1941739)) (node (lf 918828891648401540) (lf 8781505959783715618958) (lf 12396644407632502292496) (lf 2056315)) (node (lf 712727) (lf 8254906427) (lf 53332555702301) (lf 3260715)) (node (lf 106113677893777) (lf 140200686117039) (lf 8302034753247350751392) (lf 1597464))) (node (node (node (lf 10000343173) (lf 1597547) (lf 10000343173) (lf 10000343173)) (lf 876603) (lf 1794255) (lf 139104127590573)) (node (lf 7674638256168252850316) (lf 106114751766697) (lf 1728659) (lf 68727664902236)) (node (lf 119857237680274) (lf 68723839311925) (lf 139103322218653) (lf 3195211)) (node (lf 55528357437477) (lf 106115691389089) (lf 486444291670442020) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 15772418144) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 14027432077) (lf 9372022478413690945710)) (node (lf 15944596496403) (lf 12550840499) (lf 51682885648454) (lf 69827176415294)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 69825364451415) (lf 3309933)) (node (lf 125906229436549) (lf 1630403) (lf 495453140528414790) (lf 15436374118))) (node (node (node (lf 1677795333) (lf 139654889193596) (lf 1677795333) (lf 1677795333)) (lf 3288719375) (lf 4058707078566841466894) (lf 679987)) (node (lf 810733704834072708) (lf 846777897163571348) (lf 6376104027) (lf 3350935)) (node (lf 2214797329) (lf 4362592315) (lf 1144036915530088654) (lf 105562780467216)) (node (lf 127004935774343) (lf 5839052807) (lf 7047274537) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 128105521160329) (lf 57179973910536) (lf 1941613)) (node (lf 96216999387271) (lf 35737416605737) (lf 15101206733) (lf 8523833435)) (node (lf 13745439023113) (lf 12819325083) (lf 12839492372788972978204) (lf 3211569)) (node (lf 105563922071696) (lf 35738356260897) (lf 1013430876934635680) (lf 15435874328))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 1053962173398220994) (lf 69826438291503)) (node (lf 1543675923) (lf 11879686289) (lf 14832836805) (lf 68726725247036)) (node (lf 1286173) (lf 33538661785629) (lf 139103053652125) (lf 3342667)) (node (lf 29140078338053) (lf 7121298999747529801888) (lf 128108474179749) (lf 15771861020))) (node (node (node (lf 13355835527) (lf 15301697636) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 15906611405) (lf 15638077617)) (node (lf 29139004497941) (lf 1482805) (lf 122610110881991) (lf 1148555360443547838)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 6376054863) (lf 3260783)) (node (lf 8412526040113556504708) (lf 6778626117) (lf 131407277777095) (lf 17046986878))) (node (node (lf 2751602697) (lf 7449468967) (lf 14027448463) (lf 2023635)) (node (lf 47830433718291) (lf 3422871575) (lf 16846135515) (lf 3227925)) (node (lf 6509830161) (lf 8523358271) (lf 53332555735073) (lf 123154966773776)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 7047258153) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 647235) (lf 13429788191944845393964)) (node (lf 1187857) (lf 11215841098488869093392) (lf 1008921229322190992) (lf 16980598971)) (node (lf 17593863929864) (lf 35738222026805) (lf 16980353243) (lf 3277117)) (node (lf 417827) (lf 35738289143856) (lf 15504023779) (lf 17046683672))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 7315529805) (lf 16040911055)) (node (lf 10134659219) (lf 12953460881) (lf 120960776290500) (lf 139104999932092)) (node (lf 51131384602653) (lf 95507501207548606221221916) (lf 69825498701915) (lf 3277139)) (node (lf 88255274378863047984037892) (lf 869299194036617376) (lf 1044961022799544484) (lf 12080930868))) (node (node (node (lf 1122313) (lf 15435915366) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 5436465223) (lf 130857723101360)) (node (lf 10182836931262867980292) (lf 29140413874196) (lf 8191327264458147414166) (lf 3162371)) (node (lf 6375563287) (lf 139100905971885) (lf 140202833862875) (lf 3252619)) (node (lf 2751782919) (lf 15369609413) (lf 9076843046387410583718) (lf 13087604776))) (node (node (lf 92368171745412) (lf 11879702695) (lf 16040845519) (lf 2056371)) (node (lf 1677910023) (lf 3355754518) (lf 14698569883) (lf 3227941)) (node (lf 53328528777241) (lf 516155) (lf 53332622835744) (lf 139647641436176)) (node (lf 468400752277372964) (lf 963883583311200390) (lf 15638257833) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5ac438c3750741 0x21d61f684ce90e7 0xe2443bc6910d9d 0xe341c7824490f3) (w 0x21f633386ce90f7 0x137243fc54709a9 0xbfa440c68b0ad2 0x1352441c5d30cda)) (q (w 0x153443c488587da 0x11542288156910f 0xe1c0ed82fa9113 0x1bf438681bf0462) (w 0x1b7c37286e10dce 0x40c08c488b8012 0x24404c80ac911b 0xe4436c488f886e))) (q (q (w 0x19dc33e86d29123 0x514060812c9127 0x56418a8134912b 0x19a417e415182a2) (w 0x134244cc6cf112f 0xb1417e489b8cde 0x1aea44fc10f113b 0x1a2c27048a18d36)) (q (w 0x229608784d29147 0x137e26f867709c9 0x21fa272c0d705b9 0x18843fd487f81fa) (w 0x19cc35d48a79006 0x22ae2cd85ce9153 0x2282456c69b0d7d 0x206440788af8c42)))) (q (q (q (w 0x22bc3f248b1902e 0x1cba459c7ef0fda 0xd5445648b58ec6 0x1e2c3ce879f116f) (w 0x22ee31085ba9173 0x133c45ec6670d95 0x1e1c181878a917f 0x230e34d86bc9183)) (q (w 0x2122462c3770d9d 0xabc12248c78bce 0x9e413a82fa9193 0x232e15d83c084f3) (w 0x1b0a466c2c505bd 0x19fc35e48cf8c42 0x1c443a3873491a3 0xbba469c2310846))) (q (q (w 0x22fa46ac0e505a2 0xee2234c46908da 0xd5435f446d8576 0x141418e86be917f) (w 0x1c4a0a0c1430282 0x13020a1c2310dde 0x21f426747138956 0x70c43d83b891af)) (q (w 0x19b42d648d986aa 0x23761b086be91b7 0x130246fc69f0489 0x95412248e18a6a) (w 0x72415d822284ab 0x68c0d2821e91c7 0x239630b86c2843f 0x1632473c6970d9d))))) (q (q (q (q (w 0x1c4411848e98a56 0x23ae29388ac8e23 0x140a476c52f11b9 0x134225ac4b50252) (w 0x144435948ef90fa 0x23ce1bb82fa91e3 0x15f2352c6a50d0d 0x22d43a948f582f2)) (q (w 0x23de31c88b58846 0x5e447cc37d0745 0x23f634d86d291f7 0x1b9247fc0770ec9) (w 0x2406004870d0ebe 0x1312481c35f0489 0xd3448149058a0a 0x241e1be88769207))) (q (q (w 0x16aa484c2c505b5 0x1514267490b8cca 0x243e0b380b0921b 0x2aa488c2c505f5) (w 0xd8c1224913810e 0x6cc2d6434f869e 0x1bb637786ec86c7 0x1740f9c1a503e5)) (q (w 0x24560d981fe8ddf 0x198248bc3771221 0x1a443594919890a 0x24762fb85ac9237) (w 0xf3c1ff491f8366 0x10da490c47907ff 0x198432d84710c56 0x96432c4923879e)))) (q (q (q (w 0x1a8c12249258cc2 0x24a62388660924f 0x22495c0f10239 0xef2372c6e70dca) (w 0x1962373c28504fe 0x1134318492d890a 0x104a497c65b0cc2 0x15342be49318bee)) (q (w 0x24d6039811c9267 0x1a9249bc0f10601 0x1e449846a58962 0x24e622186ae9263) (w 0x91249dc0790f45 0xae4059493d83da 0x24064808230927f 0x16fa4a0c6170d5d))) (q (q (w 0x1a1a4a1c1ab07aa 0x8c24a2c6a305a6 0x19b417d470d8e1a 0x252633285a8928f) (w 0x108a4a5c0790825 0xd1412247318e62 0xd741a58244929b 0x254631085bc929f)) (q (w 0xbba4a9c03100fd 0x32416a495584b6 0x2566042826692af 0x1daa4adc6691189) (w 0x16f24aec07900ea 0x3ec180495f8c5e 0x62c0bf87a692c3 0x259633486ce92c7)))))) (q (q (q (q (q (w 0x1b7e37086df0011 0x15f2370c38912c1 0x1854493496782fe 0x25a629d857c924f) (w 0x4724b5c0730ee9 0x1a6c36a496d81fe 0x25c61b5830092df 0xbfa4b9c06f023d)) (q (w 0x14142604975858a 0x19bc17f4977819a 0xf8c2df497989a6 0x25f633784d292f7) (w 0x4724bfc0790239 0x36408f498181f6 0x6cc2fb82009307 0x261e04280ae930b))) (q (q (w 0xb744c4c6690d65 0x263615b80ae9317 0x13124c7c3e3098d 0x26124c8c2dd019a) (w 0x15143f7499380f2 0xdd448849958fc2 0x266625584e0932f 0x25324cdc29d0749)) (q (w 0x151c2be494d86a2 0x16fc22985bc933b 0x26861ea84c6933f 0xe924d1c4ab0985) (w 0xe824d2c33502fa 0x156446249a782ce 0xb7c33685aa9353 0x1984226865a9357)))) (q (q (q (w 0x26be03c8202935b 0x26c61f6855909a9 0x26ce269866b0b9d 0xefc1dd82a91299) (w 0xf04159887a936b 0xaac1df49b78776 0x26ee32582449373 0xda24dec56109b9)) (q (w 0x25321b4c3bf0326 0x9124dfc35510d2 0xf021a3c34706ae 0x74c17649c1856a) (w 0x234a4e1c237059e 0x174a4e2c6350c6e 0x156443c49c78cd6 0x27061a889c09393))) (q (q (w 0x16524e5c49d0ee9 0x165a4e6c4910ac2 0x178a4e7c4970a5a 0x156443749d187ce) (w 0x275633f82ee93a7 0x26624ebc9c709a5 0xf542d6499989d2 0x276e31086bc93b3)) (q (w 0x1b5212ac28104a9 0x277634485e30cf6 0xbb24dcc87b1371 0xf5420b49df8d06) (w 0x278e31e86d293c3 0x178a4f2c68305e1 0x1bb400449e78d1a 0x27a634485da8ddb))))) (q (q (q (q (w 0xaac1df828b0cbd 0x17ec34685de93d7 0x1dc20b49ed8b3e 0xc741b583ba93df) (w 0x27ce1f685d493e3 0x17424fac6170cbd 0x255417849f78b36 0x228e2b188a292ab)) (q (w 0x174a4fcc03502b1 0x27f61f689fb8b36 0x13024ffc9270da9 0xd241224a018a4e) (w 0x167c2ec4a0386b2 0x281e34886cc940b 0x249a504c6911351 0x282e36d86d70c8a))) (q (q (w 0x1a3c17e836b0dad 0x19ec2e04a0d8cd2 0x19cc36d4a0f8d76 0x9740e946d98db2) (w 0xb5236dc1a3006a 0x184432742d5834e 0x10061e784008c9f 0x7d21f2c3cd07c9)) (q (w 0xf3c20141f5834a 0x18c630786308807 0x7420e9c1a303a5 0x68c0ea41d18346) (w 0x75e0d181d683ab 0x9524abc31912ad 0x181c30f42558346 0x1876303861c8c3f)))) (q (q (q (w 0x12a20f4c19d03d1 0xf141ee44a98792 0xfde1e383f687bb 0x18ea0dec19b0379) (w 0x182431c463b8c12 0x1676305859c8c73 0x7020dfc19b037d 0x17a44fe41c18336)) (q (w 0x26c607e89b093fb 0x270a491c2391245 0x155423449c38482 0x271630489c488d3) (w 0x223a46cc1a311b1 0x66c445488f802e 0x1bae37580088337 0x22371c6e30011))) (q (q (w 0x1c2411840098dd2 0x1c2638582308dd3 0x108a118c70f0461 0x1cbc211470b8e5a) (w 0x1cb639984228e1f 0x108a397c7350845 0x1cf425444238e6e 0x12a639f84a88e67)) (q (w 0x1ba22cec7490b39 0x1d8438546e98ec2 0x1b8e3b186e28e17 0x1c3a384c7630e11) (w 0x1d8c2ce470f8ec6 0x1bde3af86f68b3b 0x1c1237fc75f0dfd 0x1d7c39247058ebe))))))) (q (q (q (q (q (q (w 0x1cae3af872a8e4b 0x1d5a399c75f0e65 0x1d6400447358eb2 0x8c63ac82308013) (w 0x1c9a396c7590e59 0x1d1c39d47278e8e 0x1bae3a386ea8e6f 0x1bea397c7470e5d)) (q (w 0x1c8c39046fb8e46 0x1c8e418801c8e43 0x72216c42d0039 0xf3400e43d187a2) (w 0x1cee417801c879b 0x721e1c3c30039 0xf4c00e43cf879e 0x109e213801c87a7))) (q (q (w 0x72219c4330039 0x209400e473d8fbe 0x1d1e404801c8e7f 0x723a4c8350039) (w 0x207400e47579072 0x1d7e414801c8eb3 0x723b0c78f0039 0x1fd400e47639042)) (q (w 0x1dce3b9801c8f1f 0x10da00ec7ab0039 0x1f1c21b401b8036 0x4600884368f57) (w 0x1eaa00bc017086d 0x1f4c39144378fa6 0x1eae0d389568e47 0xf0a39dc7d10e75)))) (q (q (q (w 0x6a41e943c38f8a 0x6860d0859c87a7 0x1cfa2cec7bd0e79 0x1f043a3473d8f9a) (w 0x1d1e3ea87488e7f 0x1d623a4c7d70ead 0x1f3c3af47578f92 0x1d7e3c287608eb3)) (q (w 0x1e3a3b0c7cb0ec5 0x1da43b947638f7e 0x763d0801c8ed3 0x223a3b9c30311b1) (w 0x6cc4d5478f8016 0x1f4e1ba889e8f8f 0xb6a3efc1b30b61 0x24023fac1b311b6))) (q (q (w 0x6c4404c2c9058e 0xbf240ec2e105ba 0x1962410c375021e 0x5a412c623092e) (w 0x1afa414c55f0aca 0xe2444f482f84c6 0x25541b382ee9063 0xb721b3c67f0d46)) (q (w 0xdf41d04835858a 0x234a445c32d1073 0x16b4303824d0886 0xfb43fe488f8b56) (w 0x17fc31e865a91b3 0x1b5c145839092af 0x1b924d5c69b11fa 0x134426a84a507de))))) (q (q (q (q (w 0x20424584469423 0x20630c851307ae 0x1e92223c5f310b9 0x1632509c32f066a) (w 0x285e2b28a158922 0x216a50cc5f30ff5 0xcd44394a1b8be6 0x287e1968872943b)) (q (w 0xbf2510c5350d85 0xf542624a2381f6 0x289e16182fc944b 0x28a614082890151) (w 0x270c167803905d9 0x16ac33286ae9387 0x1afc12c88de9457 0x78c48048df8d86))) (q (q (w 0x1a6c36b4a2d83ba 0x28c607d8a26945f 0xbbc01c825f03a5 0x1b0c35f867f05da) (w 0xb3c4e182ee9467 0xacc15482449387 0xace07a86e48553 0x138a473c53f11cd)) (q (w 0x35408f4a358cfa 0x28e60f089f6946f 0x226251dc5410af9 0xbca51ec38901f6) (w 0x4560668115144e 0x3d4513c2cd05f9 0x290629f857c947f 0xbf2521c68b145d)))) (q (q (q (w 0x1a7c35f4a458cde 0xd0c118871e948f 0x1be600486f88687 0x242520c5091481) (w 0xf41f24a4988aa 0x174a526c4531497 0x15343684a4f83c2 0x3b41e14a518712)) (q (w 0x33c3754a5381ca 0x5c00d873e94ab 0x19a417d4a578022 0x296e0ef82fe94b3) (w 0x21b400880170e91 0x297e1c186ce94bb 0x2172530c06512d9 0x3fc1594a638b56))) (q (q (w 0x241606689048567 0x181c30686b110cd 0x1c6e38d833e94cb 0xef2533c0cd0981) (w 0xdc1f24a6986d6 0x3ac0ac84c508aa 0x29b630686ae94d7 0x1aca537c2cb0ce1)) (q (w 0x29ce1948a718d2a 0x1b3253ac68b0db9 0x1b4253bc26d04e2 0xbd253cc26d04e2) (w 0x1d2c30f4a7b8612 0x29da53ec6070e16 0x2966136826b14b2 0xa8453fc6e90e29)))))) (q (q (q (q (q (w 0x1ce638587389503 0x187a541c38105f5 0xb2c5414a85849a 0x2a1e03c89809507) (w 0x2a1a544c60b0b55 0x19b42e94a8b82e6 0x9b41358300951b 0x2a4613682fa951f)) (q (w 0x1ada536c60714d9 0xc8c5384a938496 0x10ec4a486ae952b 0x16943384a978c32) (w 0x1be637c80de8b4b 0x174a54cc1730af9 0x9ac4fb4a9b8092 0x166c2d54a9d84e2))) (q (q (w 0x119423585ce953f 0xd541a987b89543 0x2a6e0238a9a9547 0xbea38cc6e50e31) (w 0x18f43304aa586d6 0x2aa62cd85a8954f 0x1cc2555c0790401 0x11142d84aad890e)) (q (w 0x33c28b4aaf8882 0x1cc439686e50e86 0xbcc33f86be8a2f 0x1d423a1c3550e5b) (w 0x2ac63038a850286 0x2ace30686090d95 0xdc455ac6990d9d 0x2ae622285a8956f)))) (q (q (q (w 0x2a6a55dc63d0db1 0x12ac2624abd8b36 0x2b0603c8414957f 0x1ac2544c6071511) (w 0xe82561c61b0496 0x169c20b4ac586e2 0x169635485a4958f 0xf32354c0b70df1)) (q (w 0xdbc1d04ac9807a 0x123420b4acb8646 0x186c4858ac2959b 0x2b3e0f082009217) (w 0x1cf2568c0270401 0x2b4e008801b002e 0x2a4a56ac61d0d5d 0x18f436e4a93849a))) (q (q (w 0x6d4036820495af 0x2b6e1bc83a295b3 0xe8a56ec1fb05fd 0x153443b4adf86ea) (w 0x2b8e076874695c3 0x26fa572c0cd0231 0x4624dfc3550faa 0x2ba60668ae781f6)) (q (w 0x4d2575c4870afd 0x1312576c157001a 0x2b22577c4ab01d6 0x14ec26f4ac98346) (w 0x295e40a8a5695e3 0x2bc2579c1ab0b61 0x1d5431c4af187ce 0x2bde34c86cc95eb))))) (q (q (q (q (w 0x23f257cc0fb05fd 0x18a44614afb8c86 0x187257fc35f15fb 0x18e2580c72f0e9e) (w 0x21ec36a4b038eba 0x2b161918ac4960b 0x2c1e14982970e21 0x29ee075836114f5)) (q (w 0x6c00880170ead 0x19ec36e4b099086 0x2c361ba89609617 0x234a587c4ab09cd) (w 0x1a7c3604b11956e 0x25637980949627 0x282a379c95b05f9 0x21ec4ff495b90f6))) (q (q (w 0x104a4ffc2b50556 0xf9c26f4b1587b6 0x130c22883e4962f 0x340728b198982) (w 0x2c7634f86bc9637 0x91448186290d79 0x137402d8112963f 0x5c5644b2189c2)) (q (w 0x2c9600883e49647 0x2c9e2a4853f0e5d 0x2ca62a4853f0e61 0x2976436801b14b9) (w 0x15f2595c47b0db9 0xaac1224b2d8a22 0x1b4c4364b2f856a 0x68c1764b318c2a)))) (q (q (q (w 0x18445984b33834e 0x2cd657f887a9663 0x139a59bc67f05e1 0x2cee0788b3987ce) (w 0x2cf607580ed0039 0x1dea59fc2bf0781 0xd4c5994b41857e 0x3941e74b438f42)) (q (w 0x2d1e34986ae968b 0x1bca59ec0e51679 0x24dc26f46f386ee 0x12ce25983d0926f) (w 0x5625a4c6910d95 0x191436a4b4b810e 0x189c29888a0969b 0x1b6c34282f2969f))) (q (q (w 0x2d4e25e82f296a3 0x15fa566c0751599 0x121c2078b5588ca 0xa5614a8ada96af) (w 0x3ec0ce819f05fd 0xdcc54e83a2833b 0xf5c30c85a8833f 0x3ec1ba82fc953b)) (q (w 0x2d661f384dc95b7 0x2a825adc45307c9 0x152c2bf4b5d8b36 0x2a842bf4b5f890e) (w 0x29fe53f829e96c3 0x2d8e1b981e505f5 0x1bac15981e705fd 0x173a5b2c7110e1a)))))))) (q (q (q (q (q (q (q (w 0x2d845b3c46308be 0x2da63a9863a96c3 0x103a5b5c0eb05e9 0x19725b6c3c7078a) (w 0xa6c1d24b6f8c7a 0x2dc612881bc8537 0x1ac25b9c6670d65 0x31409a4b75865e)) (q (w 0x624246857e96ef 0x2c4016809096f3 0x14ec367402d815e 0x2df631086ba96f7) (w 0x2dfe344863d13fd 0x1b0a5c0c6190d69 0xfa43984b838c52 0x270443d83ba970b))) (q (q (w 0x2e262f687e6970f 0x2e2e01e85b703a5 0x74a5c6c3e70bb1 0x2725c7c2f112aa) (w 0x12b42624b9188fa 0x2e562a385789727 0x16f24e3c9c710e9 0x15fa5cbc625039a)) (q (w 0x2e6e0bc8b998a8e 0x138a5cec59f0b79 0x3942ce4b9f8956 0x121432f4ba181da) (w 0x22b25d2c6171747 0x2ea61ad8ba78a6a 0x284407b81010dd9 0x11ba5d5c7310846)))) (q (q (q (w 0x13a4389446988d2 0x1c4e29386c288df 0x2a4e1998a930749 0x1dc25d6c10309a5) (w 0x12742088baf80ea 0x2ec61e283c7090a 0x6445d7cbaf0239 0xf1c5d64bb382ce)) (q (w 0xc0c4654bb58792 0xeec18b82549197 0x167c34342558782 0x2ee608984e0976f) (w 0x2eee25f803b0981 0xbd417782d11591 0x2efe06b8118977b 0x13125e0c18b0231))) (q (q (w 0xf1c4524bc3977a 0x191436c48a58792 0x2f1e0b6857c978b 0x17c3ee88e31045) (w 0x10442f285f90be6 0x238e1e283c7081e 0x13a45e4cbb51035 0x13fc52984c11797)) (q (w 0x3ec5df4bcd89f2 0x59c0c987a9179f 0x2f343f98bcb0b22 0x2f2e3c684f909fa) (w 0xd6c16e80d70f51 0x2f3641986bf063a 0x20dc34580fb1419 0x19c45e68bd18d22))))) (q (q (q (q (w 0xf241628bb51036 0x13e427e85010796 0xc0c4aa4bd38f1a 0x20dc03c895b0fba) (w 0x1f1407d8887023a 0x1a2c41b4955905a 0x19c4161888712aa 0x5cc27e83cb0792)) (q (w 0x2ed440d8a5317a2 0x22fc4194bd589fa 0x14045e987f317aa 0x1e345e5881f09f2) (w 0x208c2f985a89797 0xf2c1e286170c42 0x14045eac6bb17a7 0x21c25ebc83309f2))) (q (q (w 0x2f6635f8871863a 0x164a5edc4f90a02 0x28404a4bdd893a 0x4740b083330e12) (w 0xe8c1d08acb151e 0x1441587c3083e 0x1607d817106ea 0x2f5c04ac78d0242)) (q (w 0x2b5a050cbcb100e 0x1a244f14ad78d12 0xf241868a6e93c7 0x92c558430d8796) (w 0x22e04581509797 0x1b625ebc2070bb5 0x2f863218bdf8aca 0x2f8e00d80110785)))) (q (q (q (w 0xd4c0994be58922 0x24743ee4be7862a 0x2fae18a813097d3 0xf1c5f6c5f90825) (w 0x1a342714bef878a 0xf2c1e2891e97e3 0x2fce1ad86c2923f 0x2fd61e583c7149d)) (q (w 0x2f925fbc35b0d7d 0x95417a4be5892e 0xc541a9813084ab 0xbd212ac82d04aa) (w 0x2fba5fcc1c90606 0x16e42624bef80f2 0x2ff65f787dc97f7 0x1e3417a8bff8606))) (q (q (w 0x71c5f44c0186aa 0xf2c1e28c038786 0xc0c5f44c058356 0x208c60280c905de) (w 0x6ac1aa83cb078a 0x2fa45fc8bfc97d3 0x2fa63c683551802 0x2fe63c681c917f9)) (q (w 0x954177819317d5 0xf1448e42558606 0x2f44359491d8796 0x2ed42be881b0a76) (w 0x2fae40f851102fe 0xc741a987a904aa 0x24743ee830305de 0x208c60188230192)))))) (q (q (q (q (q (w 0xf2c1e281ab17f2 0x2fa441980a10f1a 0xbcc167813484ab 0x2476050825517ce) (w 0x24740648bff05e1 0x956529878d04aa 0xcec4198bd30d79 0x1a3c06b8835063a)) (q (w 0xf2c1e482c50ce2 0x2f9e29a86c0923b 0x14ec2b18a99103d 0x1a442d2883717a2) (w 0x2ed440d8be71066 0x16a42d686170d1e 0xf2c3388823078a 0x1a2c58245a58792))) (q (q (w 0x20cc34888370c8a 0x16941ad8357068e 0x19c4347891d0f52 0x1f145da881b0be6) (w 0x1e341e583c9105a 0x208c12a87f3058a 0x24761ac86bc8b4b 0xdac17e4b058d36)) (q (w 0x18bc5824be981f6 0xc5429886be960b 0x15a4098812f0036 0x2c145d4887b1486) (w 0x290e41687c50d36 0xf2c1e4868f0ce1 0x7ec37f81be97f3 0x1b1c04189110de2)))) (q (q (q (w 0x15f42c08337014a 0x19c408f82dd0282 0x149c40f817f119a 0x41e48b7d0a0a) (w 0x168409084190796 0x2ed440d8a43106e 0xb145fc87a901ae 0x19c43478bcc8107)) (q (w 0xf2435380830a6a 0x2c2041c2c50796 0x1f743b882bb031e 0x24c051805f090a) (w 0x58c08e857f03c2 0x14ec07d817315f2 0x158c5e840a397a2 0x167c41380a3103e))) (q (q (w 0x1a4441b868b0d0e 0xf2c1e486710d1e 0x2ed440d84ab0242 0x29619d82dc8147) (w 0x28c3d4814181ae 0xb142d280831066 0x28412a87f30f56 0xb1427240838f1a)) (q (w 0x20c04a88068147 0xc345e542559066 0x1f0c1d183a10b5e 0x169620c83cb078a) (w 0x16922d7c69b11d9 0x724122882304d2 0x6ac0e1837502e2 0x49c17782f30612))))) (q (q (q (q (w 0x1e3441687c506c2 0x32406086a7100e 0xe8c13781608d8f 0x6ac0e488230b4a) (w 0xc5417782f30612 0x484098837501f6 0x1ea40be80c90182 0x284363878d100e)) (q (w 0x30612a86a70106 0x1fcc064c2c515b5 0x201c3c680c10263 0x2eb440d40c18106) (w 0xf241e38bbb09d2 0x9bc2558bc884df 0xc22137c3c30a4e 0x169617782f3038e))) (q (q (w 0x30412a826f0f19 0xb14125834284df 0x19c41d08a590596 0x14d45ea868f0746) (w 0x20ac3e183c90f52 0xd0e1bb86a70796 0x13922d2ca530b49 0x16943f982c5065a)) (q (w 0x4dc0998319062a 0xf0c3c688070142 0x2f52050c0830182 0xd0c29a88370d36) (w 0x207c0c580a10f52 0x20c403825504de 0x124c2ca40838f1a 0x3061628a228143)))) (q (q (q (w 0x95626084510985 0x1b5a137c5f117e9 0x173a18cc31b062e 0x2f9218dc8270c66) (w 0xe240604343905a 0x1b1e0b8811c89cb 0x16e26e805b09c1 0x4ba378c3fb09bd)) (q (w 0xe8a3d5c0130a5e 0x290e1ba88ed82f2 0x2f2e02f82bd0439 0xf925eac4970b2d) (w 0x4725f2c6210c4e 0x40c08e4bf580ea 0x2ffe2a6883697f3 0x300634f85010265))) (q (q (w 0xf2c1e482c50ce1 0x2f4e5e986c29807 0x13fe27f84f90981 0x2afc0c783511491) (w 0x14141df83b9015a 0xdac04984850ee2 0x238c5bc857d00be 0x206c08e816502c6)) (q (w 0x3ec0b982bb176a 0xee20b1c3030242 0xc5e0968315062e 0xc0c0b182bb01d6) (w 0x2c0098bef0fba 0x30165f7878c82c7 0x301e35584850af1 0x125404c890f0af9))))))) (q (q (q (q (q (q (w 0x130412a80170a0a 0x301c059409989fe 0xb740a48145179a 0x1e3406680ef097a) (w 0x5420a2c68f0fe6 0x5c27fc18f010e 0x20dc27e8569025e 0x12dc5e6869117a2)) (q (w 0x4c41681450132 0x1fcc162878d0016 0x1ea204cc4ab0d1e 0x59c0bf80b30296) (w 0x14142bc857d090a 0xb743558a98828b 0x51455f8bcd019a 0x1dc415d807b0132))) (q (q (w 0x206c60287dd16f2 0xb146018bb50d1e 0x2663c681630fe6 0x1a2c5d483190259) (w 0x300c5e8883317fe 0x1dc20a2c53b0026 0x232c471818f091a 0xd4c5f787dd0606)) (q (w 0xc0c15d83168297 0x1fcc0a58bef0fba 0x2645e48013028a 0x1441940998f1a) (w 0x1e340418099100e 0x140409a40058242 0x4ba0a2c0130d3e 0x21c400986bf09f2)))) (q (q (q (w 0x201c00281450316 0x52e041878d0132 0x5140a5853517b1 0x20c04c88070316) (w 0x4b2002c0050f1a 0x1afa04cc6bf062a 0x516297835b028a 0x2620a5c3150d7d)) (q (w 0x1eaa04cc0131802 0x51404c816389f2 0x30040a581328133 0x2f6a099c1630026) (w 0x201c09987a902fa 0x206a099c78d0132 0x207c0a2c8a509d2 0x19f402d414b800a))) (q (q (w 0x51c35f41638ce6 0x52c0b1852f0b22 0x207c452881b0266 0x592099c083000a) (w 0x14ec07d817106ea 0x1e3404c88070266 0x1440f80830242 0x4ce0be83a08133)) (q (w 0x27b204ac0951065 0x17b441383fd03de 0x25604c8094828f 0x163a04cc2c50149) (w 0x29627c84fd1762 0x5a40528195175d 0x165a052c7a9025e 0x2940c98bb10a52))))) (q (q (q (q (w 0x201c3c6801301f6 0x20c002881f012a 0x16002881f028a 0x20e0c9835302a5) (w 0xe8204ac0fb1765 0x198a052c37502e2 0xd54467412f8576 0x58e1aa88ca8297)) (q (w 0x1ea20b2ca1d0f51 0x1f204aca1d012a 0xc0c111821b00a2 0x25440382bb032a) (w 0x16f4310883312f6 0x1e345f787dd0392 0xc5e00b8342812b 0x1e3418ccbb10b2d))) (q (q (w 0x130204ac145012a 0x1e3418c816715d2 0x2560a280950d02 0x1804413826f0fb9) (w 0x25604a826f8bf6 0x1e3218cc5630b19 0x1c0439b848f00ea 0xd0e2b88419083e)) (q (w 0x9441a18c050379 0x16b42d48b6d0826 0xf1c04a88230be6 0xb5c1e583c50002) (w 0x20cc2948164812b 0x2fd20b2c0950a4e 0x1e343b880fb02ce 0x5960b28807032a)))) (q (q (q (w 0x2c720dec01717c5 0x20b418b43438c42 0x106622583178922 0x133c40d89cd0379) (w 0x149420c85950a76 0x20b41e381650a32 0x25604a81450792 0x104a0b2c82d0379)) (q (w 0xe7a0dec3c5078e 0x2b6c403441986ee 0x206a20fc1930f1a 0x14ec2ae8501899e) (w 0xf1c601868f0a06 0xc5c25680050792 0x107c4e785290b2e 0x51404a87f3058a))) (q (q (w 0x157c3508502862f 0x11cc23a86d8883f 0x1aae256841e8d03 0x3340b284ad1401) (w 0xc7443d82dd0d02 0x22844568263089a 0x1e3239bc82d0f8a 0xcec3d5c2dd01ae)) (q (w 0xb1439b88719066 0x1afc18e87aa8e6f 0x1cdc41b86911066 0x201a39bc68f058a) (w 0x1cde6018737143e 0x20dc1c480c10f19 0x1634452881b0ac6 0xc5c3d481450e6e)))))) (q (q (q (q (q (w 0x21c20a2c0950fe6 0xc5c3d481450a4e 0x25604a87f3058a 0xbf20a2c67d0d75) (w 0xcbc16d431786ee 0x1eae34d89da8e6f 0x126c438c0870165 0x1a2c29d850091c7)) (q (w 0x21ec321896f0db2 0x14c428f862902ca 0x1f141e388ad1186 0x24ca280c3c9105a) (w 0x141429a87a902fe 0x25440f8501106e 0x11d432d450197a6 0x1fcc05187a8921f))) (q (q (w 0xc741aa835b1267 0x140640388330a02 0x5cc3588ba50afd 0x256c36a853b0d1e) (w 0x8cc155838f0c8a 0x20dc345882d0f8a 0x25341a38932939f 0x20b43e2831d139e)) (q (w 0x207c5da881b100e 0x2faa499c501012a 0x222455f49cf812a 0x59408c8533019a) (w 0x159c2b4817301f6 0x20dc04a881f000a 0x2226161895482cb 0x33460186710fe6)))) (q (q (q (w 0x5cc07d8119141a 0xf244e787a902ca 0x20dc34588070796 0x25440f8bb51036) (w 0x1c724aac9330a02 0x300c06f833f0dee 0x5cc07d8119141a 0x1ea40b2895b048e)) (q (w 0x1c000882d0f8a 0x206c41b868b100e 0x25541868933176a 0x19c2000c095103e) (w 0xf2407d8a0d1112 0x1a2c2be853b0796 0x25440f8bb51036 0xcec3f988070a02))) (q (q (w 0x40bf851112aa 0x140404a881f106e 0x207c000817f15d2 0x207c2808887012a) (w 0x1f0c53f4001812a 0xc741d040079056 0x2b6c16185a502cb 0x40c5839506ea)) (q (w 0x1a186c095103e 0x47412581fd00ea 0xb2c1d18a8f014a 0x3c41ba8adb161a) (w 0xc341e182d10196 0x40c5800514a6 0x162558095103e 0x72441185f30b59))))) (q (q (q (q (w 0x2ff40d583cb078a 0x197c2ff831a861b 0x12143b882bd0cc6 0x16a45b68acd0c2e) (w 0xf141e388230be6 0xc6e04a881f0796 0x7640f785d3104d 0x17c3b882bd043a)) (q (w 0x9bc0a381bd159a 0xf2c1e283c70636 0xc340028095103e 0x40988bc917fa) (w 0x16323865a8003 0xe82000c0010f19 0x190c3304095830a 0x51e20084dc8263))) (q (q (w 0x13820dec6810cbd 0xdac1cf426f8962 0xc6e13b863a861b 0x22821e2c527097d) (w 0x5ac44545018a4e 0x1c762b186d28b4b 0x173a3b8c56515f5 0x18942de478d8bda)) (q (w 0x208e19783a08f87 0x12ca444c89b05fd 0x1a3426f84e107fa 0x72416782ec8967) (w 0x232615188c89117 0xd3c32082a70cb5 0xa9c11049338d86 0x1a242ec495583da)))) (q (q (q (w 0x177434683fe939f 0x13bc2114a1f8bb6 0x1a242f04a53888a 0xe1c4694a7f8c7a) (w 0xf40e84afb8702 0x2db62dd825b163b 0x2c4a5d2c3610f4d 0x1d7a589c245069e)) (q (w 0x1e6c00880170036 0x2ec644d82fc975f 0xc4c1224bb38206 0x2ed635f86bb04c6) (w 0xb725e4c169177d 0xcec47848099012 0x2f3619c86b291e3 0x2f4624681770afd))) (q (q (w 0xce416d82510d6d 0x15641be88ee97a7 0x2f6e0b5811897b3 0x2f8e19a816b0741) (w 0x2f625f5c31d1071 0x14ec2684bd981fa 0x2ff60b8883897df 0x13425ffc6170b55)) (q (w 0x158c51748bd917a 0x6743c14c018d16 0x1e0e344896e833b 0x110c2074c038c7a) (w 0x301600583e48887 0x18cc603c53b0db1 0x302e33e84e69813 0x287e2ee8471143d))))))))) (q (q (q (q (q (q (q (q (w 0x222a606c63d125d 0x47a445c303068a 0x26e44a64c0f82f6 0x26724dccb871382) (w 0xc744724b8782e6 0x304633e84c491cb 0x280a4d0c0cd1341 0x11cc2cb4c138c8a)) (q (w 0x305e0b9857e982b 0x306631384970cc5 0x280260dc49d0b29 0x68260ec4ab09d2) (w 0x179c4fd41a18796 0x27de2f389f68797 0x25524fdc5e71579 0x181c52949558bfe))) (q (q (w 0xd9e34d836694a7 0xa5255ec5e7153d 0x924485429582ea 0x24ce2ff89329217) (w 0x17762ee86750bc1 0x2c6a2f0c5eb1471 0x10f454b4a39895e 0x17bc2fa8854952f)) (q (w 0x307e0d988cc9637 0x29521b1c59b06c5 0x2fea52ac19d01aa 0x1afc361872d0cfa) (w 0x2c8e00d8b2297f7 0x1b0c33e8a4d0989 0x3ac1b088dd0e5a 0x17e45c448dd8a6a)))) (q (q (q (w 0x23fe03c88fe9713 0x24021b1c5e706c5 0x9b418580b71536 0xbfc0ff82df05b6) (w 0x6740f082c51222 0x7fc12582da9203 0x24060f082c51202 0xb14480802105bd)) (q (w 0x1d5431d49018002 0x308e0dd82de9843 0x30960f180650401 0x2372613c1e105fd) (w 0x237629a8361119e 0x2462614c4530d85 0x3dc26949198c66 0x30b61f68c2b894a))) (q (q (w 0xbf40f2830b16c9 0x1c62617c19d05fe 0x1e0ce829f000e 0x9b438cc9470ba1) (w 0x16dc1f2494784e2 0x173a619c03d1863 0x30de2cd8c3587da 0x2b4a61cc1030235)) (q (w 0xd7c3614ad390b2 0x3dc268435f8c52 0x30f62fa87ee9877 0x103a61fc3ed09a5) (w 0x2d12620c4c707aa 0x12c42734b4581da 0xb3417f4c438d16 0x9240e04c458212))))) (q (q (q (q (w 0x311e08188888383 0x144424681830b01 0x312e1f284c49893 0x31362a68547108d) (w 0x43c2ac838911dd 0x31463428b18989f 0x314e3d68b2d1089 0x1a242f186111375)) (q (w 0x46c01484169377 0x13541f48bab00de 0x1da262ac19d0206 0x1dec00b80110036) (w 0x305660a859098af 0x139a62cc52f0d81 0xf1262dc68b0ac6 0x13c42544c5d89d2))) (q (q (w 0xa6e0c3829a8953 0x317e027805309bd 0x318634b854f0d95 0x318e07e855109a1) (w 0x234a632c8970d99 0x319e0ce854f0aaa 0x15f2634c0fd0d8d 0x2712635c57f087a)) (q (w 0x67440e49c5833a 0x28b60ce8a2c903b 0x1b7a447c19d111d 0x67400446df833a) (w 0x1b8e0ce86e28013 0x1b92376c19d0dd9 0x67437546e5833a 0x1c460ce87108dd7)))) (q (q (q (w 0x1c320a1c19d0285 0x674374470d833a 0x1c260ce87088dd3 0x2842118c19d0461) (w 0x6745884a11833a 0x234e0ce88d29623 0x2a02583c19d160d 0x67428b4a81833a)) (q (w 0x1be60ce86f88a2f 0x2ac2354c19d0d51 0x6741594ab1833a 0x2d960ce8b648567) (w 0x2bea5d5c19d1755 0x6744044afb833a 0x20262428662833b 0x7a2636c48711a5))) (q (q (w 0x1c42637c6eb0e0e 0x1b943aa4c718dd6 0x31d60bc83a098e7 0x12040564c7786fa) (w 0x4400b876098f3 0x108a63dc84f0036 0xdb45834c7d8dda 0x103a63fc3a1074a)) (q (w 0x2cb2640c48707d2 0x23042364c83830a 0x2eba642c3950f0e 0x256c4b784f508fe) (w 0xd5446188b708ae 0x2bfc3cd8785166a 0x321e0f089fc95ff 0x1e5c57f868b0f22)))))) (q (q (q (q (q (w 0x1e6c59a8c03190a 0x276c3ca83550f0a 0xef257fc3550d36 0x19b42e84c85831e) (w 0xdac44f4c8985fe 0x7941c389109917 0x11462288c28991b 0x25ba614c1b305bd)) (q (w 0x19fc35d496f9826 0x24f60d2893c9827 0x1d0428a4c8f8bba 0x100426f47418e16) (w 0x9641de4c918966 0xfa4267425984c6 0x9240ce4c938aaa 0x47c17081010046))) (q (q (w 0xff42ef4c958232 0x1cc264bc68d03de 0x18e264cc5430a7a 0x7644e84c9b84e2) (w 0x327608182fc93a3 0x3f42684c9f858a 0x328e15d87ea9943 0x328a652c1d90bc5)) (q (w 0x12345a04ca78bf2 0x138429d85791953 0x1a3416282fd01e2 0x38c3914cab8956) (w 0x178c1fe84c101d2 0x14443db891103b2 0x1a342558cab0a0a 0x184c3088c8b1612)))) (q (q (q (w 0x10ac2188c7b06d6 0x185435e4cab886a 0x32ac43446bd8c1e 0xe4a655c3a90d7a) (w 0x14c1ff4cad9146 0xdac64f879a995f 0xb540638cac9963 0x12ac3438243047e)) (q (w 0x18546588b090d1a 0x184c21a84310856 0x233216accab05ae 0x17ec2ed4cab819a) (w 0x210c64f8bae995b 0x10d4218842b09d2 0x32ce0d982049963 0x127c32c85fb15a6))) (q (q (w 0xafc62b80771962 0xb5465382bb0fd6 0x10c421586110522 0xb561b5860f086a) (w 0x178c39183fd09d5 0xbd433c82d101da 0x80c0d581d905da 0x32c63098611040a)) (q (w 0x327617682c31939 0x210c5d782050356 0x1fac03b8cb109d2 0xa4415f82bb18ae) (w 0xdac21a84310856 0xea416a8801075a 0x8443f54cb1994e 0xf9c08d85dd00f2))))) (q (q (q (q (w 0x7641778bad019a 0xbf418082c30cde 0x32d664e86110206 0x184c308821117ad) (w 0x176c02e85d897af 0x2b245eb8b8b196f 0x19e434282d10986 0x184411c82f505de)) (q (w 0x184465b4cb98c26 0x76417d4cb78c26 0x32744214cbb86d6 0x32ec2f14c9d87fa) (w 0x19e416182e3193a 0xb8e1b586130c22 0x2f5c65b85fb03a5 0x32d44214bd78472))) (q (q (w 0xb8c1768bd70d1a 0x10c421a8baf06d6 0x39407687230856 0xeb41d48cb11972) (w 0xbea16ac2d51002 0x78417d42e38b92 0xeb60f082028753 0x21a21d4c2c50751)) (q (w 0x17bc65145c98d7a 0x32760f0896097af 0x32c610180731681 0x2ebc1b58c9d1945) (w 0x21842158431086a 0x154c4e242d585aa 0x472651c6cd10ee 0x1dc1d64cb582de)))) (q (q (q (w 0xafc62b87eb0522 0x2f5c21584350862 0x32e60f08c4697af 0x1eda65dc6c90601) (w 0x1af265ec2dd01ae 0x32fe11f8869137e 0x165a5ebc2bb17ad 0x1a2436a4cc1832a)) (q (w 0x33161f385dc9987 0x1fac03a82b90ef5 0x329e6538ac1082a 0x1774663c1d90dc1) (w 0x2f5c4308cc310da 0x2ebc30a861105aa 0x33262158431086a 0x329a665c10309a9))) (q (q (w 0xf9c308860f125a 0x10c421a8baf1992 0xec4178492d8856 0x2782664c67905e6) (w 0x131424581e900f2 0x1bac29484230e0e 0x34406c83870dda 0x3344168605193e)) (q (w 0x122c03a8c388917 0x7c618448b8bca 0x200437c84c51992 0x5ec3db848b0a52) (w 0x1d461c811d019a 0x19dc5eb882d0856 0x129425188890096 0x40c26a83e909a2))))))) (q (q (q (q (q (q (w 0x2184661886d1682 0x185430882d517ae 0x184c66385e30ab2 0x2f5c4308cc310da) (w 0x24b430a861105aa 0x10ac2188435175e 0x8344d787ea8917 0x2c2434685e303b2)) (q (w 0x218430982910916 0x24b42f2861117ae 0x10ac2188435175e 0x83465887ea8917) (w 0x1c1e2f2829103b2 0x1c1c2f1868d09d5 0x2f5c43086130916 0x10d45d7892d0c22))) (q (q (w 0x1be2245c42b0862 0x30e408e84a502f6 0x13a44218103175a 0x80c10281df0366) (w 0x1fac569807515b2 0xafc15d85fb18ae 0x10d4218842b0522 0x17945eb8861105a)) (q (w 0xf9c6538ca9109e 0x10d45d7892d0916 0x1aba245c42b0862 0x149c43489e18d22) (w 0x133c4214b418a0a 0x163425084ab0a76 0xf542d38b41097e 0x2b4c03a8931040a)))) (q (q (q (w 0xaec2fd8c570fd6 0xa446538485057e 0x2f5c4308cc310da 0x179430a861105aa) (w 0x10c421a8baf125a 0x169e1f3848b0856 0x18443468cc70bc5 0x50c5814b418c26)) (q (w 0x10d4218856e9607 0x1d462b456f8992 0x10ac0b38195023a 0x1652618c4350862) (w 0x195c0818c310ade 0xb545eb88611986 0x2c222b7c6150c22 0x21b42d3856f1682))) (q (q (w 0xb545eb88611986 0x2ebc49686150c22 0x122c2158431086a 0xf9c6548ca68917) (w 0x184c308868d0bc6 0x21a22b7cbd710c2 0x3154282850d0d76 0x183c3028ca90af2)) (q (w 0x40c26884a3105a 0x2184661886d0a8a 0x185430882d517ae 0x31ec383856f1086) (w 0x10c421a8baf0916 0xb5649685e50856 0x2eb221accb703e5 0x16ea245c2ff0cde))))) (q (q (q (q (w 0x176a2b7c5bd163a 0x2ec3384435886a 0x1c1e08484d08b4f 0x1962496c05903e5) (w 0x313c4214b1d893a 0x2c725a0c86d0d1a 0xb0458ec60f0c22 0x2f5e16a823f0472)) (q (w 0x31562a281030de5 0x213c14888fb10d9 0xb5440a8bd718af 0x2f5c344843497af) (w 0x10d611f86130c22 0x31a25ebc17111f1 0xcbc2e44ca780f2 0xc3466145c9863a))) (q (q (w 0x184430a841910da 0xc3616a88150522 0x184430a83911985 0xe4616a823f0486) (w 0x213a654c5290b25 0x14ec0b38ca911f6 0x21b41bb88770746 0x21a419a87b70722)) (q (w 0x195c186831d0d7a 0xb5440a8291086a 0x1dea1c8c5ff061b 0x1aea0c6c18d057a) (w 0x205221ac60f0c2a 0xbea32bc2d518ae 0x62c3cd4c5792ca 0x1a2436e836b0746)))) (q (q (q (w 0x184430a884f0cae 0x195e16a88150522 0x1edc07380e10e45 0xe7c18e833505ea) (w 0x23f436e886906d6 0xa4430886150d12 0x82c0f782d5102a 0xc02070c30d040e)) (q (w 0xddc62b83a302ba 0xa440ec80e110da 0x2eb2070c2d5102a 0x2d02103c103148a) (w 0x184407085db0d12 0x31643db40e18c26 0xc74197832d10d2 0xa443078615073e))) (q (q (w 0x1b72105c2d5102a 0xdac1bb886d0d12 0x2002391c6110c2a 0x1c8c32b80e10416) (w 0xc342ff82d5102a 0x82e2558c5c81c3 0x195e29384ab1775 0x1a24436837711ad)) (q (w 0xff442183910bb6 0x2054309861100ba 0xf9c070853b05aa 0x158c521884e8e47) (w 0xb5440a80e10522 0x21b41bb8c5691af 0xb5440a88d71683 0x176c0ec80e10a76)))))) (q (q (q (q (q (w 0xe4434686110c26 0x1c8e218872307fe 0xe4630883910bb9 0x76410689cf1681) (w 0x205430986110722 0x38429d830d05aa 0x276426240e18e46 0xc361b988d2841b)) (q (w 0xc020c6c18d0745 0x5c41d14391899a 0x93c12985aa899b 0xaf40ba877a8e47) (w 0x205414883750746 0x1a2c38e48d785aa 0x241a38ec6110c2a 0x2a3447949d98a76))) (q (q (w 0xccc4694b4183c2 0xa441b588ec98bb 0x271a476c2d5102a 0xa4452149c787da) (w 0x235c1608b1d109e 0xb5440a823f0472 0xfd408889d6847f 0x210c0f089c68583)) (q (w 0x1b5436c868b0a76 0xe8a46bc6110c2a 0x23b446b49d78316 0x8fc2f280e110c2) (w 0x1354081879a91db 0x1a2c29d884307da 0x184430a86d50db2 0x63258ec0e110c2)))) (q (q (q (w 0x20541488b1d06d6 0x63647687eb05aa 0x2212476c601047d 0x2a3417d4b1d821e) (w 0x3844308a8d83c2 0xfb416a881506ea 0x384430871d1086 0x8fc2f288ed0fd6)) (q (w 0x180a476c18d109e 0x2dac3db40e181c2 0xc742e483351002 0x183c2808869073e) (w 0xb5440a83750522 0x8fc0708211042a 0x386476818d109e 0x1e6a0c6c67905d9))) (q (q (w 0xddc14883a302e2 0xb5440a80e110da 0x84603c820481c3 0xddc5a0839118ad) (w 0x174200421583c2 0xb5616c83a4847f 0x27121c8c6910d61 0x6ac17045c98a0e)) (q (w 0x2d061a987b691db 0x90c11c83690771 0x2d041e0423981c2 0x90e070816702fe) (w 0xb6a1b4c0eb1881 0x15c2004b6b8366 0x5a401486f89883 0x47408d841703be))))) (q (q (q (q (w 0x3ec51f80c10602 0x330c3f5836b00f2 0x1794416861512ae 0x184432f84850cb6) (w 0x32f2658c0e10c1e 0x1af635e831d06b6 0x21a465f8801058a 0x63c1a983c0996f)) (q (w 0x90c2c085110f6e 0x10c4215884f093e 0x1052121c48501c2 0x1dec1f68cbd80ea) (w 0x90c38e849d1086 0x218465b84850606 0x197c32d85e51962 0x32de070860f0c22))) (q (q (w 0x1c7420a83ed1085 0x10ac3bd849f00ea 0x15fa38ec4850862 0x288c0b9836b180e) (w 0xb1438e849d109e 0x196c2f28cb71002 0x183c308865f090a 0x301e658886101c2)) (q (w 0x179446b836b1939 0x183c30880e10cb6 0x32c44308c070fd6 0x17fc54587ea91af) (w 0x1844070865b109e 0x5ec5a04c078c1e 0x384618811d0782 0xdac36d81149683)))) (q (q (q (w 0x3341a983bd02b2 0x32de1b58c9e9963 0x200418382391086 0x131c6588bf309d2) (w 0x3340bd87b70a52 0x3ec08d8c31023a 0x1e4242841707aa 0x196c2f287eb0f36)) (q (w 0x184432f849d0ef6 0x17fc60380e10c1e 0x196c40a879b0bf6 0x8e6070860f0c22) (w 0x90e65f83030485 0x21a2603c0d116c9 0x200416286bd110e 0x213c46b886d0486))) (q (q (w 0x38430786110cbe 0xe0451f86e28487 0xa840158a810e2e 0x105c1f88249128e) (w 0x1e456082030402 0x27c12187eb03c2 0x1814218842b093e 0x218432f8485105a)) (q (w 0x1844070865b0bca 0x205446b886d0c1e 0xc0c07d8b408487 0x197c24e877b00ea) (w 0xa86307861101c2 0x78410081ab0b81 0x184c15087eb0c06 0x121420b83d510c2)))))))) (q (q (q (q (q (q (q (w 0x179424e877b00ea 0x183c308865f0cb6 0x12a436542a181c2 0x3442e686710012) (w 0x21a408d82ff0d22 0x166c1ed820b01f6 0x210c1ea83f1105a 0x1c32004c2c507da)) (q (w 0xa641c081b10566 0xea410082ff128e 0x18043f581e1075a 0x2004162800910b2) (w 0x181420a84170542 0x179446b886d105a 0x1d443084850cb6 0x184432f849d0ef6))) (q (q (w 0x742004c0e10c1e 0x2412142998072 0x263cd88150472 0x15e211cc5451995) (w 0x181459487310a0e 0xb342d34243905a 0xf6c15986e50236 0xce461742a1882e)) (q (w 0x2f4338442b81a2 0x1b9406882c90236 0x16a2218c41707b6 0x101c2d3c5ad16e2) (w 0x90c37f82a100de 0x1a4441683f107d6 0x31f2121c59b153a 0xb1c16d42a181a2)))) (q (q (q (w 0x1af65418a808c27 0x20562a486350d95 0x210c2758a671929 0x9b436e86770d16) (w 0xcbc1d283a106d6 0x20b430286110c2a 0x13ac1b448d78f36 0xa4354436987da)) (q (w 0x14ec28288d69507 0x62c2b8857f0b02 0x1ca41ee48d78f36 0x27ec21847298dda) (w 0x1c5c14f8075023a 0xe9453b870d0e12 0x166c4168605158a 0x1a4419786b10c36))) (q (q (w 0x2d061978bfc8863 0x18dc5b8c90b18e1 0xddc50383a3147e 0x19c562882d0c0a) (w 0x133a617c98100de 0x30c61f684a30a9e 0x81264ac6e90e95 0x123a658c1af052e)) (q (w 0xfd41e5448f8e72 0x12743bd473983c6 0x32fe0c58187109e 0x12743bd829d15bd) (w 0x184432f8cbf1993 0x1cc2666c0e10c1e 0x15fc283850d08ca 0x1b94666884f0b02))))) (q (q (q (q (w 0x47c02480b70052 0x2b0403c8417023a 0x196c2f2882d0c0a 0x184432f8cbf090a) (w 0x21b2024c0e10c1e 0x32fc24e871d185e 0x21642ff88610bca 0x197c02487eb0c02)) (q (w 0x183c30880e10cb6 0xf54121840e8c0b 0x1514400884315de 0x1edc282857f0862) (w 0x210a121c5810a22 0x235c345880106d2 0x1edc121886d1662 0x15fc28285110a76))) (q (q (w 0x2164302884f0b02 0x1fac2ff860110c2 0x17942428cbf0092 0x183c308865b0cbe) (w 0x1263cd800901c2 0x122420b84410b01 0x32fc66487ea8487 0x183c308865f0012)) (q (w 0x10d21b4c79b01c2 0xda442785810a0a 0x184432f8485197e 0x1e6c00480e10c1e) (w 0x16021b4c04910d2 0x10c624483d71572 0x1bc03386e30e2d 0x82c4214435853e)))) (q (q (q (w 0x105c20a83d507da 0x121424e877b00ea 0x160428286ba8c0b 0x32fc4308605109e) (w 0x197c2f285ff090a 0x12443483690cb6 0x183c30886150012 0x105a004c79b01c2)) (q (w 0x77c372404980f2 0x40437640e18e1a 0xc9c358436981ee 0x8437c46058d2a) (w 0x184628889668c1f 0x122a30ac3d7081d 0x1c7608180450086 0x7a43bdc7090e05))) (q (q (w 0x1ede30d88d28f37 0x263a3f5c52f17e5 0x764180480181d2 0x210e24e865e905b) (w 0xa5c1498c6b18d9 0x23ec0bc8b9b11ce 0x19942e8484f86fa 0x218623188d290b3)) (q (w 0x151c087889b1041 0xe7c0fc891090d3 0xb060f382c083f3 0x21b6139827b0ba1) (w 0x8020ebc60103ad 0x235e0d9859b1202 0x46a47dcba30af1 0x2232480c0650202)))))) (q (q (q (q (q (w 0xfd4269498f82e2 0x219255cc3690dda 0x212c3d988630b5e 0x2cc62338b488b5f) (w 0x1ac25cdcbd90fdd 0xd545d24ba38c36 0x30be34a86b0974b 0x46a65fcbdd0edd)) (q (w 0x333607e8cc980f2 0x1eea667c3770d99 0x233c5be83610d36 0x8040e0820299a3) (w 0x334e2e683008383 0x181c3068b751025 0xd04118871e99ab 0xd060c585808463))) (q (q (w 0x1c7e19581b905c1 0x2eba5d1c3331745 0x2bfc3cf4cd78abe 0x2bca57fc7890f3a) (w 0x1cb6361872d0c2e 0x19c2568c02115a1 0x1062579c60d0c16 0x1a6452f4cd98656)) (q (w 0x336e34b842294bf 0x178a66ec24d0409 0x6b40cd4cdf8c82 0x273a670c1b3058a) (w 0x338e2fd863d0b3e 0x300a309c3270c25 0xde43864ce586d6 0x1ae42e0436f86de)))) (q (q (q (w 0x33a633486ae99cf 0x233c18e88ed141d 0x18845f948ed8c42 0x33b608684d299d7) (w 0x33be0d6833705c1 0x32b2678c63d1985 0x32b6344859f0c7a 0x33ce1f780690825)) (q (w 0x33b267ac1e10ba9 0x1c9c3804ced87de 0x33e633d85ba99ef 0x289a67dc5fb0b75) (w 0x32b43fe4a278212 0x74267ec7fb100a 0x167c67d4cff8c5e 0x1fec3fe88a719f7))) (q (q (w 0x21ee004887a9a03 0x1e3a122c0090489 0x243b9478f8012 0x24be004892e8ee7) (w 0x253a1a7c009069d 0x244a6494f8012 0xd1e0048346929b 0x240a501c0091405)) (q (w 0x244da49038012 0x460048010936b 0x237a4dbc009136d 0x2415448df8012) (w 0x5e00480168553 0x20a200dc0090035 0x244ff48298012 0x2c7e0048b1e93ff))))) (q (q (q (q (w 0x2c924adc00912b5 0x245974b258012 0x26e600489b8965f 0x2dfa59ac0091669) (w 0x245da4b7f8012 0x232600488c8976b 0x2c4a499c0091265 0x245914b138012)) (q (w 0x30360048c0c9647 0x24f2647c009191d 0x244b7493d8012 0x1f5c65687ce8013) (w 0x1e5a4b7c1a50f9a 0x1a545374d03995a 0x3416008876294df 0x1c6a683c3730e21))) (q (q (w 0x5c3ac471b8dd2 0x306a684c0110036 0x17fc53f4c1b832a 0x34361a8887a9a17) (w 0xeea687c3bf0782 0xa8c157894d10f6 0x5c6824d0f9a1e 0x7143e14d118036)) (q (w 0x1dcc16788c88f87 0xd5459982f505de 0x2ccc59a846c8ee7 0x6c2ce446d86aa) (w 0xcbc35b459d8022 0x344e33482da966b 0x345618f832b0e21 0x1aca68bc3350f45)))) (q (q (q (w 0xc6c1e54d199a26 0x68c178431b9156 0x166c2d643cb834e 0x347618e88729a37) (w 0xdd4052889f0f11 0x348631986d89a3f 0x40c691c1690231 0x349e19183a09a4b)) (q (w 0xefa694c1750ec9 0x18408e4d2b90f6 0xa9c158824480c3 0x34be07e8bc89a5b) (w 0x1eea698c6fd037d 0x2bfc3c54d339a4a 0x34de322865e9a6b 0x4400d80170039))) (q (q (w 0x34ee12d86c29a73 0xb6a69ec69309e5 0x196a69fc32b0372 0x35062ff863d0562) (w 0x7a22cec0170b39 0x31145138d4384e6 0x351605f8762988b 0x27561aa89d5117d)) (q (w 0x75e10c81d70441 0xb6a6a3c27b0c71 0x326c1cf4d4984a2 0x12442c94c9b8d9a) (w 0x18043108cf89a97 0x1c143984cf996fa 0x353e21e840e9a9b 0x1f026a8cb2f0779))))))) (q (q (q (q (q (q (w 0x7144af4b439686 0x355632085da9aa7 0xa9c6abc6470cbd 0x103a6acc9030d72) (w 0x18042de4d5b887e 0x63c1db4d5d8c42 0xd341aa89aa9abf 0x3586178867905ea)) (q (w 0x2e363198b8d0825 0x9126b1c6690d99 0xbbc17a82cf0386 0x1e941ad87f09acb) (w 0x35a613b86cc9acf 0x1db26b5c04318dd 0x6445ee4d6d893a 0x23f41458bb49adf))) (q (q (w 0x35ce2cf8d5c9ae3 0x35d628d852b1a21 0x35de08080670235 0x31f26bcc6330bb9) (w 0x19d42df4d7b87de 0x23d62a388f49afb 0x1872186c36d0619 0x1b941b74c95992a)) (q (w 0xfd41f98c7c86df 0x35fe0f38c7087eb 0x6fa6bcc3e71af1 0x360616e82df0656) (w 0xc5a6c1c485081d 0x18a41224317858a 0x341e1b68d069b0b 0xb826c3c2a311bd)))) (q (q (q (w 0x93c1184d898046 0x36360d18d5c9b17 0x237a670c1b119c1 0x11c42c948df8502) (w 0x19ec4ed4d8f88f2 0x364e02b83fe9b23 0x21ea4f7c48d13dd 0x192c36a4d95960a)) (q (w 0x1ecc3d08a0310f6 0x365e34d835906b6 0x1a6c36a847f145d 0x366e0c489349b33) (w 0x1f1a40eccef1039 0x21ea472c2e111ca 0x96c0e84d9d8c52 0x300c6ce88c284b7))) (q (q (w 0x16ec67f85be9b3f 0x300c6ce865a99ff 0x21226cecb7f0c7a 0x8826d0c7e30bea) (w 0x217210fc21f1192 0x192c3c14c3d987a 0x368e32585da8f07 0x36963fd85f50fb1)) (q (w 0xc1a6b9c1c91ae5 0x1e0a6d3c2d703ee 0x1e0e501835910f6 0x11b2607c073181d) (w 0x59c1de446d8606 0x361e6c383bc9b53 0x2cba534c16714d1 0x24f46d14dab8686))))) (q (q (q (q (w 0x198a6d1c689048a 0x17b44084dad8c4e 0x18f431f8a5c9b5f 0x36ce13f865a9b63) (w 0x36ca2f5c5eb153d 0x5f43d74a9f850e 0x1a7429186c09b67 0x35e60ec8d788a47)) (q (w 0x2e724d4c68f1351 0x14dc35d4b9d8bf6 0x19ec2b745378c5a 0x338416d4db58d76) (w 0x196032811c9b6f 0x257a1b2c31306c9 0xb6a317c62f1a76 0x13f409a495f835a))) (q (q (w 0x292601b8a4889fb 0x195a621c5671885 0xc0c3b9465789d2 0x34ee0d48d8c8ee7) (w 0x318a558c24d1561 0x17bc1d64c638946 0x34063538d00875b 0x3592687c3031a1d)) (q (w 0xf1c1fa4b339666 0x251e0f2894687eb 0x2d6a622c0031889 0x13142dc8bc30016) (w 0xbbc33f86c10d0a 0xd8407582f50a6a 0x30de2f48c369acb 0x1afc361869f1b09)))) (q (q (q (w 0x35721a7c34f1b0b 0x1d408f4d8d8392 0x6c416f4db9830e 0x6140c587809b77) (w 0xd361a689c29b7b 0x59c0c38bdd0ecd 0x270e15680b08ecf 0x36fe5da82810cc1)) (q (w 0x157c414801b1a09 0xddc36848298aca 0x37064818b329a0b 0x2c6c3f285e70fcd) (w 0x17e42f987e49637 0x1fbc2f788649b87 0x371e2fc87ee9b8b 0x2e726e4c6731aa9))) (q (q (w 0x368a5b6c59f16da 0x21926e5cd2d1246 0x212a6e6c85d0bce 0x14bc49948c7918e) (w 0x1ff2499cd3b0c42 0x179c3cb4dcf8bda 0x291c1224dd18f2a 0x179c3e74a479206)) (q (w 0x17b442a4dd38f9a 0x18f44f44dd58be6 0x27a60d281a90fae 0x323a6ebc5f30f29) (w 0x8f43208955195e 0x37662f987cc991f 0x5c00d801107a5 0x377633d86be9bb7)))))) (q (q (q (q (q (w 0x23926efc4090afd 0x6ec0ce48e58366 0x233a6f0c71f05c2 0x378e2fd862116da) (w 0x379628f85310b39 0x238607184af11c1 0x22b25f9c53517e5 0x19043304de78f06)) (q (w 0x37ae03c811e9bd3 0x20be34d882f1141 0x1e02450c31f160d 0x14c45d74ded82da) (w 0x237c1e04def8a3e 0xa0412248df8776 0x37ce03780069be3 0x37d628f85311a71))) (q (q (w 0x14145c34df78a6a 0x167c0e5897a9bf3 0xaf424e8de89bf7 0xcc43884dfd869e) (w 0xcdc3884dff8642 0xf6c46d4e01864a 0xf9246dc1bb1846 0x6043b24e038892)) (q (w 0x3314103418197ba 0x20b40818c650c66 0x204c3bd482d8206 0x19c127839703d2) (w 0x46441a830b04e6 0x233417e82ff1872 0x1fc2662c103058a 0x7dc2e28cc5131e)))) (q (q (q (w 0x12945798708998b 0xc2c0f48c6f0e06 0x9cc011871d049e 0x327c17f8c39106a) (w 0x40c00082c5119a 0x35e66bc88bc8617 0x1d8a702c2391112 0x5fc4464e0781c6)) (q (w 0x379c3d285270ff2 0x1efc62788051752 0x17140fb8cc50616 0x233456e830a998b) (w 0x26da56ec103058a 0x1fc462788050f06 0x1efc039876d131e 0x4640b38add0fb2))) (q (q (w 0x171466283071872 0x9241d24add8206 0x327a662c32b05c2 0x40c7024ce599ca) (w 0x149c6f34e058a8a 0x367a704c7bd0fde 0x1f4c3c547838f06 0x1e226cfcadd0f12)) (q (w 0x37ba705cadd1062 0x36666458de71b32 0x1e14705879f0d12 0x2b7656e87891b3e) (w 0x44417f804b09a9 0x193632685e29b3f 0x30623b3c7670741 0xffc59280151a5a))))) (q (q (q (q (w 0x176c2ef84c50c7e 0x19ec33e869f0d3a 0x37be2ff85270ce6 0x19f434e8b250989) (w 0x5c00d83cc9c17 0x38361f183df086e 0x2c9400d83d10989 0x2c9621b80170022)) (q (w 0x35ea707c18b0741 0x35ee20b841507ae 0x133e1e383c9099d 0x22f4508846715e9) (w 0x19c08e4af589aa 0x237e0c988de9c23 0x104a709c1670239 0x4040324e158876))) (q (q (w 0x38460808e1080cb 0x22f4268827b10f9 0x77c37c4af595ea 0x237e1ad88de9c2f) (w 0x24cc35f81ed1bdd 0xd3e293835b069e 0x243216ac2d50409 0x2fd21e3c3c70792)) (q (w 0xdc458343c9830e 0x237a1b8c3a50742 0x157c69c4933860e 0x14044f187710c4e) (w 0x1eec3d7869b0d12 0x1dfc2ff8dfc9bdf 0x1f5c03c80750fde 0x37f463488189bfb)))) (q (q (q (w 0xd3c4994e198a6a 0x33426487d71c32 0x2b7406b8def0a6a 0x157c592434f989e) (w 0x278c3b888af0c4e 0x1a6c34485011267 0x37bc29a80cd069e 0xd3e6278add01ae)) (q (w 0x214c5d480c91019 0x2b7406b8def069e 0x9cc637434f989e 0x145e22f85169bdf) (w 0x4742bf8c6b008a 0x5cc43f8c63170e 0x21ac41b8c4d01fa 0x313c3538ce50992))) (q (q (w 0xd3e1a78add01b2 0x24ca672c5311a21 0x2b7406685010a4e 0x313c40286890d36) (w 0x5943f84933869e 0x1a6c3df8de70d7e 0xdac49987f902e6 0x313c1a788051806)) (q (w 0xd3c49987f91bf2 0xd3e28f8ce482cb 0x602499c4a309a1 0x1bd406e418182ce) (w 0x284256ec0010dbe 0x1c1a086c6e5021a 0x29045564707894a 0xb6a556cc6b0afe)))))))))) (q (q (q (q (q (w 0x20c43cf4ce58cde 0x24426f3c1650f12 0x234a70cc38703b6 0x1e146cc4e1b8a1e) (w 0x20843c54d998d12 0x5943c482c51b32 0x43c3794d999bce 0x44452d4de78ab2)) (q (w 0x1fd40668a2494b7 0x6cc2d54e1d91ca 0x1fd44d082e09c3f 0x34c06d86ea9343) (w 0x388e1f283c49c43 0x2daa700ce211c01 0xed46ab4e21858a 0x308a712ca030d72))) (q (q (w 0x12b425f4c2381b6 0x7844444e278a3e 0x35c0bf81189c53 0x462716c0fd1c57) (w 0x1ec430b8abd05b2 0x1a6c18e89db1186 0x37d4321865a9c5f 0x37d645786210c02)) (q (w 0xdfc718c1b916c9 0x166c5d982db10da 0x3446fa87b10bce 0x5cc717811901b2) (w 0xb1471687b50a8e 0xaec07e8ba90002 0x37d669787b28f63 0x37d471687b10f45)))) (q (q (q (w 0x78457c47b19752 0x1ec46fa8e2d858a 0x10142bd47b19752 0x185c2cd85a909aa) (w 0x230c2828dd10f2a 0x1e5c34d88ad13b6 0x1ae40de8bae9ba3 0x20d406684c10a3e)) (q (w 0x21ec32280090cee 0x374418e83591406 0x1e1a6e8cb4f0576 0x5b40878dd11c52) (w 0x1ec43cb87810a8e 0x34bc3d047b19752 0x1ec65d487b10f0a 0x2c72613c2c5184d))) (q (q (w 0x1ec44088dd18a8e 0x1ae40de856a8f63 0x178a0dec6d90a3e 0x540d281a91242) (w 0x37d62f9880e8d73 0x38a63d88c8b1805 0x2db631085fb16d9 0x197a717c0cd11c9)) (q (w 0x13aa719c77f092a 0x278a71ac5710992 0x1a6c3c1863d0d72 0x40c61347838d12) (w 0x185624486149c6f 0x836250866b0419 0x1a9c69a80fd1109 0x1f9c4bf87969c73))))) (q (q (q (q (w 0x1ecc087846d02da 0x1e0c5d48e390ffa 0xee271cc5470992 0x337a71dc2bb0606) (w 0xd7c6ee8a470ce6 0x2bfa66fc355117e 0x14142bd8409023a 0x13540ec83e719be)) (q (w 0x20143eb86a71112 0x5b40878b1d10ca 0x38f640288dd0f76 0x2044601836b1761) (w 0x38fe08785471ba2 0x390618181c305d9 0x13025a9cb530b81 0x1ec3c74e4389d6))) (q (q (w 0x1e3e029878e9c8b 0xe4e11982370725 0x261ac887b0011 0x1312723cb5b0989) (w 0x4400b83d101de 0x18b470684370036 0x2fde29a8bf68c5b 0x2df467c869d1c19)) (q (w 0x31ec32181bc99f3 0x140428f83a70762 0x18845a788af1186 0x35c480881c837b) (w 0xc7450182690f3e 0x21ac42987bb0e26 0x201441b87ef0fae 0x18845f984c9037a)))) (q (q (q (w 0x1a0471289ea837b 0x1f2c63d82451b2a 0x230c280851f0692 0x18845a78b05115e) (w 0x20761ea87de8d03 0x2c1633e8617098a 0x6726cac6bf0d86 0x2ffc35d4d779aee)) (q (w 0x38745b5867d0cda 0x1afa5ffc1b30a4e 0x2ffc18e8713160a 0x239629388e5019a) (w 0x236461b89191581 0x1fec3ec86030ffa 0x20c43fc49199b4a 0x131406688ec960b))) (w 0x2ffe23f865e91db 0x13126d2c4911a96 0x355a14cc5c10532 0x355e1a48a03165e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(2,1062977069301235887),(3,1176501089039917271056484411686916),(4,9408979023550479835298),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,515044718053547161499015979150),(36,468418346275381273),(45,9076798002144061571207),(48,144128933447737351),(50,391835709717291015),(64,563005483926134801),(65,68010194790009567702106260),(69,544759511306622050728527675525),(74,436884902144081949),(76,68723033743380),(80,8302034751047723122833),(81,32988905840665),(82,4362567705),(96,4161183769),(100,4362510361),(112,2150098843603384418182525842767876),(134,14647138180723541950468),(138,56826191981866680032894997),(151,1062977069368484009),(152,1148545462288638128),(153,292768064666312729),(160,562979093835128857),(161,1842030525603495980),(162,139104060408019),(163,609136020754362200886062203014),(165,1139536614571647157),(168,66498963579883003948712076),(177,1139516820744904864),(178,1139537711398051865),(192,68010268698519272482381848),(198,1112492474403037348),(205,172881056695185275556332245608118544809988),(206,2150098844208105591415719610859524),(207,3837386693622905561120),(208,216060880781411),(222,5132016664599362223877988947853399),(223,10773348923201055662084),(224,722988418703555085364703068164),(232,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,455616342612931225477283119236),(244,10847144907794660253702),(249,95668787273862),(250,126455515504774),(252,2398355985748044619813),(259,47833453936665),(261,139103322169540),(262,8117233982358436864036),(264,468400752277356569),(266,4685941425714160476201),(271,70124818818631641123307656),(280,307041168638452088749129302044),(284,572010484829044761),(287,126457663250599),(289,468427692728123400),(290,102266259734690),(298,118761350340756),(300,1067459227310989472),(301,851279296895164548),(311,9076798003793396162710),(316,3355828239),(330,4362461201),(332,4787215711312213245700121644335272),(333,292766964148019217),(336,17614096554156082120614521895129235460),(340,869296994543485073),(345,1787965337627713540),(352,57181517570055),(362,257511175171498902040569094152),(369,499956190131241010),(389,3763527633344072458260),(390,262470492037476332793661743148),(395,69823350874134),(396,9408852908468806017232),(397,110621361542676137166618694),(416,436899746759057433),(417,139103590383803),(419,869298643609600157),(422,9335079424828760301736),(423,1139532215585505332),(431,139102986346669),(433,463926291520200745),(434,7084410015749225414812),(435,77078282130749907755303060),(436,15089828501747556081668),(439,262463238002884740209226858500),(440,122106193731489567527477280),(456,69827377856572),(457,17047216301),(468,56629010014249),(470,56628070391816),(481,80273342496835),(482,1139534415280095428),(483,69825498636355),(484,35735805804561),(485,101167217795220),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(494,1459221259950268420),(498,125358017388676),(506,262474421489161483201370275844),(507,12027736550504854511622),(511,117661570228358),(512,126457663250566),(513,126458200121478),(524,69823350931504),(527,9408852908469007302810),(529,15053020595190753755202),(531,923326993851793540),(533,170158797820664997566385332210921254330372),(534,932334193106534532),(536,3837377684776531107872),(537,986377388634980484),(538,1338760365869130634451910846971913),(539,119860593524899),(545,490949539357368390),(547,139653278580841),(552,139101979844796),(564,38387453479846891496267846),(566,1148557006153883817),(567,123709823836308),(581,391851653038546966),(583,262472305868950137102397882384),(596,1801492083522560018),(601,69823657410009289765077124),(602,9224371956933029240979),(614,35738289045529),(615,6308945987),(623,999917878962077846),(626,8523259929),(638,122608030015634),(639,544759511306770669516230901905),(640,140204713017569),(651,1382790497486574181116957251121854086912196612),(657,1139540462795194525),(667,1139548160047816861),(695,71335183677961894102401192),(718,981897982156013608),(722,69823350874141),(723,722988418740655753939327975428),(727,69519912916717590018785308),(740,21104030009139818081447655068085469228),(750,1071984270166769830),(752,60480052568105),(757,486445391383175204),(770,68726724976693),(775,19949194611137382822518790),(776,563003286043729945),(777,68723436593188),(778,468429893093924934),(782,1639370194458083372),(783,1639378441399271468),(790,626469297182814283415147675804),(791,9335097462319832858797),(792,1135037413527748780),(796,1648378493358686254),(797,1648386740299874350),(806,74357461319989076585472166),(807,1144045712428351662),(811,139103322169477),(832,9408979014204630958176),(850,9076816018191838306482),(852,19949194611138482535448580),(853,1148541614803345562),(860,9076870067984973611171),(862,314468808874110320605791567888),(867,35735805804552),(876,140203706269886),(877,125355601207437),(879,1751936540138848260),(880,8523137049),(881,1769950938648330244),(882,1787965337157812228),(883,869298093920936096),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,109413085282471),(888,8191327264457945694343),(889,69825297129494),(891,3252501),(892,19949194611137382822494212),(893,3350805),(895,3252517),(898,3252519),(899,6308945939),(900,1769972931565568044),(901,14352044320389790793794),(902,1783483730447679532),(903,14499618272979467206722),(904,1819512527466643500),(905,139104060448956),(908,495453140528119846),(909,262462633392378466706752110620),(910,47830433603591),(911,454899300049461268),(912,3350845),(913,468429893160902701),(914,3252549),(915,3318085),(916,30225949706249592599789572),(917,3252551),(918,626464157735272228321751769156),(919,14942340130748496445506),(920,14610298737421724516418),(921,1787978535861379090),(922,3285359),(923,562985691106394148),(924,463926292795170823),(925,80273342496875),(926,1026900988382969956),(927,864771401797632064),(928,262472305979671133941301526556),(929,9335043399330074755220),(931,1134987379439861884),(932,1143994578694602878),(939,963850593599782998),(940,1035908187637710950),(943,80273342496792),(944,1008886589873487968),(945,810728206269186100),(947,4564091872695744309953853405757465),(948,657604719426961424),(952,1148557009711014095),(953,9408978994412616229012),(957,1328620168083259436),(961,1148557008704291009),(966,60480052543558),(967,4422080338314966267830386014953607),(973,262474118076930293647676858374),(981,140204712960188),(984,631425893080109670251912233013),(987,20771398479259925572409339057071931438),(993,1044961022799356073),(995,3984965149811403989012),(1001,5839003701),(1007,3984965149812410720297),(1013,1139540463197888669),(1018,3837377668281373466665),(1024,1031445275443699845),(1028,129757942775889),(1034,572024229798355023),(1038,7268503610982702424105),(1040,5839003698),(1041,562985691710398496),(1042,1071984270032773325),(1044,9408852910117267865652),(1046,8560329651539981877273),(1047,140204712886445),(1048,8523538485),(1050,4026966036),(1052,69823350931488),(1057,1071986468787191953),(1063,2576128492272010149849650237489193),(1068,554003234286264358),(1072,2251609936497483573855380341899308),(1076,6510272577),(1078,468430992672546863),(1080,62871706577752443885592712),(1081,4362567709),(1082,56631157776466),(1083,69827377741886),(1084,8523849822),(1085,1148524020670759074),(1086,69825297276990),(1087,53332152991769),(1088,9408812373322977894598),(1089,468430990793293846),(1090,56631157776406),(1091,8523849825),(1092,51682885287958),(1093,1031430430090764457),(1094,47830903496724),(1095,17282012711237326575327518455906025508),(1096,77078245444448234654613678),(1097,140203706269907),(1098,102265387180181),(1099,8254898198),(1100,69825297104918),(1101,51682885394454),(1102,4161183766),(1103,5838979125),(1104,122105418783588687511167017),(1105,9408852906269715611798),(1106,712771),(1107,1067452076055625780),(1108,139104798736604),(1109,495453140528439366),(1110,140204712886460),(1111,140204712960220),(1112,8117432152838212714560),(1113,8117324066447155822632),(1114,13540387581146570522690),(1115,1148557007965921461),(1116,8117382613242311344152),(1117,1139538264443338948),(1118,572017632124526614),(1119,1139548159443738805),(1120,833265441161150488),(1121,140204713017532),(1122,69827176415297),(1123,1035953273654026336),(1124,869296994543542434),(1125,869298094323605664),(1126,3557064724),(1127,139103590645948),(1128,139104060145843),(1129,262470492037476332793191841836),(1130,103366442524819),(1131,32040371606481295229919270),(1132,1035926876180766772),(1133,468429890140667909),(1134,16980025501),(1135,76472860116356497841340573),(1136,139102717714579),(1137,7563957791726800871560),(1138,9335065868394574553129),(1139,69825498669118),(1140,9335065933273479381197),(1141,140204712927420),(1142,9335083946572074483765),(1143,572008835561537558),(1144,563017030140600349),(1145,69823350849574),(1146,53332488675393),(1147,274854729019115366590001463342),(1148,69823350833184),(1149,8781713125361339580508),(1150,1148557009711120606),(1151,9664012297),(1152,391835709247488007),(1153,1139514621721690274),(1154,115461875015701),(1155,69827377741889),(1156,4026966052),(1157,563007134804353069),(1158,572010484829143110),(1159,1062977069435707568),(1160,4161183782),(1161,62871706505693199774892168),(1162,3837377660034230853670),(1163,69823350874150),(1164,569521333484613552751226814489),(1165,69827377725500),(1166,1139548160517480621),(1167,55529833930793),(1168,122609909424262),(1169,8781695134059420057773),(1170,130857454665901),(1171,1148555905367113890),(1172,1071984268556165296),(1173,83015275585544),(1174,95668787273879),(1175,9298230997419579277484),(1176,454902049835130905),(1177,51683154124822),(1178,184665178586136593),(1179,8191327264457340993574),(1180,563017029805252677),(1181,756690501184462857),(1182,1040433780048076967),(1183,62871263824369476659413128),(1184,130300517498972),(1185,1044961022798503973),(1186,9408947487359112798355),(1187,57181517258799),(1188,554002134774620228),(1189,468412848717242393),(1190,869298644079460514),(1191,851279847053607069),(1192,1139538264443338916),(1193,92370050818182),(1194,1040432680737775752),(1195,1148547662855143593),(1196,71333560125763489279221905),(1197,9408947485158948569250),(1198,92368640614409),(1199,270245118056177705),(1200,4161060889),(1201,864776896871931929),(1202,69825297104947),(1203,436900847075696665),(1204,122602056810528),(1205,7895855029175781105673),(1206,17593863831559),(1207,89618654216292),(1208,12818104342),(1209,17593863929861),(1210,3557081110),(1211,118761349423125),(1212,47833453740054),(1213,1044961022799282309),(1214,47833453846550),(1215,22542136057878),(1216,2147688456),(1217,238708374114467845),(1218,454892702174330888),(1219,62870636653085369849487502),(1220,68725651243059),(1221,563000534983155732),(1222,7674624745369370738828),(1223,47833118089236),(1224,8117513256110117003314),(1225,454892702174330905),(1226,9371909852130196578344),(1227,4362510374),(1228,1108009218291196054),(1229,292766963879641105),(1230,53332488675360),(1231,1044961022799618212),(1232,544758903117204174813905887268),(1233,118761685811348),(1234,562985690770677785),(1235,88515048620092),(1236,137997232824385),(1237,9408979023552426016954),(1238,130857454641328),(1239,468400752277372953),(1240,69825901289497),(1241,4058752127208035762198),(1242,58337681387915715420618897),(1243,77076142290422957662797969),(1244,9408708773487171616928),(1245,631419243840446821342454792354),(1246,74357239914028594649227462),(1247,869298644079460476),(1248,869295895300382880),(1249,7674633752568625479816),(1250,314470321470415540720478142508),(1251,468430992404308006),(1252,8523849815),(1253,1013427577928990736),(1254,1013428677844263072),(1255,9408911461862038323398),(1256,9076870067985173766183),(1257,1144052852139483223),(1258,9335043399330276221076),(1259,436884902143983641),(1260,122604070346817),(1261,139105000005820),(1262,9408911461310067622054),(1263,1022420481855627428),(1264,69827377856604),(1265,140204511650014),(1266,1022418282630906004),(1267,8781690634858913120422),(1268,127558852305022),(1269,8707800057628622971040),(1270,1040457422433992870),(1271,468427692124217361),(1272,869295893890195517),(1273,495453140528324646),(1274,130855843790957),(1275,60480052568102),(1276,66497856797758229383905413),(1277,56631627014151),(1278,56631627538470),(1279,9408947493955041632418),(1280,1139534415280095380),(1281,1139516821281816738),(1282,9076870068535266418886),(1283,69827377872958),(1284,69827377684545),(1285,9408947485158747242658),(1286,1148553159808868374),(1287,9335115476717939490980),(1288,14647138180723541983236),(1289,810733703222796349),(1290,1013431976714764495),(1291,1148541614803321039),(1292,125356406022196),(1293,138553766936681),(1294,8389140509),(1295,71939646596776409890603142),(1296,139104060145821),(1297,4161159193),(1298,120960373129285),(1299,5838979091),(1300,7047444454062500708488),(1301,4612172464368527310884),(1302,2150190453584585897409895756611588),(1303,1148557009710989502),(1304,12012994585),(1305,76472970796818191319736488),(1306,9261373529272213880982),(1307,144131132672245765),(1308,125358822563987),(1309,53332488708128),(1310,8523595801),(1311,4160954387),(1312,572010485097168925),(1313,6510092336),(1314,5570543638),(1315,9335043392732535292066),(1316,108313439338637),(1317,125358017388709),(1318,130307430326437),(1319,468430992672604201),(1320,8523726945),(1321,15053034108739421585474),(1322,14942159953224739758086),(1323,981897982156210240),(1324,8523227183),(1325,47832111587335),(1326,1144034165945630846),(1327,8523595835),(1328,22542136057863),(1329,76775201828339497806086180),(1330,16912310332),(1331,120960776290325),(1332,869298093987192865),(1333,68916889231285583149793437),(1334,8389484636),(1335,68726054076475),(1336,68725651243067),(1337,68725651234845),(1338,9408965508355497582782),(1339,69827176046639),(1340,69825296998447),(1341,9334917291942566199453),(1342,37480722203628425615786028),(1343,1148545463832068262),(1344,32038895664264827462058000),(1345,20856405592772658254225414),(1346,1639378441399271473),(1347,2751725593),(1348,58830852235300),(1349,6509895705),(1350,468430990793490473),(1351,3288719382),(1352,27491079413798),(1353,563000535318634528),(1354,68725651284027),(1355,563007134804615245),(1356,53332622934041),(1357,468430992672219143),(1358,563007134804754509),(1359,129757942767783),(1360,468430992672809039),(1361,869298644079050780),(1362,12818202662),(1363,1148545463832150192),(1364,486445941273698372),(1365,468396903785332761),(1366,980486898419940586668159139869),(1367,468429892825489444),(1368,4575283464424686755886),(1369,8523702366),(1370,69825297104955),(1371,69825297129531),(1372,1012666085185398941849200246788),(1373,140203236507838),(1374,59380540940324),(1375,120960709066900),(1376,468418346409599001),(1377,563017030409003053),(1378,572025876515348512),(1379,4021858637960634998792),(1380,108312969494662),(1381,68723839295520),(1382,468427692124086289),(1383,468430988847120392),(1384,468396903785209861),(1385,1026940575633997924),(1386,110016861820443818581393452),(1387,1148555359436914878),(1388,3837377657284981891077),(1389,4362485785),(1390,1033125766064871882756),(1391,4362469408),(1392,69827377766462),(1393,9297974246605583335548),(1394,81915763957782),(1395,2147688468),(1396,9999482905),(1397,53332622827552),(1398,544759510679549845812714504325),(1399,990910128676315293),(1400,972895727079120967),(1401,7181320242),(1402,38387158331941711203450884),(1403,69826370846779),(1404,3355754521),(1405,314468809833471633322033012780),(1406,140204712624301),(1407,869264005636980760),(1408,269902968788186869195566759980),(1409,33551602663459632861003820),(1410,1008905281101103191),(1411,14905446628855839596585),(1412,981902380337037398),(1413,9408947493957323702462),(1414,4362387481),(1415,1108007568553853078),(1416,21103644601263457654040081686669410348),(1417,76473265944715673285705885),(1418,468429891281420293),(1419,999917878961684551),(1420,1026939476390346884),(1421,126459139391593),(1422,6912983127),(1423,9335178503470605254818),(1424,9076798002144061571218),(1425,981897982156251301),(1426,8412706209390170570900),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,77078245480477032680317118),(1430,563003286043754525),(1431,106115355779234),(1432,572025878461669447),(1433,6936804533563708219540),(1434,563009333223759925),(1435,1130504673687797908),(1436,9076798001593969721415),(1437,9076798001593969074199),(1438,99515802632220),(1439,869298094524858513),(1440,572025876515299353),(1441,828761848177754140),(1442,896315842521899142),(1443,68726725247067),(1444,69827377872990),(1445,66498484090639526938181777),(1446,1148555360443285679),(1447,17114833101),(1448,68916557090809215412502669),(1449,584376917884796147473245946020),(1450,436893149622231072),(1451,468427692862636064),(1452,9076798002144061571143),(1453,130307430326404),(1454,468430992874135631),(1455,6510207008),(1456,3837386691975785865248),(1457,56629211316271),(1458,17614360195764927892965315670062546948),(1459,468430992672694351),(1460,1765480330611507246),(1461,454896551270432809),(1462,9335092958717722132648),(1463,9408902454662783434928),(1464,170158797841034064484128716721079984373764),(1465,68725651431484),(1466,563017030878896181),(1467,119859250946199),(1468,53332622385169),(1469,122604070322238),(1470,139105000005852),(1471,1148544911525945506),(1472,4612235513113438953532),(1473,139102986404013),(1474,119687567256963715040862274),(1475,53332488675353),(1476,15436415081),(1477,1049447026616762533),(1478,609136625549358380341975875592),(1479,68915560935102388437680260),(1480,109413085077638),(1481,120960977502356),(1482,53332488675408),(1483,1044961022799421613),(1484,53332153073696),(1485,9371702642014968676377),(1486,129757876101284),(1487,1108004270018969750),(1488,815243901531111464),(1489,563017030409134125),(1490,1139514621720789020),(1491,140204712624285),(1492,140204712665245),(1493,2150168177918503742550628370685956),(1494,47834259308569),(1495,119860593524760),(1496,51682885484566),(1497,51682885484569),(1498,9335178522162974015650),(1499,9224480049372071608498),(1500,74357129233564152391417990),(1501,120960776290437),(1502,7268863942938726662278),(1503,238708374383042582),(1504,436884899660742676),(1505,66498668558093459783843974),(1506,140202632265903),(1507,53332622934045),(1508,29139004497942),(1509,8560050449808729710601),(1510,563017029805056045),(1511,29139205857305),(1512,6510329873),(1513,563000534513369133),(1514,1013430876934611104),(1515,69823350833177),(1516,69824827367449),(1517,292749920375586836),(1518,1013431976714305681),(1519,1148548761964372158),(1520,140202833731774),(1521,68723839320093),(1522,139104127328388),(1523,1139548160517439645),(1524,12818202649),(1525,103912372183072),(1526,38487470710792),(1527,122601385639958),(1528,8523368657784919343254),(1529,139104060186781),(1530,17593863946257),(1531,139104999710877),(1532,47830903496712),(1533,9335083946570597965972),(1534,69823350931481),(1535,1062972121566273712),(1536,1148557008301646014),(1537,140204712976574),(1538,125358017388679),(1539,144296838723706290206013813650359027146756),(1540,140200484135007),(1541,9261373532570748764310),(1542,77078319204407881946759340),(1543,184663529318678545),(1544,138003474841748),(1545,139104060407987),(1546,1013430876934627488),(1547,53332622835737),(1548,1139538264174731440),(1549,1013431976446140561),(1550,139103322169492),(1551,55528894308372),(1552,1783494729120989230),(1553,454892702778236933),(1554,3837386660635610390535),(1555,56628405936150),(1556,454892702778335252),(1557,47833453633555),(1558,56630687506451),(1559,68726724984891),(1560,69825901322327),(1561,128106796458149),(1562,495453140528414807),(1563,60480052568151),(1564,47830433693704),(1565,423386199231766547),(1566,1144039660952993897),(1567,56630687973398),(1568,126457663250575),(1569,1148538315932745878),(1570,1324114371378741267),(1571,51682885287961),(1572,68725986533393),(1573,8412706204991989383300),(1574,139652338819167),(1575,1040471),(1576,1026939474309972100),(1577,76170222544800060187263008),(1578,572010484829003801),(1579,69825297104934),(1580,9335178530961348853917),(1581,9408852905719624155286),(1582,20771337592410081520240230993746149422),(1583,999917878961578119),(1584,69826371084375),(1585,6107619353),(1586,69826370846742),(1587,2576128491667288936085707345477676),(1588,47833118089224),(1589,53332622811168),(1590,2150175605558518084890695901233196),(1591,252559716987521837668862312452),(1592,262463237744553761983627837444),(1593,1652857348336697348),(1594,53330676531260),(1595,69825498456124),(1596,72240992499850645983035528),(1597,1008926177124515936),(1598,262470492037476332790507159556),(1599,14905446628855973748768),(1600,468427693399597124),(1601,563003286044024861),(1602,7121298999746992775313),(1603,56631627538473),(1604,495453140527923222),(1605,12818505781),(1606,69825901010991),(1607,574474001590633498625774551209),(1608,549710667369995814319500083332),(1609,69824827506767),(1610,32947139744644019507281964),(1611,8560329705974398263431),(1612,119687567288493311217205314),(1613,906210496653136089734894305340),(1614,56629009915929),(1615,47832916992025),(1616,51682885648409),(1617,2576175541549621358745259415650348),(1618,9076870067985174806567),(1619,47833118220313),(1620,1013431975908999325),(1621,9999654948),(1622,140203236565158),(1623,117661570228361),(1624,3837377666631099293704),(1625,3837377660034230853640),(1626,13745371881480),(1627,105009199357977),(1628,463922444504473625),(1629,572018181947047958),(1630,468418346409467921),(1631,68010268698589099993858064),(1632,8302025743848535761041),(1633,1148555359906750654),(1634,292763115857379348),(1635,11208220697),(1636,22541666271252),(1637,51682885550105),(1638,47831507476500),(1639,69827176546369),(1640,9335083946570127753244),(1641,499956188252192790),(1642,105561505751093),(1643,9408852910117402279960),(1644,571992890361118765),(1645,123315119627687931564097602),(1646,4021858607171692167176),(1647,626467483461944375207238353058),(1648,2576128482901506729126833940480006),(1649,140203236565190),(1650,45633759518756),(1651,76473007717346079250292900),(1652,68726725247027),(1653,1139536614571647133),(1654,5839142919),(1655,238715522013962260),(1656,140204511649982),(1657,468422194566078471),(1658,495453140528185385),(1659,2662693),(1660,1139536614571753641),(1661,129757876101316),(1662,6641575533349660557364),(1663,626467786025566774630070681732),(1664,9334935305786890158132),(1665,1148543810201763864),(1666,69826371108929),(1667,1819512527936544812),(1668,1035947774888738918),(1669,1148544911861424294),(1670,9408708777335999340706),(1671,9408708771837098868896),(1672,981897982156111924),(1673,67623992074276),(1674,14905446628856040955950),(1675,6198808639032118452264),(1676,563000534983155748),(1677,468430992873914404),(1678,12684107805),(1679,98961885503548),(1680,140202632265839),(1681,15944596504596),(1682,47830702170132),(1683,562985691710447648),(1684,79169199546392),(1685,77076142272404161777909920),(1686,102266461036706),(1687,47832312815641),(1688,14315123785353289572356),(1689,9371648620261393244180),(1690,567521727064997912),(1691,1148547661311639727),(1692,981897982155915292),(1693,139103590228131),(1694,4612109407376003186714),(1695,454899300049502253),(1696,1148547662855119017),(1697,10847144917140509089798),(1698,6641507992001781465140),(1699,1648378493358686271),(1700,490925348289396781),(1701,1013431976714690720),(1702,10884056434532395089986),(1703,468425493705179204),(1704,7121298999747663904928),(1705,9335097462319832473769),(1706,9076843046387410395302),(1707,76473265890690621108625570),(1708,626464460704714011062895452322),(1709,490949539155984452),(1710,1139536614974103716),(1711,58337681405931764137042065),(1712,77078356052834191414689940),(1713,69826370846771),(1714,139100570427549),(1715,9334903780586948034588),(1716,572024227046481959),(1717,252559716987521837668862337028),(1718,1013424827203485712),(1719,1013431976714281105),(1720,631425893818114609917518667938),(1721,1139537714687156393),(1722,9335065932723052249140),(1723,17614035677211874039828804270886649860),(1724,574473998380395573308752715798),(1725,144297005587169337887797071298041693143044),(1726,1112516666678870180),(1727,2150190453584585906418744278794244),(1728,722987208486467894123423760388),(1729,114905944997956),(1730,1139531664621682850),(1731,626464157919780223450088751264),(1732,270245116042616837),(1733,307041168638452088749129244700),(1734,1139536614974202025),(1735,1013430876330582176),(1736,139103590703292),(1737,117661570228367),(1738,626464157735123585344591011881),(1739,77078356160925530810269724),(1740,139103724535895),(1741,436871705521209361),(1742,9408979015856448610466),(1743,51682885386247),(1744,1026943871617933408),(1745,631419546256495266526410383522),(1746,8707876633667238756512),(1747,12415574057),(1748,869299194305052705),(1749,9335083931727190958242),(1750,1139538263033880752),(1751,126456722956352),(1752,1076487319165960318),(1753,8264843959344669401113),(1754,626468995062080377694524375208),(1755,21103644531929747772438322035992707078),(1756,35735805788177),(1757,238718270792957957),(1758,85768417058849),(1759,626473226523823468581911781538),(1760,76471347307691621823561876),(1761,15302197353),(1762,1144040760464621673),(1763,139649252049001),(1764,9261310487124505911462),(1765,42373970153603864579779157329649672354),(1766,1144040764491153513),(1767,126455917649972),(1768,6913007703),(1769,126459139350633),(1770,15436906601),(1771,15301681176),(1772,15302156393),(1773,124809201172684),(1774,139103456428220),(1775,436900845666435081),(1776,2150185501824687082370019671310342),(1777,9335092958719802507432),(1778,1139532215585407016),(1779,8523538497),(1780,1044962121103048879),(1781,22542136057876),(1782,85768416796696),(1783,252559717614711136174987067396),(1784,860289795288826018),(1785,9637896921415002284526246598113566726),(1786,125357211328576),(1787,139103053660188),(1788,121502545141785),(1789,1044962122512277637),(1790,5152358506811170798557943061225481),(1791,14905446628856040898589),(1792,262463237855265752723526688774),(1793,125358352932996),(1794,8560329651540653170713),(1795,6641535013599545688116),(1796,76473081499803379418775592),(1797,76473819383091972640702612),(1798,125908712800453),(1799,436884902144081945),(1800,47830903496711),(1801,88512363937800),(1802,468418896635412488),(1803,163423802734133856290178482180),(1804,69822545518633),(1805,17614238568165740544017971682778382365),(1807,3984965149814423986217),(1808,55529364168745),(1809,76472970819351584364396676),(1811,139102919524548),(1812,77078356025764758585606197),(1813,436878302859436054),(1814,56628405936153),(1815,76472675329111253364154409),(1816,1182079708640136682583808553542768724264763396),(1817,76775571258671361665515536),(1818,14563418199),(1819,463918593932075033),(1820,631425891714645284830942068788),(1821,869299194305093801),(1822,628950011636074524281613770804),(1823,9408978993857222598720),(1824,7121289988699581685929),(1825,1008927277173063828),(1826,4422080338314117699586947598655623),(1827,8744783632613741068420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733369,get4 s2733369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36fa70ec55f13c5 0x190c34486d90c06 0x124429387710aca 0x104c03c879e9b7f) (w 0x21941f688ed07aa 0x2e2445788050fde 0x149c5be867d1bc6 0x14ec0878bb09c4b)) (q (w 0x212c60189e306d6 0x1f8c424869b190e 0x212c1f684149807 0x196c32f85fb090a) (w 0x7343e582450c8e 0x31ec3c9807916a6 0x19ec33f869d0a62 0x36ac1a188cf0bf2))) (q (q (w 0x18843e5835513b6 0x39260b38ae48687 0x19f43a18b8b0989 0x28943964e4b917e) (w 0x1cb645f867d06aa 0x4b400680e51c8d 0x2ebc512c4ad083e 0x1a6c5a785011b7e)) (q (w 0xc243cf8785069a 0x1672723c52711ba 0x2d3c2808dbf144a 0x23743de87ef0d36) (w 0x29346b04a258a4e 0x2c94256855f098a 0x1a6c29383cb1b7e 0x34e2526c501169e)))) (q (q (q (w 0x4b43558a5717b6 0x1a6c29388dd1b7e 0x2f6c3d046ab969e 0x33407286ab0f82) (w 0xc241a688dd149a 0x1eec0be897e8d57 0xd3451286ab1032 0xd3646e81030612)) (q (w 0x16b2355c3091499 0x28962fb81b507b6 0x19645c5830905e1 0x131470684910c8e) (w 0x33408f4a4d8cfa 0x5f403c8a4d1717 0x22cc3eb879f148e 0xd7c3538cd11162))) (q (q (w 0x188460988af0b42 0x2df446783550d3a 0x14ec58e4a4d8a4e 0x191443d884b0db2) (w 0x8cc3e584c90f06 0x304c58288529827 0x34e65018d849827 0x1d82609c7cb1826)) (q (w 0x3b463d84951c8a 0x1a740cc862701ca 0x22fc46586c313aa 0x304c46e83550606) (w 0xaec3e58d390466 0x358662788529827 0x4626c2c5f31091 0x29a60818c9f14d2))))) (q (q (q (q (w 0x1e4a6dfc7d30ff1 0x20343fc82c515b6 0x12845f788929c8b 0x132408c80cd1c86) (w 0x1ebc322817d0206 0x20bc72288dd148e 0x390e40687930f96 0x5f43fc80d71119)) (q (w 0x9243884e45901a 0xe7433682cb111e 0x37fc1ba8adb18c6 0x5f4426881f04d2) (w 0x11cc4f1439d88ba 0x83c55e86611096 0x185c17981ab0426 0x370458f88c3059e))) (q (q (w 0x1c7452a839d1206 0x207c08c80cd023a 0x1f2c081817d0d36 0x14c463d420f8c86) (w 0x370667c839d8a3e 0x354c69680050489 0x1804310867b0d3e 0x354e0bd8bf4800b)) (q (w 0xb840dc88db1aed 0xd5418182ec9aef 0x1b62726c1a3034e 0xc541228645196e) (w 0x393e256855f083e 0x2192728c07518d1 0x1eec26a8dfd07da 0x30dc4324dfd98d2)))) (q (q (q (w 0x306432f85ff0c66 0x340728c4a9ca7 0x4b6256841f025a 0x33420fc98f0ebd) (w 0x4459280170036 0x23745a7812d14ae 0x149c1af8a47047a 0x166c63782fe825b)) (q (w 0x13141ea85a90cda 0x33406a80cf0e3a 0x185c0818119023a 0x7dc34e84ad0d76) (w 0x1eec41b82690a4e 0x2c9642e844711ba 0x297431384971ca5 0x1eec3cf817d164a))) (q (q (w 0x2374096885d1032 0x149c1af8a47054e 0x59c0bd8cbe825b 0x159464586d8964b) (w 0x312e3c4879f0c86 0xdac65fc3ed040d 0x159434486d91022 0x394e40c87710c86)) (q (w 0x5342018c050989 0x2ed414483650906 0x19dc34486d91a96 0x1dc4321882f0aca) (w 0x1094293869b115a 0x34bc6fe43658922 0x1dfa3b8c53b01fa 0x31a43dd80751ade)))))) (q (q (q (q (q (w 0xd9440287711a5e 0xd9629384c91ca6 0x1a6c32185651121 0x1dc611d82410fae) (w 0x100a1b2cc4b06ca 0x65c14484830f1e 0x10942b286d91a96 0x291c3238491085e)) (q (w 0x13c4508478f86be 0x1d5438783691572 0xf5c31d87530eba 0x16a461688ab07b6) (w 0x1e7c432859b07da 0x1e3c42e886b106e 0x198430b85e50bfe 0x9a415386470cbe))) (q (q (w 0x124422e84c9148e 0xd9446e877106be 0x2eec71143658a4e 0x1467c44f18a4e) (w 0x40c245400596fa 0x1e3e60489b28ee3 0x22460f083ed0ee1 0xd6c16e80d70f75)) (q (w 0x39244ea4ab9863a 0x2756402830302c6 0x361c06b81930f75 0x2fbc5174bb594d2) (w 0x33426286770942 0x40c64f883506d6 0x26cc1b58d208cef 0x3ba517c103040e)))) (q (q (q (w 0x244564bef817e 0x189c33e84f0980b 0x197a67cc7130d7e 0x5141e24d878c9e) (w 0x5162938e0d0c5a 0x5c316c43707a1 0x2384400867d0a6e 0x149c7068145078a)) (q (w 0xf1629d84d4828b 0x14de410866f187d 0x36446d4801821e 0x37f61af8a4691c3) (w 0xf1608183c5145d 0x169a46bc1e111ad 0x38d43d84a2f87aa 0x1e0c1ca87e30f63))) (q (q (w 0x1ec44254e238992 0x394e2648783072a 0x21d413b8aa11841 0xa43728c3713fa) (w 0x2dac170866f0172 0x16ac30b88c3063a 0x166c0d9873906c6 0x212248fc6c5123e)) (q (w 0x388c729891f0f62 0x13243c18b89072a 0x1e0c71c8c028f07 0x30223c1c6c5072a) (w 0x1e0c71f491f86d6 0x1e0e60188691806 0x221443a82f910f9 0x13243f78995138e))))) (q (q (q (q (w 0x6cc54488d69807 0x302460187e29813 0x313c3f74c038bce 0x83429a87ba9813) (w 0x43c1c284d11c02 0x2a244528c4f113e 0x6cc60f8b6b019a 0x31346cf8c090bea)) (q (w 0x212a106c2c50992 0xb5c601820d1b32 0x313c42e420d8f06 0x8363c1820d1513) (w 0xcb43dd85351b29 0x307c5b580cd063a 0x300e16287ef187a 0x213a604c72f160d))) (q (q (w 0x151455b85451566 0x13246268e3c909f 0x1e0c6278c219032 0x2e1c6f64c3d841a) (w 0x5a408e4d958afa 0x1e4729c1031c7b 0x30f43c18d609cab 0x31fe6ff8c7e987b)) (q (w 0x143e244850f0b01 0xdcc72bc2930745 0x213c4024e5998fe 0x243272dc7d90fe6) (w 0x16c42d584050cd6 0x37fc1d28ab10492 0xd7c523826911a6 0x15f424385050e5e)))) (q (q (q (w 0x614520850f0afe 0x1fbc4ca87a3156e 0x1a9c3ee87bd0fd2 0x31fa558c5f30992) (w 0x1cbc1af8a4704d2 0x15f424385050a12 0x1f5c43580010afe 0x1eec62681850a1e)) (q (w 0x213c46e8ab10992 0x396c46e8ab10002 0x8363c1820d187a 0x1b8c38480711961) (w 0x324c13b86390ea6 0x44443e86d118ae 0x321c37983770e0e 0x213440f8071956e))) (q (q (w 0x214c2ac8da10fc6 0x2a243c18c3d041a 0x5cc3cf420d8f06 0x1bce30b85ea8ab3) (w 0x308416b8e391c7d 0x43c477478385ae 0x19da427c5450712 0x185c55e467787aa)) (q (w 0x23be1bd8e5690fb 0x1f6c3f78e231c71 0x355c1f68d829513 0xf5470685e51563) (w 0x2db414c8db50fce 0x19f434e835906aa 0x18845be88cf0cf6 0x14145e34c218f7a))))))) (q (q (q (q (q (q (w 0x1e8c54485451842 0x83431087db17e6 0xf545588e0c9513 0x2db414c88651b8a) (w 0x19f434e835906aa 0x2df446787d70cf6 0x168435388b1115e 0x14144ce48b18c42)) (q (w 0x2db43d8499d9162 0x1eea3d8c6211186 0x22c429a87b102da 0x38e440247b1933a) (w 0x1e0e3c187b10fe2 0x296c38383811b6d 0x2acc1e387b1858a 0x1a3c36788cf063a))) (q (q (w 0x22c63c1854516fa 0xf5432f88d91b05 0x2db43df8299165e 0x233c310835506b2) (w 0x2df434f867d0cf6 0x26764b1878a8533 0x197c156848d0edd 0x37f44ce857f090a)) (q (w 0xa643e087f111ba 0x1a3c36586331162 0x1e0c2a2862116fa 0x296c55a8ce08533) (w 0xb1438387b105b6 0xf1c2a2831d1566 0x1e840c18768878f 0x36ac00c800f002a)))) (q (q (q (w 0x1b2c319865f057e 0x18841e389db0d1e 0xb20c1c5350a8a 0x2672016c0af04c2) (w 0x34420c1c5350306 0xf1e1aa87bf1aae 0x36ac0d18b530f7d 0x1a3c36586330cbe)) (q (w 0xf1c4ed867b0cfe 0x2674298851f0c42 0x15f42bc84850306 0x151414c85050a6a) (w 0x83454485f90f06 0x22cc4ca88c48307 0x339214cc68f0992 0x31344e3887503f6))) (q (q (w 0x132443283ed0826 0xf545c4829918ee 0x1a9c16b8b6d11da 0x2df433e88af0b42) (w 0x13120fdc8cf063a 0x38ca14cca0f05d6 0x191c1d28291053a 0x33440c282991c1a)) (q (w 0x22cc40287d71bfa 0x22bc31085a10d4e 0xc745be869d0cfa 0x26a45be429d919e) (w 0x7ee0fd829d078f 0x60c0fd850511e9 0x6f43404183841a 0x8341a18b0510a6))))) (q (q (q (q (w 0x1eba0dec1830fc6 0x22bc46185351a3a 0x6f4406820d0c42 0xab412241fb8306) (w 0x20341e3820c853b 0x60c0fd8853037a 0x20340b58bea8687 0x6f41a185350f5e)) (q (w 0xd0e0c181fb10a6 0x214c1a189a913b5 0x60c0de880d03f6 0x1a243d94183841a) (w 0x359a0dec35b1b2e 0xf4c67341fb974a 0x5c0088e0d0036 0x3222106c5310a3e))) (q (q (w 0x41c086434383c2 0x15c40c141079422 0x29ac5a88158821b 0x1a060da81fe878f) (w 0x260a3c1c06d146d 0x2acc435406d80da 0x22c66a386ca8f63 0x15f2459c1730f15)) (q (w 0x25c2461c53d0a12 0x59c1df48ed83b2 0x25c615c821891eb 0x1982368c38b0da1) (w 0x30dc42f49959b62 0x9dc5b4499d8c12 0x267461b89fd0e1e 0x103c01283dc9353)))) (q (q (q (w 0xdb43844025882a 0x283e29a88ae938f 0xf12508c67b0bc5 0x38d47144a3787da) (w 0x36406886ec9513 0x15fc20484d49563 0x204c3b987fe956b 0x143c64c8ab4960b)) (q (w 0x2ad601080cf0dca 0x2d463b98ba90f49 0x7ec5a88ba70f4d 0x33438e8b05156a) (w 0x40c0008119023a 0x1a9c5448d3502e6 0x43643486c5021a 0x7ee086884f0f3d))) (q (q (w 0x15f463584a30a2d 0x1ec426a84d10afe 0x47438e8021189a 0x1a9c0fd81030232) (w 0x43608680010992 0x436086817303f5 0x1e5a0fdc02b0b51 0x11242dd45179b32)) (q (w 0x11cc47e45a9889a 0x83433a8d590c86 0x363469d88af13b6 0x1352106c69b0392) (w 0x203a239c8890b8e 0x37a22e3c8110bce 0x21923d8cdfd054e 0x17b43cb484f8bda)))))) (q (q (q (q (q (w 0x1b7c41586e8915f 0xb2408081bf0dfa 0x3314170826d058e 0xe941d082dd0232) (w 0x47a0dfc32d01ae 0xcb406b81bf1b12 0x1e544728788837f 0x313c45c482b8f0e)) (q (w 0x149c353882b1173 0x23fc3d1482b8306 0x65408c811d01ae 0x32dc1df4a8982ce) (w 0x237c48c80fd1512 0x60c2938d390556 0x237e58d882b060e 0x1f6c40788e50fe1))) (q (q (w 0x237e58d818311be 0x198406686471c15 0x59c07e858b0232 0x306433e84f10a4e) (w 0x3274684458b8556 0xa2c33084910b3a 0x30642c583bd06d6 0xd5445f82ab0d3a)) (q (w 0x224440849198a4e 0x37f448c87db1513 0x60c293882b11be 0x235c3fc482b9636) (w 0x213442587e31092 0x237e601885c91af 0x1f643fe8c870ff5 0x1e1c47287949233)))) (q (q (q (w 0xf1418b88de956b 0x2c6c3f383ed0206 0x239471b885491bf 0x235c48c8ab511be) (w 0x1e5246bcb1b021a 0x237e3c38797190e 0x1f9c1f68377040d 0xddc09987b291cb)) (q (w 0xc741a688e5042a 0xe541848a3311be 0x2c6c0c188dd0a4e 0x1f3a10ac82b11ae) (w 0x8543de87cd190e 0x1a9c6278d34842b 0x180c10a482b85ae 0x8546278e24842b))) (q (q (w 0x22443c548d78306 0x235c1aa87db1022 0x60c10a86210e26 0xa440b38da491bf) (w 0x23961bb84190742 0x383248cc3ed1295 0x235c526829911ca 0xc7433e869d11be)) (q (w 0x60c29387130d76 0x1e4a10ac2150c42 0x335c36c4299821a 0x312c3cf8b4f1916) (w 0x18cc45c8c4f0f12 0x1e5429386a7186e 0xc7453448b98532 0x213440f80d71aee))))) (q (q (q (q (w 0x237e2368d6091af 0x30d44fe827711ad 0x1ebc46f87f90b36 0x203415d8c130a6a) (w 0x22e410a88c71092 0x19dc55448c7821a 0x14044568617063a 0x2ae45da45018a4e)) (q (w 0x327c1b585010fae 0x140615d8527058a 0x313c2808a3710b9 0x19de46c83c48a03) (w 0x40c62789d508da 0x375410a85010a4e 0x2062280c8c71172 0x81c1e288850d92))) (q (q (w 0x171c61b83ed0206 0x1406280880f1172 0x171e3b98e491a1d 0x4b23b9ca45187d) (w 0x1e246f3812d86ca 0x8543c283950fa6 0x1d7a45cc5010532 0x83c72248c781da)) (q (w 0x390c29a839d0f5e 0x434424839510a6 0x2d9246bcbd9041f 0x34fc4ce8c2d11c2) (w 0x22e428088a5058a 0x238633b880491bf 0x23840968a370fad 0x235c1ca836d11be)))) (q (q (q (w 0x22e42cd886d042a 0x32fc45c48df8a02 0x393c56948df91be 0x2d3c456882f0ff6) (w 0x237c3e6885d025a 0x235c293839506ca 0xd9610a85011172 0x104a3e6c06f1629)) (q (w 0x2f641b2482f8052 0xd966ea85011172 0x6fa280c4a51875 0x149c00241bf82fa) (w 0xbe42ea40059a76 0x1414c48b99366 0x370246bc365042a 0x188415d812f121e))) (q (q (w 0x434097c80d0c02 0x6fc50787ae91bf 0x4340fb88df0b42 0x23865ec8852837f) (w 0x6fe46f810d037e 0x4340df820d0ff1 0x1408688df11c2 0x6fe10a836511ae)) (q (w 0x14da106c53b10e9 0x6fc3cb43658206 0xc7405181bc8a6f 0x149c45b88ad0ffa) (w 0x4340df884b0a6e 0x59c066888c837b 0x20c43fe81630e5a 0x149c10a81bd10ca)))))))) (q (q (q (q (q (q (q (w 0x6fc42a810d1096 0x347c40841bd8a6e 0x212c29388ad063a 0x6f416b810d037e) (w 0x16ba46bc1bf10ca 0xc7446b87fd10e6 0x149c3538865115a 0x6f4408810d1096)) (q (w 0x6f44088bd9037e 0x8540028537037e 0x6f608681bf1096 0x212c10a80051ba9) (w 0x6f60de81bf021a 0x20343e585c710a5 0xa640b28103189e 0x6fe08681bd0306))) (q (q (w 0x1e4a10acd990379 0x4340c181bf041e 0x4346c281bf1bce 0x83e1bb882c837f) (w 0xd346ce872d10b9 0x6fc10a8527037a 0x47429d8b248533 0x1f6c3d3807915ea)) (q (w 0xaac2c583bc8a6f 0x162e2938355117e 0x14de29b80d51999 0xdac2c587db0f4e) (w 0x6f42e28299105a 0x40c2938dfd11ba 0xa6610a81bf1056 0x1f6c3d385370699)))) (q (q (q (w 0x171408182991c96 0x149c1af88dd037a 0xa6610a81bf1056 0xa640d187430f81) (w 0xa660df82150a4e 0x14de0df834d0f3d 0x1e04038853b0301 0x1c63c387950f32)) (q (w 0x2ecc0be853b0ecd 0x14dc1bb83a100e2 0x1aac1848a33063a 0x8540df88dd0a4e) (w 0x38220c0c299072a 0x6fc0de834d199a 0xa6610a882b189e 0xd360df834d1c8d))) (q (q (w 0x1c40be893b1871 0xc741a683770742 0x237429383091466 0xa641ca8215037e) (w 0x1baa038c181019a 0x1c20c0ca5512e6 0x8f46fe40718002 0x32bc10f423d8482)) (q (w 0x4b466f84910606 0x17fc26489e90f62 0x6f4038823d127a 0x6fc293821506be) (w 0x39343e04071989e 0x32bc172821c825b 0x190424885dd191e 0x87e6fe87b11a5a))))) (q (q (q (q (w 0x24f42ff86bf0f0a 0x906293835f047a 0x19ec6aa8785148d 0x24f42ff82410ce6) (w 0x906293835f047a 0x8f449e85ff043d 0x19cc2ed421f86be 0x87c32086bf1bba)) (q (w 0xc744d3421f9bfa 0x132412082148533 0x1c46e181bf037a 0x24f46ec821e8483) (w 0x9040b2835f047a 0x149c0de84c91b86 0x1c603885e5037e 0x1c20b2c0b715b9))) (q (q (w 0x36fa097c10d025e 0x60c0978d73021a 0x6f2086c1bd00e2 0x4be29380711bc6) (w 0xd543ed8e550f15 0x434097852717f6 0x2e945fd418380e2 0x43409785270306)) (q (w 0x33343c5418380e2 0x60c066814b0fb6 0x1c4086812f0a4e 0x52e1f185c0825f) (w 0x17ec3108a9f1b91 0x6f4481859f16fa 0x43410a852700e2 0x52e0e7814a8307)))) (q (q (q (w 0x4342938183119d 0x5f45fc418380e2 0x1e1453d80790f42 0x8540c181a30f7a) (w 0x434002812f072a 0x387c42b400580e2 0x4362f785ce80e3 0x4be25584e909b9)) (q (w 0x182c30485ef0ba1 0x6f631f8a048307 0x6fe30586090f19 0x38210ac0d90dc9) (w 0x142c56e40e183b6 0x87e00086e50e62 0xb82091c1230621 0xacc17f4241865a))) (q (q (w 0xb1406880d901c2 0x176c37785d885cb 0xd7e002880a869b 0x280428183151129) (w 0x1afc28d869d095a 0xc5628d85910d3a 0x14de08e8b3b0829 0x108c07980f90dd9)) (q (w 0x69c0d486868b17 0x5c40b7876e8b5f 0xd661ac8b828b8f 0x2802355c0050f91) (w 0x12ac274865701de 0x114460a84368ddf 0x1bbc293835b0326 0x643e484e90416)))))) (q (q (q (q (q (w 0x261413582048ddf 0xa3a396c1b300f2 0x11ec32f474388f6 0x1e360398cb48ecf) (w 0x1e863f085f51079 0x34423d8c68b11f9 0x1584050482b892e 0xc562ae83148143)) (q (w 0x28d244ac11309bd 0x237e35d88d78ce6 0x273a470c00b0225 0x28a472c64907f2) (w 0x8408c40a38676 0x65405848fd823a 0x338c02e8cac9207 0x243e29284be80bb))) (q (q (w 0xce44af493b9c1a 0x1a3c5bd84e09297 0x9524afc6730cfa 0x27944bd49738d0a) (w 0x2d14260499d839e 0x27562838422934f 0x47402180450ba5 0x3ac23749e593f6)) (q (w 0x27ee54783a288df 0x474165804318e1 0x27ec17e830111fa 0xf4426e4a05947e) (w 0x2bbc00e44dd879e 0x31d2507c5050a22 0xd1c1dd4a3386ea 0x61c4cd43bb8326)))) (q (q (q (w 0x18cc29d8b489337 0x25345994a358b26 0x2a2c3f04a458606 0x15a42b38d10948f) (w 0x29a600287f6949b 0x279e0d481a513cd 0x2e7253dcaa110e9 0x12ac2d74a9f8c42)) (q (w 0x2ae62208d4e956b 0x2ad2569c4450e81 0x158c3d84add8d36 0x2c5619a83a0960b) (w 0x16f2592c52902b1 0x103a599c1a90346 0x2b725a8cb6707d6 0x1a2c2d74add8d16))) (q (q (w 0x2740574b678d1e 0x2db623288d296d3 0x2dee0f383f10ba9 0x10025c1c401025d) (w 0x68c4cf4ba588e2 0x2cf4178499f8352 0x2e9e0d18015034e 0x2ed63df8b3d05e5)) (q (w 0x2d1a57bc38115ed 0x3446384b478a0e 0x252c0ef832701b2 0x1cb44c289091852) (w 0x1e40d987d10f8a 0x158c4cc47c5858a 0xcbc19a8bb48fa3 0x68c00a81a7063a))))) (q (q (q (q (w 0x157428c8590930b 0x10bc2ae8b82976b 0x2fe630b89e09707 0x25c60d281a312e1) (w 0xffa237c52908dd 0x146421b4bfb9b1e 0x1a2c5dc4c038a4a 0x13a42614bb98ac6)) (q (w 0x308629484be9827 0x7a261dc05f023d 0x1da20f4c3e91a9a 0x4ec3594c3d9aa6) (w 0x312e09d801c987f 0x16a626c56100b5 0x372c4e74c758aba 0x17fc33d86a10d46))) (q (q (w 0x134a4e7c9e30c7a 0x2a0c08f4c778cce 0x12746604a83823a 0x167c6be85de98ff) (w 0x327c37c4c8f8bf6 0x130a649c001144e 0x2daa619c2551866 0x14342c04caf9312)) (q (w 0xfe40de4cb78912 0x1cde1628736837b 0x233265fc54309a9 0x325c3f74cc181ae) (w 0x179442785f90b3e 0x38344878a5c99a3 0x243e25585610aba 0x33443f781cb0e91)))) (q (q (q (w 0x5a46f54cd18bf2 0x3ac3f78cd78f76 0x201266fc0cd0392 0x6ac3cf8cdf119a) (w 0x11e47064cdf819a 0x12ac25984e309ea 0x6f470644b38d1a 0x12cc063868709ee)) (q (w 0x1f5c4278cd10d1a 0x33862d9803d0956 0x72437280d11009 0x12242a087ef0e62) (w 0x16042be807900ce 0x21ac08c811d11fa 0x3c42608505106e 0x1e7c66f84ab02e6))) (q (q (w 0x72403c87ee99cb 0x5a4402811d19cf 0x6ac29487bb1982 0x121c2c04d098982) (w 0x214c0b9850519ca 0x12ac26080f11a12 0x137a672c79f19be 0x15e2684c47b08fe)) (q (w 0x2b2578c40f15e2 0xa34648809118be 0x148427a8233055a 0x19646848b230c9e) (w 0x2b343bf8af1090a 0x16e41ea82550f3e 0x12cc6198ce10a0a 0x130c260803d19ca))))))) (q (q (q (q (q (q (w 0xab63eb8cdf0956 0x28c2098ce71009 0x137c3dd886f07ce 0x214c48785291402) (w 0xf546708ce5055a 0x12ac26184c11866 0x2b3a156c79f19be 0x2d463e490f80f2)) (q (w 0x1bc243848909da 0x103c591874900ce 0xf9c1fc83fd0826 0x20dc435868d09ce) (w 0x10aa578c03d07aa 0xb144668909022e 0x1bc3f781c9100a 0x6ac41b886b00f2))) (q (q (w 0x18745a3442b90ca 0xce4372874d0e62 0x233448480d101b2 0x72456787ee8e9b) (w 0x12241f8874d100a 0x10ac20b8413090e 0x6ac41b886b10de 0x2bc443283d50b42)) (q (w 0xab4274885307be 0x139a215c4ab0f3e 0xf5420983e71152 0x12ac15684b70b72) (w 0x1d0c273474d8856 0x19cc706809b054a 0xdac0ec85231626 0x227417f87bb17ce)))) (q (q (q (w 0x242408b80d7063a 0x12ac3eb82c5119a 0x1fbc0e481c5100a 0x6ac215874d00f2) (w 0x2b343bf84b70b72 0xab4274885307aa 0x8443f7409b8f3e 0x15fa152c291057a)) (q (w 0x6ac15281731012 0x16e429d877f10a6 0x26c42983d5159a 0x26e15684e90f3e) (w 0x24f46d882d30d49 0xa9634689ed0bb2 0x12d4094867f0195 0xa9426b83f91646))) (q (q (w 0x201446680d70f76 0x17e43f781c9038a 0x12dc04d884f19a2 0x12ac0d585b307be) (w 0x26e156879f19be 0x297406b85210f75 0xa9440283f9119a 0x1fbc12f86230392)) (q (w 0x33442fc859f19f6 0x2aaa152c1ab109e 0x72446987ef03b6 0x15f42c0880508c2) (w 0x5fc19d850f067a 0x10ae0d5883710d6 0x92c46981730485 0x1e4100821104d6))))) (q (q (q (q (w 0x135e033896c896f 0x160424487310dca 0x117441b886b02e6 0x201416f80d101b2) (w 0x117425b87ef0392 0x10ac3dd852114ba 0x33a435b86930d2a 0x185c310886f0d5e)) (q (w 0x14140d5883710d6 0x26c66f8abf054a 0x1e7c15684e910a6 0x19c023811c8857) (w 0x23340688214896f 0x9dc31d8755096e 0x139c1f385d30b9e 0x5cc2be853b1542))) (q (q (w 0x6ac41b81c9100a 0x2b3a10ac5050956 0x8543f780790356 0x19d42cc8cfb10ca) (w 0x2afc152842b0b76 0xab427488530136 0x173a10ac79f19be 0x15f4319853b1672)) (q (w 0x19d42cc88650cb2 0x1eec2dd8cfb02fe 0x85429984570896 0x2afc15285050956) (w 0x13a4429809b19be 0x214a04dc79f055a 0x85615684e90ab2 0x179448786010fdd)))) (q (q (q (w 0x1e7c0d5868d10ca 0x2dc39442a58136 0x3094209811d0052 0x1fbc1f380791bd6) (w 0x122429d860109ce 0x6ac41b85810afa 0x214c3cf85a10956 0x14142f282ad09d2)) (q (w 0x337c04d85b7157e 0x14da014c2a5042a 0xa4432421580f2 0x25fa014c09b0bf6) (w 0x214c014817301e2 0x26e3cf82ad09d2 0xc7440c82b91909 0x304484836b06ea))) (q (q (w 0x4743dd80750efe 0x1fbc0e48805177e 0x1e7c0d581730136 0x3c415684e910a6) (w 0x5cc08e40298052 0xe4261409b80f2 0x26f2156c03d054b 0x3322215c68d07f2)) (q (w 0x3c42558255019a 0xf9425f445789d2 0x2c62291c4e90956 0x14a43dd816915ca) (w 0x12ac3cf84570a46 0xab427487ef01e2 0x1e7a156c4ab09d2 0x148e3f784579516)))))) (q (q (q (q (q (w 0x214a156c2ad10a6 0x12ac152445788ae 0x158437842a589d2 0x14640728a5d0e92) (w 0x75425f84c30a4a 0xa9627484ab054a 0x3343cf80eb19ad 0xa9401e81d50fde)) (q (w 0xa4156852310a6 0x13a4152803d1632 0x12ac156852310a6 0x12ac58c41d58052) (w 0x33043dd42a5807a 0x21946e68d1a855b 0x7642ff85de8a47 0x16642cd8af910ca))) (q (q (w 0x136c26c85ad0cda 0x2d43a4455987aa 0x12dc13983fd18de 0x2be451184e711fa) (w 0x20dc2b6817301f6 0x166c432868d10a6 0x12ac0d585ad0cda 0x1e7c01e83d503ee)) (q (w 0xf9421284290ab2 0xa94274879f088e 0xa9601e885d0356 0x38c40282ad0f3d) (w 0x138c1fe8749168a 0x12ac0d587d70d1a 0x148c15284bb007a 0x7541ea885d0356)))) (q (q (q (w 0x148c42e42ad8052 0x148e0d588cc8977 0x1eec0b48ae50549 0x1e7c291880501d6) (w 0xa9406682ad01e2 0x2582152c1d50052 0x882156c1e510da 0xff40f784e3009e)) (q (w 0x348a271c68d0bfe 0xf6c156870d0566 0x166c41b886b0b5a 0xab615d84e310ca) (w 0xe9407a83731be5 0x2f6c58a8db9023e 0xab440c817d066a 0x28ac01f8a730c36))) (q (q (w 0x3ac28287490f76 0x1e7c25f80e505d2 0x33401c8cab100a 0x111c0fb84ab0356) (w 0xa442e81d5054a 0xab615284ab0986 0x232a174c52517a9 0x6ac466880505d6)) (q (w 0x2b9c3cf42eb819a 0x7541758167019a 0x1d2407886f085d7 0x15f451c81190a76) (w 0x9040c288050f3e 0x1eec52e82eb1032 0xe428285350a62 0x130c25f8853019a))))) (q (q (q (q (w 0xab4437820b1c4e 0xa415284ab0356 0x19b43918a048483 0x2b6c07d80a506ea) (w 0xe92156c83710d6 0xab2175c253049a 0x13a4429879f0316 0xa4223885d0482)) (q (w 0x138e2828abe855b 0x148e2d6840b0b02 0x350c381837f0e11 0x19b42cd82ff04e6) (w 0x46408e80cd0a46 0x3ec26b81f710d6 0x214c0d5885d088e 0xa94120879f09d2))) (q (q (w 0x1e7a2acc02903aa 0x334291456d81f6 0xbf408c811d0cda 0x1e7c0d585590ada) (w 0x217412084e910a6 0x156601482a5088e 0x1eec18183531abd 0x31bc06880cf100a)) (q (w 0xae417e82ff06d6 0x148c3bf866d0b36 0x46408e80cd00ea 0x135c0fb883711fa) (w 0x6ac2ac822501f6 0x90427488530f3e 0x754152844710ba 0x5cc15688190052)))) (q (q (q (w 0x90427488530f3e 0x2fc062814e8053 0x56427c8134818b 0x3340758d3283ab) (w 0x40c17e82c305de 0xa44238e3b06d6 0x179449742418606 0x19a45578b80854b)) (q (w 0x11437682fd0846 0x155c2a880d5019e 0x2ec4692811d040e 0xdac1458169054a) (w 0x40c437883710d6 0x18ea152c31d10ba 0x101c61a84d508d6 0x1d4c43284bb0b36))) (q (q (w 0x17c38e86e312aa 0x46408e88fd019e 0x217408181ab106e 0x23d4014884704d2) (w 0xd4c3dd82a50606 0x9043eb894d0546 0x211c00281c90386 0x72422381ab0052)) (q (w 0x31bc6d484b68483 0xc7419c832716ca 0xdac13980d101b2 0x327c17f88cd1212) (w 0x14437883710d6 0xaec16281f70206 0xab650f8660854b 0x90440281ab0549))))))))) (q (q (q (q (q (q (q (q (w 0x382120c029108e 0x252c06880d9064e 0xb1417f88cd1212 0x6ac41b886b100a) (w 0x1fbc081800510de 0xae628c8b92854b 0x214c1a98529078d 0x1fbc6a98d9b0f76)) (q (w 0x297425684c289f3 0x11dc24e849b09d6 0x2c6223bc0a90166 0x126c2758a5d095a) (w 0x1340578495093a 0xc636d803112a6 0x2cc23b849b1495 0x1b6c27c877f0062))) (q (q (w 0x16e440480488063 0x214a23bc5fb07aa 0x12744ca44f982e6 0x17ec3bf84f90572) (w 0x2c9227cccfb0c46 0x23c3dd885306a6 0x13e404f8d531b36 0x73c23b8cfb0c46)) (q (w 0x3340b38031039a 0x3334432811d0522 0x6ac44880790422 0x371c15287ef0206) (w 0xc60148241108e 0x294a047ca551cb1 0xb2c35986b10286 0x81c17e889707d2)))) (q (q (q (w 0xe6c14b83991762 0x1e4108811d0526 0x6ac41b886b0bf2 0xc440c800510de) (w 0x27e01488470206 0x1443786ad0149 0x19940e48a628483 0x6ac48486b1100a)) (q (w 0x16ac3368ada854b 0xcbc40281c910ba 0x21bc0d58241054a 0x2012120c7ef000a) (w 0x28ac59a885d0392 0x1be461c42a58356 0x289c180804b080e 0x311223bc103040e))) (q (q (w 0x135c3758703185a 0xdcc1cb8d070e12 0x350a1cbc3db08ee 0xbfc67683730ef6) (w 0x1714336866b05fa 0x217443584bb0b5a 0xe5e19a839688ef 0x1a4c44b83e90619)) (q (w 0xe5c5b986b309a6 0x217430d861908ee 0x20dc43582d70392 0xa9454a81030356) (w 0x206404f87ef0482 0x211c002886f0062 0x20140e484470052 0x21bc01888190e6e))))) (q (q (q (q (w 0x6ac0148847000a 0xa7a014c09f0fde 0x1bac38b810100c2 0xe8413687110e12) (w 0x17e41084031874a 0x2a5423088d280c3 0x160428788c31906 0xa43cf409f8a22)) (q (w 0x84621d83dc8053 0x86a120c55d04dd 0x270a137c3030576 0x39426042a5812e) (w 0x1804331430d895e 0x146468843978c46 0x12642498d108877 0x10a4296808a888f))) (q (q (w 0xa36146809c8117 0x158423bc5251a21 0x126662787f68927 0x3ba25dc49b1b59) (w 0x2fbc58c44f98016 0x14b62a688048a47 0x20aa2acc18f167d 0x165c2ae856d8922)) (q (w 0x5a44c045ad8b22 0x2734174843a8b67 0x104a21dc4e90b5a 0x1cc1d645ad87e2) (w 0xa443ec87fd0f12 0x16de1c78b4c80e7 0x3822dcc3470779 0x5b43d245cf8596)))) (q (q (q (w 0xd5c320892e8d2b 0x151443b46db868e 0x32e16980ca8de3 0x1302169c93b1a21) (w 0xb4c28c8241017e 0x1f6464b8dfb0ec6 0x17e4346859f0856 0x12ac2748dcf1432)) (q (w 0x13ec34347098bca 0x30e05f80c309c2 0x13dc25980c70d0d 0x12ac06184c10986) (w 0x6f2061c59f0d1a 0x188c67d40c78d1a 0x26043c441bd9c1a 0x12cc206857e8967))) (q (q (w 0x131407187a48967 0x1a4435785050a22 0x34042dd88030c2e 0x15340b984b281c7) (w 0x25146d144b38f12 0x13dc259880489ef 0x325c6fd87630f86 0x17e4346859f0fb2)) (q (w 0x12ac3df8dcf1432 0x1c243fc44b38bca 0x2eec6a244b38966 0x14641208c750982) (w 0x1a34255842b05a6 0x1c2600680c289f7 0x3ec1c4854d1131 0x201427487f90e3b)))))) (q (q (q (q (q (w 0x1d8c255868d09ee 0x17ec3e18c971bf6 0x38a394c7bf0b3e 0x13ec06187f91c1a) (w 0x31c2e285a10e52 0x12ac34684f7100a 0x1f0c64b8dfb0ec6 0x1e243df859f0bf6)) (q (w 0x15345c68b488187 0x1c2403c84e90ff2 0x229c2df8d1107aa 0x1efc2b781d10c46) (w 0x167c34685a10966 0x30c3ec85fb018e 0x29e446940e3801a 0x2d5c121820514be))) (q (q (w 0x13a43fc81730a9a 0x6ac276870900f2 0x16ec5ce83d51c1a 0x1fcc07182470c4a) (w 0x167c25987bf0ffe 0x30c3ec85fb018e 0x8044a1841281c7 0x338c0ec83e700f2)) (q (w 0x17142d0880519fa 0x1312276c5fb0b3e 0x27840e885050072 0x16fc40186170c4a) (w 0x17142d08d0119f6 0x1c3201cc5fb0b3e 0x2bdc395824914b2 0x18cc1fb82030402)))) (q (q (q (w 0x27b42ec845f03b2 0xff403c84130092 0xf541f18763007e 0x12ac26487ff0072) (w 0x17ec2cf868d0b8a 0x30c3ec84ed01c6 0x120414640398966 0x1bc03386e48187)) (q (w 0xa360b9878881c7 0xfde671805d07fd 0x1fc2240c5190ad9 0x148468843418682) (w 0x160434a844b092a 0x1db2225c505090a 0x12142c0844b02ee 0x162421d444b8a0a))) (q (q (w 0x2202225c44b0ff2 0x2e543fc44ed9126 0x1fdc28284850902 0x11c4276444b8896) (w 0x29344f1448188ea 0x13de2a68d0489db 0x1b3a27dc54d178d 0xafc642456f9292)) (q (w 0x1a5638e88048b13 0x1c2632185690f61 0x1b3a063c5fb018d 0x119c20747299162) (w 0x1b2e2a484870d96 0x15e2395c56d0b19 0x2422a4c549090e 0x112c2c8426184c2))))) (q (q (q (q (w 0x1c1c6f747438b2a 0x151c2398bb3188e 0x1fcc3fb810311fa 0x12cc3c4803f03ee) (w 0x1d362b884ea88e7 0x154273868b0d29 0x150463e405580ae 0x2c40c787a5019e)) (q (w 0x1224243876d00aa 0x1ffc3f98485091a 0x256a3bdc53b007e 0x21434a87b18d16) (w 0x1db402a818f0152 0x1e94354811d00ea 0x1fcc3bd85810a22 0x1dee29d803f0f7e))) (q (q (w 0x2b9c3bd80fb11f9 0x21c52686948ef7 0x63c05880b300aa 0x1db424285110f4a) (w 0x1dec5bc857f0afa 0x1e243a682bb0956 0x3bc5248abe80ab 0x25c15280ad031e)) (q (w 0x12142828d390466 0x2c009857f0afa 0x1ec40048afc8017 0x25e29680098d16) (w 0x200a152c53b0f7e 0x1ec3a682a500aa 0x15603d8054854b 0xfc3f98a831599)))) (q (q (q (w 0x1db401fcc4900ea 0x156239878900aa 0x1efc5bc853b012d 0xa9400540978f12) (w 0x1efc04b876d00f6 0x154401874d0576 0x1561fe8bf08017 0x210a04bc18b1071)) (q (w 0x1c743c442a5857e 0x14b62b1874288e7 0x381a34ac54111a5 0x259c3d240e981d2) (w 0x1e223a6c5050a66 0x1dee282853b1532 0x13d43bd84930ff1 0x1f62249c4ab0982))) (q (q (w 0x93c2d844f5857a 0x1dee23987f88b63 0x281a3e1c54d1531 0x103c1c4843f138a) (w 0x12cc3f984df07ce 0x295413b87109013 0x135c08c86e1140e 0xf5440480f10712)) (q (w 0x124c3ff87f31826 0x5a42558a011006 0x21b436644938f12 0x197c15d80729013) (w 0x2d2431982a50eda 0x278430b84930aa6 0x284c194833d0fe2 0x1e9450088031236))))))) (q (q (q (q (q (q (w 0x3444255842b0ffa 0x141422585290a32 0x95425584c10ef6 0x15343a640738956) (w 0xca63c485250ff2 0x15ba19ec195127d 0x2f5c1be8877150a 0x124e3a787fb0fe2)) (q (w 0x124c03a833d0ed9 0x19c03787d90dd6 0x5a408f805f00f2 0x4c05a8c910a76) (w 0xec224845501de 0x3343df87f307aa 0x1e2409b8439084a 0xca403984b3097e))) (q (q (w 0x12ac212877b05a6 0x257c62c403b8852 0xdf40b88839063a 0x82c22987eb0fe2) (w 0xec3d2877b0f12 0x6444ec858e85a7 0x3346dc876d088e 0x1dec16988030652)) (q (w 0x1cc01d87a50852 0x64c17442d38f12 0x1e943bd82d30fe2 0x59c08c403b8076) (w 0x3343c482e905a7 0xca6039803b01e2 0xca43fc828d0231 0x3343c4803b01e2)))) (q (q (q (w 0x4c27c403b80e6 0x15742b08d10851b 0x46407d87888653 0x3343c48169067b) (w 0x59c19e444780e6 0xcf629487890b1e 0x121420b80751ad9 0x14a425f83d5067a)) (q (w 0x1fe419484470f4a 0x1cc066803b08e6 0xee3c484ab0966 0x25c039c24b0745) (w 0xca60c58377140a 0x385a19ec18917e9 0x1dea223c301147e 0x2ab201dc03b09d2))) (q (q (w 0x2e2c55f44739652 0x1fe2249c3d50816 0x1e240b3843b02e6 0x144460288028877) (w 0xec402868b0f7e 0x1e2227cc7a50a0a 0x1db424283e7197a 0x4bc3a1858d032a)) (q (w 0x201434584e90ac6 0x4722b7c4b30076 0x2d426b81190c1e 0x1e24307c7f30226) (w 0xf8c55f474d81e2 0x4dc21d874c87c7 0x104c1ea8abe8e9b 0x1fcc22e873101c6))))) (q (q (q (q (w 0xf9c3c484b30ffe 0x344435084b49057 0x139c07480b51056 0xec402868b0e9a) (w 0x278c20044b58956 0xec402842f0d42 0x1ff43ad831a885f 0x344422e83f90e5e)) (q (w 0x1d8c1f187fb085e 0x1d3427383e7096a 0x12ac3ff87f301d2 0xec40284b30d16) (w 0x10be4bf87d887c7 0x12d63c480f10016 0x12140c782a90161 0xfc09585370eda))) (q (q (w 0x1f64350850300f2 0xfec029800b1a22 0x16c25a84e700ae 0x1a2c25587bf07c6) (w 0x200c3c4843b0966 0x1fe401d88051752 0x63c489412b8ade 0xfc29b876d090a)) (q (w 0x14c00587d900f2 0x16c25a84e700ae 0x1e24259868b0956 0xec4028ba91006) (w 0x2b0424989308017 0xe43fd843b0966 0x18ac6a040398f12 0x1efc01c87d912b6)))) (q (q (q (w 0x100401d88050d16 0x183a01cc42507ce 0x139c3c480f1026e 0x12ac095800b0072) (w 0xec402843b0d16 0x13fa005c56f0ff2 0x1d437c876d016a 0x46408e80cd0042)) (q (w 0x29342b380fb09ae 0x200c28685070016 0x1fe427c81371752 0x1e243f9843b0ade) (w 0x2e282803b100a 0x275c01cc24b1409 0x62c3ff87f31c1e 0x158c3fc803f8f12))) (q (q (w 0x20141ba878901f6 0x4ae00587f10076 0x275c1d2837918b9 0x200a09bc18b1596) (w 0x35c436b42a9969e 0xaa440243e38d36 0x13a439542a98076 0x2b2200c12b0a0a)) (q (w 0x139c24d808700ae 0x3c402f876d057a 0x46408f8db90fb2 0x1a2c06680e91bd6) (w 0x1e940c5803b100a 0x10a420087f90a22 0x1fc415487890956 0x2b2074c12b0016)))))) (q (q (q (q (q (w 0x14c02b893109ea 0xdd401f449387ce 0x124c27380f1007f 0xec402868b0956) (w 0x2b343b6800b0fe2 0x124e09584b30f12 0x38c08e8b3b0825 0x1cc42498763016a)) (q (w 0x11542248b570ff6 0x2afc1ea83df07c2 0x1fe40c5850701d2 0x12ac3ff87f30802) (w 0x12cc01d88050d16 0x4ac21484390f12 0x2c3f882a90a0a 0x3a60c8858e816b))) (q (q (w 0x1b94154cb5f0e61 0x1fe407d803e8853 0xfe3c4800b0fe2 0x16c35084ed1705) (w 0x12ac01f84e90802 0x2d401d88050d16 0x38c398403f8256 0x146423b40b5819e)) (q (w 0xc4c12b8df08257 0x36401188cc84af 0x257408d40239306 0x1e4406b87ac8627) (w 0x1db223bc7f70803 0x26a2249c0d71aa6 0x11e459544b38b8a 0x3e41b744b587fe)))) (q (q (q (w 0x15d408e436f81e6 0x2a7a07bc0f70a02 0x1632276c7d50346 0x1e45f644f58ca6) (w 0x13fe35189ba89f3 0x16ea2b7c5310d81 0x13bc47b460f9c1a 0x1b3c366827108d6)) (q (w 0x11143538a65073e 0xcbc48d869116ea 0x1464292859c8ca7 0x1d3607288c68e57) (w 0x1adc136843f11a5 0x2a4c54a83a50742 0x11402189788ec7 0x2860ca80a09057))) (q (q (w 0x1ac464d84451169 0x1acc27786911236 0x281c43b846b0d22 0x213e3378cec9087) (w 0x22063e089cf0fb5 0x2d0c453c0cd1a45 0x1efc3de83030796 0x3ec1ca889d193a)) (q (w 0x1f340b484468797 0x1f1403c811d0236 0x17cc2ff83e70f7a 0x25bc4f4863d13ce) (w 0x2b743ea83cb0f9e 0x81a223c0fb0d8a 0x1a2431e85e307ce 0x6a40d283cb0f9e))))) (q (q (q (q (w 0xdac3af84470f92 0x5400780190002 0x17b43e741a990f6 0x383a1e5c5e513d2) (w 0x2b743ab4447930a 0x540078019000a 0x22c62f6896e9153 0xc0447e804b1925)) (q (w 0x22d60818207111a 0x2a9c4f18281124d 0x1f4634587d08503 0x15f42bf850718d9) (w 0x350c17f48c398d6 0xf646ad48c785fa 0x1c4455c86eb13c2 0x1ac21ecc637138a))) (q (q (w 0xe7e199839f049a 0x132c16582e314dd 0x289c3b9854f07b2 0xfb4000860910ee) (w 0x128c1ec42e38582 0xe04364870710ea 0x18241f682c105c6 0x10fc22142e38002)) (q (w 0x2d221eccab913c2 0x132e43b844384f6 0x39021cec5270739 0x3b44ce48cb86a2) (w 0x244e2588c7491eb 0x120249dc4ab1825 0x3404544818ad2 0x24662f889188117)))) (q (q (q (w 0x2c0a27fc67b09fd 0xfa465f493f8c12 0x17c62f8890e9287 0x3652083c4cf020d) (w 0xdcc4fd44cf8a8e 0xf1e07583c6921f 0x2792201cbb90805 0x29b43b149458bce)) (q (w 0x2ac141809c8ec7 0x17b443140ab8166 0x83e107886e8507 0x724445893d04dd) (w 0x387249ec59f172e 0xccc50249498d42 0xccc14d495382e2 0x25565bf8aa68537))) (q (q (w 0x19ec493827f0bb5 0x1244241427f8d12 0x25862f687b28907 0x1a2436c88ed0bb5) (w 0x259e2fc87ec91db 0x1d74211854f0e51 0x944484475d99b6 0x1aca4b6c3390722)) (q (w 0x1fa277c69309de 0x7fa4bcc00d0026 0x158c02d41ff9522 0x38c38649958d16) (w 0x26a6002883e933b 0x2cc24ddc5611429 0x4f448d446588ca 0x11845a4413b8276)))))))) (q (q (q (q (q (q (w 0xcbc1d2413d88c6 0x46438386f888c7 0x5cc08e882b11fa 0x1fb24dec5110a8e) (w 0x9ec2ea49c3800a 0x84420945d584e6 0x27c416e4211882a 0x32ca16ec2c505fa)) (q (w 0x14a42c849d98bee 0x279644888628b23 0x220a4f3c67b1949 0x19c24f8c5ef03c2) (w 0xb2c05d8a3f061e 0x169c37e86e90dbe 0x346c554802704a2 0x232410d40bb8b36))) (q (q (w 0x180418181c91116 0x222e627886e861f 0x7c42ee8057051d 0x10441540578bf6) (w 0x242470088cc9057 0x22661c488989193 0x1bac52a80f50231 0x1e0e0be87831cb2)) (q (w 0x1c5408f806b053d 0x37fc37486eb14aa 0x3fc07a88f914b2 0x25c19483210662) (w 0xca407f87830316 0x14d4577406b8002 0xc862f38aa8812f 0x18c2194c3891445)))) (q (q (q (w 0xe42132c26508b6 0x132a198c61b0e46 0x14ec54c44cb8a8a 0x5cc2ff842e8e2b) (w 0x278c33d80fb11da 0x1bb2217c7890c7a 0x135c08e82cd00de 0x1fcc1b580fb1446)) (q (w 0x84c30147238f12 0x2c041dc82670b42 0x198c35986af063a 0x190c688862b0112) (w 0x1b5c36c868f0d42 0x150421187231576 0x91c15f87f30ffe 0x12343b687bf12b6))) (q (q (w 0x201438a868b0912 0x15f423087890076 0x2c21d8581090a 0x1efc38a80088113) (w 0xec40287890016 0x21fa004c0891006 0x1052005c78907da 0x1d5438780e31c2a)) (q (w 0x1d0a044c63b0ea6 0xa02109c2e91052 0x252436c856d124a 0x384a140c7bf0c7a) (w 0x2014451821301e2 0x84e01d84ab09d2 0x18cc31e8c370ff9 0x1e942828c3e8877))))) (q (q (q (q (w 0x4740b38ca90b26 0x1b4c34780fd0236 0x2eac3358a248e2b 0x3f4631843909a2) (w 0x1c5429d85651a22 0x1ffc4a486890ada 0x84c3fb843b0fe6 0x1f34639443b80f2)) (q (w 0x236461687390636 0x1fcc402843b0ffa 0x1e410987f70bee 0x1f341988a2c8e2b) (w 0x23642cd8c2d13fa 0x17dc3f987ff0ffa 0x47409d80de8e47 0x1d7437d83690236))) (q (q (w 0x1fcc3ff83d91856 0x106c54b8d7a8df7 0x105a20dc6ed0eba 0x278239cc3d7152e) (w 0x2e43a086710b46 0x129408d854f019e 0xf6c20d83690a02 0x1a44560804907de)) (q (w 0x17dc03c87390eba 0x10141ed86fa8173 0x61c30d833e8b47 0x1d0424789e11236) (w 0x47457a80cf0a9e 0x1c841b4841b0236 0x1fcc3ff87390eba 0x29dc5618142867f)))) (q (q (q (w 0x168c679833f15b2 0x1c8c2e2875d0172 0x1fcc3ff87150d22 0x84c3fb87390ae2) (w 0x332a05cc5f700f2 0x2e41f4841508c2 0x1e42fb82130fee 0x10bc29d85008173)) (q (w 0x25fc08d817f0df2 0x80219fc0790fe6 0x28940da8599194a 0x40c19f41b58bee) (w 0x1e41f383ef036a 0x2c3fe86890c7a 0x1c52005c0b90ff2 0x326439887f90a9e))) (q (q (w 0x1fcc3ff8ccb08c2 0x1e420a8a691006 0x13242fb893107ae 0x1184251848e8173) (w 0x1354269817f02f6 0x2404032810101be 0xf5c05c86f70dca 0x30ac49887cd082a)) (q (w 0x1e42fb87f30ffe 0x2e64be82fc80cb 0x164a06fc2b70539 0xddc04a4101841a) (w 0x1cbc3ad8728812b 0xade2fc8ac0853b 0x163a19fc0851319 0x1be46f54369893a)))))) (q (q (q (q (w 0x1fe40c5809f01ee 0x6d41158a950876 0xf9c00583e907de 0x1ffc03c80651962) (w 0x200c31e85f50fe6 0x2fe2005c7f714d2 0x28243fb40658a0a 0x27e01d8a691006)) (q (w 0xd3a07bc7630b01 0x1fda0dac3e30e12 0x8ae1f388d9025e 0x14342bc843f0d5d) (w 0x106e1488060869f 0x1e22217c3730dd1 0x40c4de87f9170e 0x29a440187f30f12))) (q (q (w 0x1fda21dc7f90992 0x263fc843b0012 0x1fc40c5803f0af9 0x1fdc3fc87890012) (w 0x1efc0da45798876 0x14ec3bd88050d16 0x6d621d87f70af2 0x234c07d8a8f026d)) (q (w 0x15e42a087f8826f 0x1fcc3ff8489026e 0x2a542bc834108c2 0x62c0da88031526) (w 0x10ec3fb803f0f12 0x2600487f90fe2 0x4de15d85ff154d 0x1fda04fc09f0fe1)))) (q (q (q (w 0x2429d85631766 0x1e4109800a836b 0x6d414085fb0ff6 0x1f643c487f10012) (w 0x2e04f88050d12 0x84e0048b0514d1 0x2e3f883750015 0x1ff43c481e11619)) (q (w 0x2e3f887d90016 0x1efc4018d7507c5 0x1a2c00485630c86 0x158c11588aa8503) (w 0x1ff46e7868b0012 0x29407d89528457 0x1efc505836b014b 0x158c3c487f30ffe))) (q (w 0xd063f8868b0012 0x88c0fac05103e9 0xac430081c50436 0x10ec11587fa8877) (w 0x18cc00583050682 0x1ff2115c2810c8a 0x8ac140c7f706ca 0x115c7890fe2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(2,2072663),(3,1176501089039917271056484411686916),(4,15033860148),(5,105565197238324),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(17,29139205824517),(18,11953958589105986699334),(20,17047003262),(22,515044718533180521813973803150),(24,1182057924753260983506807394971399410128404484),(28,2150098845719594974884076846260246),(29,118209580621876),(31,118209580343348),(36,468418346275381273),(42,8523368657784918950023),(43,71939609694261269792940167),(45,9076798002144061571207),(46,140203236565127),(48,26391030824985),(50,130306959990909),(53,4685950429613403643929),(54,238713322386694149),(56,68912756696696125531791401),(57,292768064733552672),(64,563005483926134801),(65,68010194790009567702106260),(68,171520758116787438012234715197076230316050),(69,8301958159064376705157),(71,2150098845718820081017596265275398),(74,572010483352567837),(75,1139528916379541661),(76,68723033743380),(77,53329065615382),(79,105565196902452),(80,8302007728900203356305),(81,68723033743385),(82,4612163436276135477273),(85,62871743399174749788635270),(90,2150158270771006118225883240243209),(92,47833453936662),(93,1182081070102621274382749052140319357108658182),(96,4161183769),(97,16040190086),(98,6936696433976968110220),(99,127008962699471),(100,4362510361),(101,7748474768760792842387),(111,102266460979345),(112,262463237744544753136515039236),(113,1787965337627672585),(116,68010268698602297355378833),(123,2535541388632694783153534759567392),(128,68010194857552013616144466),(131,218259367059460),(134,495452590436827177),(138,56826191981866680032894997),(145,4501284810151336230941),(149,1013431426019131444),(150,1139510222869782592),(151,1108009218291196102),(152,1148545462288638128),(153,292768064666312729),(155,1148544912532709545),(157,572025874367619093),(158,69827377635407),(160,562979093835128857),(161,1842030525603495980),(162,76473007712840831697797300),(163,609136020754362200886062203014),(165,1062975421308903557),(168,66498963579883003948712076),(177,1139516820744904864),(178,1033125767164584837124),(192,122406174350330066272141318),(193,58830784634918),(198,1112492474403037348),(205,172881056695185275556332245608118544809988),(206,2150098844208105591415719610859524),(207,3837386693622905561120),(208,216060880781411),(212,140200686117036),(218,9408843879268982620185),(222,1040457422635385037),(223,7181492294),(224,722988418703555085364703068164),(232,810742502202318980),(233,1026915284316102788),(234,465521675725580317569332691084),(235,455616342612931225477283119236),(244,144296673057056455053546659013461293719558),(249,95668787273862),(250,126455515504777),(252,2398355985748044619813),(253,3984965149814423855109),(255,3837147973154230288420),(259,47833453936665),(261,139103322169540),(262,122602459422802),(263,628949710843938551177476055065),(264,11953958589105315053572),(265,1148557009173774388),(266,4990022472863264538348699643019289),(271,20771337599837721755763337266649415684),(277,9408915964359536443444),(280,307041168638452088749129302044),(284,572010484829044761),(286,139102986395829),(287,126457663250599),(288,9076811514592278274198),(289,468427692728123400),(290,102266259734690),(298,118761350340756),(299,105016045478050),(300,1067459227310989472),(301,851279296895164548),(304,918838238302544004),(306,138554371768461),(311,8560158544446459527332),(316,3355828239),(319,631425288912419899384035377314),(320,8486466143187060031513),(321,138553901154409),(326,98966516703367),(330,4362461201),(332,103914653884478),(333,562985690569318417),(334,2576168109073645555594934409068610),(336,17614096554156082120614521895129235460),(338,1071986468787331217),(340,119687567288490561699856416),(342,71939646596776407676010630),(345,1787965337627713540),(347,43985163067417),(348,123709756571796),(352,57181517570055),(361,88512363937812),(362,257511175171498902040569094152),(366,7121271962747810267156),(369,38388006958739643840520236),(370,8052379075887457743594241323638805),(372,123709555318944),(373,59927746158624),(389,3763527633344072458260),(390,120960776052883),(391,8449478080004202217634),(393,756683903913345044),(394,1139534415481471191),(395,69823350874134),(396,9408852908468806017232),(397,110621361542676137166618694),(400,59380540940356),(404,8523235353),(408,4686036001857030864941),(414,53327991848977),(415,7674624745370176069774),(417,495453140527947798),(419,869298643609600157),(422,74357719601440902301991080),(423,563017030140936269),(428,139102986444973),(431,139102583783488),(433,463926291520200745),(434,56630687834137),(435,77078282130749907755303060),(436,8302034753247350358161),(439,262463238002884740209696759812),(440,122106193731489567527477280),(456,69827377856572),(457,17047216301),(459,1031438677635891369),(462,139103053660256),(463,563017027993190445),(468,56629010014249),(470,56628070391816),(477,68009198652320438912565405),(481,80273342496835),(482,9408307908583805730841),(483,68916889132202542184530077),(484,35735805804561),(485,10939777129),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,572025879132741702),(494,1459221259950268420),(497,9408979023552426246306),(498,125358017388676),(506,262474421489161483201370275844),(507,1148544913942167758),(511,117661570228358),(512,963856087936049173),(513,631418941572179507526985990278),(524,69823350931504),(525,97309530816537),(527,5387052824446863155220),(529,15053020595190753755202),(531,923326993851793540),(532,2150175605558333572395268149657604),(533,8523409190731657134287),(534,932334193106534532),(535,14352044306644888666156),(536,3837377684776531107872),(537,986377388634980484),(538,1338760365869130634451910846971913),(539,119860593524899),(545,572025878461538351),(547,6014201571313411670041),(549,121510062096436),(552,139101979844796),(555,139653010145321),(561,562985691106377760),(562,69827377619015),(564,38387453479846891496267846),(566,1148557006153883817),(567,123709488013469),(569,980486898419940576772554489885),(571,963869286773473301),(576,1148536666665394383),(577,8781663611061588770958),(581,391851653038546966),(583,262472305868950137102397882384),(585,6641476400826376437781),(588,117659824807988),(596,1801492083522560018),(601,311992023466418580665611681858),(602,77078245480472634096861318),(603,21442624430087),(605,1139538262832316561),(613,572025878663061551),(614,35738289045529),(615,85768417280087),(619,2147688455),(622,609133602681357510002217107588),(623,999917878962077846),(625,118210654535773),(626,8523259929),(630,127008962273404),(631,68725852823612),(632,9335079445721628950732),(634,8818611144054810575064),(635,69826371133505),(636,38487470710809),(637,69825498677277),(638,122608030015634),(639,77078282306397989200248994),(640,51682885181459),(647,53331481591837),(651,1139509668617052184),(657,68916741657328593749074052),(662,77077323008161508278665268),(667,4990022472863264538348699038982152),(676,69825498677327),(684,869298094524833937),(694,1013429776953016372),(695,1139548160517578940),(708,869299194304897169),(709,262470492037476332790977060868),(712,1013431976445870237),(718,981897982156013608),(722,69823350874141),(723,722988418740655753939327975428),(724,1044961022799651021),(726,468430990658830343),(727,137455463973027),(728,3984965149812410785837),(729,1946361864),(731,1148555360443310255),(732,58337681351883070110957725),(739,105562780213273),(740,21104030009139818081447655068085469228),(743,262463237486290336104581316612),(746,468430990793498671),(750,1071984270166769830),(752,60480052568105),(757,486445391383175204),(760,56627600588825),(770,68726724976693),(775,8707908163813708087502),(776,563003286043729945),(777,68723436593188),(778,468429893093924934),(782,1639370194458083372),(783,1639378441399271468),(790,65894242622850078675615876),(791,9335097462319832858797),(792,1135037413527748780),(796,1648378493358686254),(797,1648386740299874350),(806,74357461319989076585472166),(807,1144045712428351662),(809,38388006918186353922916405),(811,139103322169477),(827,631418939911468078903471800345),(832,3837377657284981997573),(842,2150175607069564678944540112306220),(850,9076816018191838306482),(852,19949194611138482535448580),(853,16980295843),(860,9076870067984973611171),(862,314468808874110320605791567888),(867,35735805804552),(869,4686022491057880162372),(872,69826371108911),(876,140203706269886),(877,5111741694122328030623350656352413),(879,1751936540138848260),(880,8523137049),(881,1769950938648330244),(882,1787965337157812228),(883,869298093920936096),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,76472860107349298318172246),(888,572025878663061566),(889,1067409743313969188),(892,19949194611137382822494212),(895,3252517),(898,3252519),(899,6308945939),(900,140204712845519),(901,14352044320389790793794),(902,1783483730447679532),(903,14499618272979467206722),(904,1819512527466643500),(905,139104060448956),(908,495453140528119846),(909,262462633392378466706752110620),(910,8523620377),(911,454899300049461268),(914,3252549),(915,3318085),(917,1013431426019033128),(918,3837377660034163744793),(919,14942340130748496445506),(920,14610298737421724516418),(921,1787978535861379090),(922,3285359),(923,68723839246372),(925,80273342496875),(926,1026900988382969956),(927,864771401797632064),(928,262472305979671133941301526556),(931,1134987379439861884),(932,1143994578694602878),(934,99515802632216),(939,963850593599782998),(940,1035908187637710950),(943,80273342496792),(944,1008886589873487968),(947,1062963875161890992),(948,657604719426961424),(952,47833453740057),(953,56630687809558),(966,22541666271249),(967,631406847849362325410199158806),(973,262474118076930293647676858374),(976,1026938374059794518),(981,140204712960188),(984,9408839394919600980130),(987,20771398479259925572409339057071931438),(993,69825498677273),(994,49268339303744456398020633),(995,3984965149811403989012),(998,468429891281559557),(1000,140202833797270),(1001,5839003701),(1007,3984965149812410720297),(1013,1139540463197888669),(1018,3837377668281373466665),(1024,6912925761),(1028,38387896273771601955930159),(1034,572024229798355023),(1038,7268503610982702424105),(1040,5839003698),(1041,562985691710398496),(1042,1071984270032773325),(1045,5838544903),(1046,8560329651539981877273),(1047,468412845562855429),(1048,8523538485),(1050,4026966036),(1052,69823350931488),(1057,314474552821518694062750154812),(1063,5838888967),(1068,554003234286264358),(1072,2251609936497483573855380341899308),(1076,6510272577),(1078,468430992672546863),(1080,62871706577752443885592712),(1081,4362567709),(1082,56631157776466),(1083,69827377741886),(1084,8523849822),(1085,1148524020670759074),(1086,130299040931876),(1087,53332152991769),(1088,9408879931164470018088),(1089,468430990793293846),(1090,56631157776406),(1091,8523849825),(1092,51682885287958),(1093,139654889177175),(1094,47830903496724),(1095,17282012711237326575327518455906025508),(1096,56630687637529),(1097,140203706269907),(1098,8191327264457341681798),(1099,8254898198),(1100,8523595798),(1101,51682885394454),(1102,4161183766),(1103,5838979125),(1104,122105418783588687511167017),(1106,712771),(1107,81915562631190),(1108,17114833059),(1109,495453140528439366),(1110,140204712886460),(1111,15435898904),(1112,89618654240868),(1113,105559626350625),(1114,391847254589407257),(1115,1148557007965921461),(1116,4058752127208035762239),(1117,1139538264443338948),(1118,572017632124526614),(1119,1139548159443738805),(1120,833265441161150488),(1121,2535563673064706714421764238442528),(1122,69827176415297),(1123,10847144909993683369990),(1124,32038969428721474224758790),(1125,869294245831614633),(1126,3557064724),(1127,139103590645948),(1128,139104060145843),(1129,262470492037476332793191841836),(1130,103366442524819),(1131,1130522268155822230),(1133,468429890140667909),(1134,16980025501),(1135,76473265944738765915865238),(1136,10134634629),(1137,7563957791726800871560),(1138,9408884439714182652111),(1139,69825498669118),(1140,9335065933273479381197),(1141,140204712927420),(1143,571992889958408224),(1144,563017030140600349),(1145,69823350849574),(1146,1044961019980849285),(1147,274854729019115366590001463342),(1148,69823350833184),(1149,8781713125361339580508),(1150,17593863946245),(1151,9664012297),(1153,68009752068149049088393352),(1154,115461875015701),(1155,69827377741889),(1156,4026966052),(1157,563007134804353069),(1158,572010484829143110),(1159,35737282281494),(1160,4161183782),(1161,9076811514592278274183),(1162,3837377660034230853670),(1163,69823350874150),(1164,463918594938707993),(1165,69827377725500),(1166,1139548160517480621),(1167,140195182403647),(1168,122609909424262),(1169,8781695134059420057773),(1170,130857454665901),(1171,1148555905367113890),(1172,1071984268556165296),(1173,83015275585544),(1174,95668787273879),(1175,9298230997419579277484),(1176,454902049835130905),(1177,51683154124822),(1178,184665178586136593),(1179,8191327264457340993574),(1180,563017029805252677),(1181,123709488136340),(1182,8560329707622189408425),(1183,4095636594410358423596),(1184,130300517498972),(1185,53332153065494),(1186,3800484196624749502471),(1187,57181517258799),(1188,140203236532443),(1189,562979093835259945),(1190,869298644079460514),(1191,851279847053607069),(1192,1139538264443338916),(1194,9408884439712974512290),(1195,1148547662855143593),(1196,71333560125763489279221905),(1197,9408947485158948569250),(1198,92368640614409),(1199,9261238420729274294334),(1200,126454307037212),(1201,864776896871931929),(1202,69825297104947),(1203,138549740404841),(1204,122602056810528),(1205,7895855029175781105673),(1206,69827377405997),(1207,89618654216292),(1208,7121271967702995574920),(1209,118761014583444),(1210,3557081110),(1211,118761349423125),(1212,11275493513),(1213,1044961022799282309),(1215,22542136057878),(1216,2147688456),(1217,238708374114467845),(1218,89618586804285),(1219,62870636653085369849487502),(1220,68725651243059),(1221,563000534983155732),(1223,47833118089236),(1224,8117513256110117003314),(1225,454892702174330905),(1226,9408852906269715611783),(1227,4362510374),(1228,1108009218291196054),(1229,292766963879583761),(1230,262463237744553761984097697801),(1231,127558718431395),(1232,544758903117204174813905887268),(1233,118761685811348),(1234,562985690770677785),(1235,66498890018109782437937286),(1236,139103657705574),(1237,9408979023552426016954),(1238,130857454641328),(1239,468400752277372953),(1240,69825901289497),(1241,4058752127208035762198),(1242,58337681387915715420618897),(1243,77076142290422957662797969),(1244,9408708773487171616928),(1245,1013430876934693071),(1247,869298644079460476),(1248,869295895300382880),(1249,92367298945064),(1250,314470321470415540720478142508),(1251,14499618259234564980780),(1252,8523849815),(1253,1013427577928990736),(1254,1013428677844263072),(1255,1148544913472037026),(1256,9076870067985173766183),(1257,1144052852139483223),(1258,1010196854899879905402200621122),(1259,436884902143983641),(1260,454892702644117512),(1261,139105000005820),(1262,9408911461310067622054),(1263,1022420481855627428),(1264,69827377856604),(1265,140204511650014),(1266,9298194909239468957721),(1267,9261373541367915528231),(1268,127558852305022),(1269,8707800057628622971040),(1270,1040457422433992870),(1271,468427692124217361),(1272,56629546786838),(1273,495453140528324646),(1274,130855843790957),(1275,60480052568102),(1276,66497856797758229383905413),(1279,9408947493955041632418),(1280,1139534415280095380),(1281,1139516821281816738),(1283,69827377872958),(1286,1148553159808868374),(1287,4361203391989789400602839052197981),(1288,9261373541367915528358),(1291,1148541614803321039),(1293,138553766936681),(1294,8389140509),(1296,139104060145821),(1297,4161159193),(1298,55531914207237),(1300,7047444454062500708488),(1301,4612172464368527310884),(1302,2150190453584585897409895756611588),(1303,723016526376655785801453731844),(1304,12012994585),(1305,6510092348),(1306,72241619747713540456177789),(1307,1148475086497046553),(1308,125358822563987),(1309,53332488708128),(1310,8523595801),(1311,4160954387),(1312,572010485097168925),(1313,6510092336),(1314,7121258459653295325332),(1315,963862685744283673),(1316,108313439338637),(1319,468430992672604201),(1320,8523726945),(1322,14942159953224739758086),(1323,981897982156210240),(1324,8523227183),(1325,47832111587335),(1327,8523595835),(1328,22542136057863),(1331,120960776290325),(1332,139102583685172),(1333,68916889231285583149793437),(1334,8389484636),(1335,68726054076475),(1336,68725651243067),(1337,68725651234845),(1338,9408965508355497582782),(1339,69827176046639),(1340,69825296998447),(1341,3837386691975114801231),(1342,37480722203628425615786028),(1343,1148545463832068262),(1344,32038895664264827462058000),(1347,2751725593),(1348,8486367012867899990041),(1349,6509895705),(1350,468430990793490473),(1353,563000535318634528),(1354,68725651284027),(1357,468430992672219143),(1358,563007134804754509),(1359,139103724937380),(1360,468430992672809039),(1361,869298644079050780),(1362,12818202662),(1363,1148545463832150192),(1364,486445941273698372),(1366,980486898419940586668159139869),(1367,468429892825489444),(1368,15089733919008555704326),(1369,8523702366),(1370,137455464013987),(1371,69825297129531),(1372,57180846399558),(1373,140203236507838),(1374,59380540940324),(1375,120960709066900),(1378,572025876515348512),(1379,4021858637960634998792),(1380,108312969494662),(1381,68723839295520),(1382,468427692124086289),(1384,468396903785209861),(1385,269902968640626434001976442908),(1386,110016861820443818581393452),(1387,1148555359436914878),(1389,4362485785),(1390,140204712845475),(1391,4362469408),(1392,69827377766462),(1393,9297974246605583335548),(1395,2147688468),(1396,9999482905),(1397,53332622827552),(1398,544759510679549845812714504325),(1399,990910128676315293),(1401,7181320242),(1403,8523726907),(1404,3355754521),(1405,314468809833471633322033012780),(1407,869264005636980760),(1408,269902968788186869195566759980),(1411,14905446628855839596585),(1412,981902380337037398),(1413,9408947493957323702462),(1414,4362387481),(1415,1108007568553853078),(1416,21103644601263457654040081686669410348),(1418,562985691710226461),(1419,999917878961684551),(1420,1026939476390346884),(1421,126459139391593),(1422,6912983127),(1423,9335178503470605254818),(1424,9076798002144061571218),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1430,563003286043754525),(1431,106115355779234),(1433,129757943210147),(1435,1130504673687797908),(1438,99515802632220),(1440,572025876515299353),(1442,896315842521899142),(1444,69827377872990),(1445,66498484090639526938181777),(1446,1148555360443285679),(1447,17114833101),(1448,468430992672677956),(1449,584376917884796147473245946020),(1450,436893149622231072),(1452,9076798002144061571143),(1453,130307430326404),(1454,468430992874135631),(1455,6510207008),(1456,3837386691975785865248),(1457,56629211316271),(1458,17614360195764927892965315670062546948),(1459,1148536116573659259),(1460,515045322516465976012119834758),(1461,454896551270432809),(1462,2150170653798176453410861072367660),(1463,9408902454662783434928),(1464,170158797841034064484128716721079984373764),(1466,563017030878896181),(1467,119859250946199),(1468,53332622385169),(1469,60480119693319),(1470,139105000005852),(1471,1148544911525945506),(1473,9076834035889151336582),(1474,119687567256963715040862274),(1475,53332488675353),(1476,15436415081),(1477,81915763957768),(1479,68915560935102388437680260),(1480,109413085077638),(1483,1044961022799421613),(1484,53332153073696),(1485,9371702642014968676377),(1486,129757876101284),(1487,1108004270018969750),(1488,815243901531111464),(1489,563017030409134125),(1490,126457864577158),(1491,101167217795100),(1492,140204712665245),(1493,2150168177918503742550628370685956),(1494,47834259308569),(1495,119860593524760),(1496,51682885484566),(1498,1013430327178879136),(1499,9224480049372071608498),(1501,120960776290437),(1502,7268863942938726662278),(1504,436884899660742676),(1505,66498668558093459783843974),(1506,140202632265903),(1508,29139004497942),(1509,8560050449808729710601),(1510,563017029805056045),(1511,29139205857305),(1512,6510329873),(1513,563000534513369133),(1515,69823350833177),(1516,69824827367449),(1517,292749920375586836),(1518,1013431976714305681),(1519,1148548761964372158),(1520,140202833731774),(1521,68723839320093),(1522,139104127328388),(1523,1139548160517439645),(1524,12818202649),(1525,103912372183072),(1527,810733704968315012),(1529,139104060186781),(1531,139104999710877),(1533,8302025742748419883142),(1534,69823350931481),(1535,1062972121566273712),(1536,1148557008301646014),(1537,123709890871459),(1539,144296838723706290206013813650359027146756),(1540,2150158270771006118245676664365097),(1541,9261373532570748764310),(1542,77078319204407881946759340),(1543,184663529318678545),(1544,138003474841748),(1546,1013430876934627488),(1547,53332622835737),(1548,1139538264174731440),(1549,1013431976446140561),(1550,139103322169492),(1551,55528894308372),(1552,1013428677508628637),(1553,454892702778236933),(1554,3837386660635610390535),(1555,56628405936150),(1556,454892702778335252),(1558,56630687506451),(1559,68726724984891),(1560,69825901322327),(1561,1049457474527338644),(1562,495453140528414807),(1564,47830433693704),(1565,75318694191124),(1566,44131105681782113009082390),(1568,126457663250575),(1569,1148538315932745878),(1570,1324114371378741267),(1571,51682885287961),(1573,47153494017794982931603477),(1574,74357239914028594649227399),(1575,1040471),(1576,1026939474309972100),(1577,76170222544800060187263008),(1578,572010484829003801),(1579,69825297104934),(1581,9408852905719624155286),(1584,69826371084375),(1585,6107619353),(1586,69826370846742),(1587,2576128491667288936085707345477676),(1588,47833118089224),(1589,53332622811168),(1591,252559716987521837668862312452),(1592,262463237744553761983627837444),(1595,67625804152854),(1596,72240992499850645983035528),(1597,1008926177124515936),(1598,262470492037476332790507159556),(1599,1013430876934512785),(1600,468427693399597124),(1601,563003286044024861),(1603,56631627538473),(1604,495453140527923222),(1605,12818505781),(1606,69825901010991),(1607,8523427195233286537380),(1610,32947139744644019507281964),(1615,47832916992025),(1616,51682885648409),(1617,2576175541549621358745259415650348),(1618,9076870067985174806567),(1619,47833118220313),(1620,1013431975908999325),(1621,9999654948),(1622,140203236565158),(1623,4612140932571314167849),(1626,13745371881480),(1627,68725986926624),(1628,463922444504473625),(1629,572018181947047958),(1633,1148555359906750654),(1634,292763115857379348),(1635,11208220697),(1637,51682885550105),(1638,47831507476500),(1639,69827176546369),(1641,499956188252192790),(1642,105561505751093),(1644,571992890361118765),(1646,4021858607171692167176),(1649,140203236565190),(1653,1139536614571647133),(1654,5839142919),(1655,238715522013962260),(1656,140204511649982),(1658,495453140528185385),(1659,2662693),(1660,9335079445721897435324),(1661,129757876101316),(1663,626467786025566774630070681732),(1665,1148543810201763864),(1667,1819512527936544812),(1668,1076479072627450006),(1669,1148544911861424294),(1670,9408708777335999340706),(1671,9408708771837098868896),(1672,981897982156111924),(1673,67623992074276),(1674,14905446628856040955950),(1675,6198808639032118452264),(1676,563000534983155748),(1677,468430992873914404),(1680,140202632265839),(1681,15944596504596),(1682,47830702170132),(1683,562985691710447648),(1684,79169199546392),(1685,77076142272404161777909920),(1686,102266461036706),(1687,47832312815641),(1688,14315123785353289572356),(1691,1148547661311639727),(1692,1139531664957227170),(1694,4612109407376003186714),(1697,10847144917140509089798),(1700,490925348289396781),(1701,1013431976714690720),(1704,7121298999747663904928),(1705,15944596504593),(1706,9076843046387410395302),(1710,1139536614974103716),(1713,69826370846771),(1714,139100570427549),(1716,572024227046481959),(1717,252559716987521837668862337028),(1719,1013431976714281105),(1724,574473998380395573308752715798),(1726,1112516666678870180),(1727,2150190453584585906418744278794244),(1728,722987208486467894123423760388),(1731,76775497444674020832575662),(1733,307041168638452088749129244700),(1736,139103590703292),(1737,117661570228367),(1743,51682885386247),(1746,8707876633667238756512),(1747,12415574057),(1751,126456722956352),(1753,8264843959344669401113),(1757,238718270792957957),(1758,85768417058849),(1761,15302197353),(1767,126455917649972),(1768,6913007703),(1769,126459139350633),(1770,15436906601),(1771,15301681176),(1772,15302156393),(1773,124809201172684),(1774,139103456428220),(1775,436900845666435081),(1776,2150185501824687082370019671310342),(1778,1139532215585407016),(1781,22542136057876),(1782,85768416796696),(1786,125357211328576),(1787,139103053660188),(1788,121502545141785),(1790,1139531664151920802),(1791,14905446628856040898589),(1792,262463237855265752723526688774),(1793,125358352932996),(1794,8560329651540653170713),(1798,125908712800453),(1799,436884902144081945),(1800,47830903496711),(1804,69822545518633),(1805,17614238568165740544017971682778382365),(1808,55529364168745),(1813,436878302859436054),(1814,56628405936153),(1815,76472675329111253364154409),(1816,1182079708640136682583808553542768724264763396),(1821,869299194305093801),(1822,15944596504584),(1832,47833118089233),(1833,47830702170120),(1834,47831507509273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa063f882810f11 0x197c30b803f0d5d 0x1a8c3508d2d0ada 0x158c34586d30d1e) (w 0x8ac10988030502 0xfe00580090f7e 0x200c5038cd3040d 0xec3fb8a690206)) (q (w 0x1ff401f880506ee 0x133201fc7890fe2 0x15b41ba86610522 0x27c40289490c7a) (w 0x1e24005803f0bfe 0x19da005c0090fe2 0x1e9201fc7fd1b9e 0x64c0ca81190926))) (q (q (w 0x14b407d809f82ce 0x84e402800909d2 0x1ad4049813902c1 0x349410383e70906) (w 0x1a3c1b5861702d2 0x27fc36986d90cbe 0x14a432185650f4a 0x1efc282844b0256)) (q (w 0x24e08180090016 0x12442b2809f0b25 0x1f6204fc0090016 0x1efc01f8079139e) (w 0xfd403c8d428257 0x1b8c25184390e06 0x222426a84d11a22 0x14ec2af81b50e0e)))) (q (q (q (w 0x47447e882b0256 0x27c00487f30ffe 0x40c53488030126 0x201400582130fee) (w 0x18ac1838d2a8257 0x15b4688865f026e 0xfc5bf89490c7a 0x243df812b02ce)) (q (w 0x29a44018093013e 0x2c10987f70206 0x1a2401f4009900a 0x2c10987f70012) (w 0xec24c4009900a 0xee24b83968017 0x263c4800b0011 0x3a2005c0751969))) (q (q (w 0x32ec623403f8a52 0x11f462040938206 0x2c42278090813f 0xd4412b82891452) (w 0x92c4304091929a 0x239c52f8c6b0afe 0xe8c41c84f714f2 0x7fa058c37d02f2)) (q (w 0x95c32f40e983b6 0x159432184910db2 0x276c28d852b1612 0x1a6c3e48b7d0c42) (w 0x4e61bf8c068257 0x2aea0dac5651a95 0x7fe671805d1242 0x18f42cf85fb0699))))) (q (q (q (q (w 0x25ac1d642138d12 0x22115c291057e 0x17cc41e4257929a 0xd6c20088348503) (w 0x18843894341863a 0x30445fb434d8682 0x185c3ef83d5072f 0x334200852f0fd6)) (q (w 0xd3441e87a11852 0x180a1a6c2c50fc2 0x352c33084790bc6 0x3544584828b0922) (w 0x19cc34e82ab0dce 0x37746fe823d0c4e 0x149c38988bf119e 0x58e0b183550f92))) (q (q (w 0x2c2211ec0fb0015 0x22145c51b0a56 0xd061a0835586aa 0x20d21fac4411271) (w 0x25341a3800908ee 0x2c2221dc31d0f92 0x2b8a220c55f0aca 0x1f544a68a4511aa)) (q (w 0x128c044444b8606 0x134c616846b0d92 0x79410389b309aa 0xa0c1f681030ee2) (w 0x1e74419886710c6 0x144e9444f800a 0x7bc0f6844a88ef 0x3ac69287b883df)))) (q (q (q (w 0x1e743ea8a45019a 0x1bc61c444b800a 0x59c1db8aa301aa 0xdac0258c6f11fa) (w 0x2ec426a8c470e0e 0x171418181f71066 0x364a241c79d0206 0x1b7414784ff08fa)) (q (w 0x11dc344838f0c96 0x9a415184830a76 0x13240f7844b0466 0x7be22780050faa) (w 0x348a147c0e515c5 0x1ee43ce844b81f6 0x242227c0cd01d6 0x1df402f8a29006a))) (q (q (w 0xd4c3ea878d023a 0x5a407d83ab137e 0xbbc178879d1546 0x112a01ac44f0fda) (w 0x288c3ce4091819a 0xd4161836b0757 0x104c2b08b58806b 0x130c28c83d50022)) (q (w 0x1e427489730982 0x19e43ce8a8b10a2 0xf9c326444b8d0a 0xf545de8931137e) (w 0x113e147879d0986 0x161c4da8d530ef9 0x14a400887b9089e 0x113e3ce87d50a32)))))) (q (q (q (q (q (w 0x113c5e18e551545 0x1312227c28f0f3a 0xa3c227852507c2 0x21146fc8850889f) (w 0x13ac5dd44778f3a 0x784431844f08ee 0x211408182ff03b2 0x1d1c161885b0896)) (q (w 0x19e4341868505a2 0x2d92225c79d051e 0xbfc124838101ea 0x7842f883ad10de) (w 0x194443186d500f2 0xbd44df82690bf6 0x112c0e788f50296 0xb443a3801f0756))) (q (q (w 0x19e4161867f0d06 0xa3c3ce883310ce 0x2a8c2d9879c803f 0x259c01a801f05de) (w 0x1e7403c828f0fda 0x313400b401f8fda 0x244178414b9226 0x1a3443185f10356)) (q (w 0x1ee43ce87ed0cf2 0x24412a43ab88de 0x11bc3dc83ab0296 0x12ac00f879d09d2) (w 0x2461218472803f 0x21420a5cb2f076d 0x1fb400f879d1516 0x1fb472a879c803f)))) (q (q (q (w 0x52a1d5c01f108a 0x24d43be414b8faa 0xb3c0a58167031e 0x2a8c3dc80eb05de) (w 0x7c42281030756 0x7e3ce87ed006a 0xd62cf85fb172d 0xc420a5c4e91769)) (q (w 0xc4634c82cb0702 0x25fa1d5c84f14b5 0x2446f580d50566 0xe92048c07902fe) (w 0x7e448443b78316 0x112e1c28d6a83f3 0x173a1b3c3670011 0x2eec39f444f859a))) (q (q (w 0xec436d430d861a 0x79452c827c88e7 0x9e61c382790c6e 0x131a13ec1930b21) (w 0x11de28286ad103a 0x35fa23eca110db9 0xb1444e82ff04e6 0xcec28889888907)) (q (w 0xcec3c044938282 0x131e19d83908933 0x53a266c2bf1205 0x134e1ab81d583aa) (w 0x2bb227bcb1f0011 0x1a743108b5b006e 0xb8227fc3970d3e 0x14b619c839104a2))))) (q (q (q (q (w 0x7e42281ef003d 0x17220f7c0051075 0x34541b8456d8a1a 0x33423b437191de) (w 0x11de0d98a2b0f8e 0x26820a1c3330285 0x141465745798366 0x59c5cc45798af2)) (q (w 0x18f433d8cc28b0f 0x16664a781588b23 0x168e31f83f90bb9 0x39616880e505e5) (w 0x20d229ec53d1265 0xfbc26a45c9865e 0x113c18041118222 0x2f7a1f7c00105fa))) (q (q (w 0xcbc0fc444f8c92 0x26dc68689b483f3 0x17761bb81f88b9f 0x27a2316c0110c59) (w 0xf3c3b087570472 0x345c3f6463f87ce 0x291c41d464b8fb6 0x194607d86c68c9b)) (q (w 0x2892339c1d914fd 0x19de17e83ef0cda 0x19bc1668ced0df1 0x5c31646998002) (w 0x29640fe879a8c5b 0xc7c47c811f0656 0x62c1bb88f30742 0xc7c3cd41fd858a)))) (q (q (q (w 0x1b1e0b38ae68d6b 0x333236dc3751045 0x76c000870d05ca 0x1b76162810305fe) (w 0x1b9e19c8d490d61 0x1b76162894b0db9 0x10ba37bc2e50e19 0x5c43ed442f86da)) (q (w 0x1c561a980088df7 0x2382390c5670b39 0x313c3f0400d801a 0x1ca670684be8e47) (w 0x2d408e47398e56 0x118407d85410232 0x1f7428886110b02 0x2d60bf850f0fd2))) (q (q (w 0x22dc39885051475 0x474067800901c6 0x3ec5af81191792 0x5fc28780b50fda) (w 0x1fbc3f487dd0f0e 0x1ac4165871a816b 0x3c450682fd113a 0x22ac0f283e71886)) (q (w 0x18943f28b1b13ee 0x91c1ca87e90c2e 0x1b5c1b587bd0f62 0x1b4c31989e30fce) (w 0x31c20f2c68b0d42 0x3224165894504ea 0x288c51f816111fa 0x166c3c3817301f6))))))) (q (q (q (q (q (q (w 0x5863f487dd0bce 0x5241798a310f0d 0x5843f281cd04ce 0x48415a8357048e) (w 0x140c3de87b10012 0x1f9c36b836b0962 0x1a84369863313c6 0x2ea43f681e50d16)) (q (w 0x3043c341218f46 0x1a8436b836b0242 0x63c4ae41218d16 0x47408c80cd02b2) (w 0x2343c380fb02e6 0x5263de87b106ae 0x3340b381190f0d 0x3c45bb815702aa))) (q (q (w 0x197c312860282ab 0x58623883f91246 0xbb43b5833d1181 0x240aa825d010a) (w 0x58427380f1113a 0x1b4c36c867f06d6 0x5242ce86431126 0x8dc34583950242)) (q (w 0x1ec415a87a306ae 0x5cc3c341218f7a 0x52628284850b02 0x1b4c32f868f1281) (w 0x190c299859c82ab 0x1a2c3f6814902aa 0x1ec415a8ba90a0a 0x1e8c09085210f7a)))) (q (q (q (w 0x63c15f88708243 0x15fc242895d0293 0x5cc07d811d00be 0x15a42b3859d0f0e) (w 0x2d43d181210a76 0x2c740f441218fde 0xe141a787e90fba 0x135444482fd0cce)) (q (w 0x226c6cf84d10a7a 0x2ea43f68547021e 0x2d43d181210fc2 0x19f426140b58fde) (w 0x1bc06c811a8243 0xefc1a9830682c3 0x159439541e5877a 0x1f8407e800a83d3))) (q (q (w 0x1e1c3b587e309d2 0xa140ff4275816a 0x2e246e18cad0426 0x53c72987a283ff) (w 0x21ec1c68263026a 0x1cac60841358f7a 0xcc09a8be11986 0x25e4026807f005e)) (q (w 0x99405980af00be 0x18f44aa82a50bf6 0x127400287871292 0x1fbc13a82bf032a) (w 0x1f8c27487e10f7a 0x28dc3f34033816a 0x1f843c381ff0066 0x1fbc05a87e309d2))))) (q (q (q (q (w 0x31fc0f485948067 0x2d43f1849d032a 0x8f43b540b58fde 0xce0198787016a) (w 0x230400440b58e46 0x2e240638dc2826b 0x2a40298ba4829f 0x2a604f8085130e)) (q (w 0x7a624385730539 0x1672058c54d0161 0x2d3c39041ff91c6 0x1a2c3de870907c6) (w 0x996237800884c7 0x22052c3750149 0x125c474427581d6 0xd4e2a18aea853b))) (q (q (w 0x15f2168c2d10011 0x19bc373438d8a0e 0x3ae075859888df 0x3312258c00510cd) (w 0x344a261c17d01ae 0xbac1d28b750492 0x258c08c45038656 0xd761ae80088ae7)) (q (w 0x220e1c1c30011 0xbc400442ed85da 0xbbe177800885e3 0x221a2c3450011) (w 0xbcc004435186a2 0xbd617a800885e7 0x22077c2d701dd 0xb9c00440e781ce)))) (q (q (q (w 0x3b6076800885cf 0x22181c3030011 0xb3c00441c7838e 0xd2e1a58008859f) (w 0x220e4c1c90011 0x73c00441cd839a 0xc1e16b8306839f 0x742182c2d70609)) (q (w 0xd8400441d185ae 0x16664e0800886c3 0x22337c9b50011 0x454004472193be) (w 0x1c8e5778008822b 0x223a1ca6b0011 0x2e84004475d9472 0x1db659e80088ec7))) (q (q (w 0x223b8c9b90011 0x22fc00440838106 0x1e0e46e80088ef7 0x223c4cb450011) (w 0xb5c0eb418d831a 0x1e96687800883af 0x22236c46d0011 0xb5c67f47bf9aca)) (q (w 0x1f665a980088f8f 0x223efce3b0011 0xb5c28b47eb9196 0x51616b81448a2f) (w 0x221e3c3c70011 0x23d4004412d825a 0x1fce50780088fe3 0x223fbc9a70011)))))) (q (q (q (q (q (w 0xb5c37747f9974e 0x1fee16b8bee8ddf 0x2212dc2d704b5 0x9bc00447fd971e) (w 0x1ffe46a800884df 0x22291c2d70a45 0x2e5c0044803927a 0x1d363a68008900b)) (q (w 0x22146c2d70519 0x25c00442d7966e 0xc361868008812f 0x2200fc01f0011) (w 0xa3c00440e581ca 0x58e0b18008851f 0x2201ac0350011 0x173c004430f861e))) (q (q (w 0x2607580088b9f 0x23e452c8dff0265 0x202a075c17d06ee 0x20fa099c18f15b6) (w 0x119420a42138426 0x27d41c8481d827a 0x354a414c31d0762 0x64c3ba87ad01f6)) (q (w 0x1edc41e482b832a 0x156c2a982cb088a 0x21e451186b3061e 0x211c34884e50722) (w 0x10ec134838f050a 0xdac18e8341108a 0x210441583bf0782 0xc3e15d881b0f92)))) (q (q (q (w 0x3023dbc877108d 0xc3c181882b86d6 0x304181484f8f22 0x21863f08791061e) (w 0x20f41bf8e31107d 0x110424b803b026e 0xaec40d8841178a 0x11ca01dc269058a)) (q (w 0x2d9441f85ff173a 0x25b41c883810c2e 0x9a4430803b108e 0x9c20080d10876) (w 0x242441a88450356 0x213c1de831d0682 0xaec40d87c91082 0x1e441878303058a))) (q (q (w 0x1004573403b8fc2 0xec1a0c1670326 0x1f843c8830f0606 0xb741c286f68077) (w 0x252c07d8a2306fe 0xc1c1a0834d108a 0x7dc40d8841058a 0x14ec3db42dd8076)) (q (w 0x214654836b0352 0x1dd2183c49d0b12 0x1c540ac8307047a 0xb740b188450a52) (w 0x2c241ea82b8860f 0x12142488497082e 0x91c07d83ee8573 0x4ec08e430f9082))))) (q (q (q (q (w 0xc3c0d4884701f6 0xb740b1884500f2 0xc1c3d680d50076 0x18206ac36b019a) (w 0x2cbc16782f30356 0x1f2406a83bd0522 0x356066803b05ba 0x188c33184490b85)) (q (w 0xd0606c8dba861f 0xd3635182cf0d0d 0xd2e167834b05e5 0x1a1e27484ab0e51) (w 0x50a37bc68b161d 0x14746b741438646 0x1a44651451d8abe 0x1352394c2cb0abf))) (q (q (w 0x32223dbc8891af2 0x1b243db40938126 0x1b4a3dbc103105a 0x213e34586a10ace) (w 0x1c4c32b8be50415 0x21860fb88808e27 0x2184438c4e51031 0x21c62b1887090c3)) (q (w 0x13043d380f1114d 0x21c4186826500aa 0x10ac2ae8a570a4a 0x295a02ac4ab09d2) (w 0xada438c5250a32 0x4740b3858f090a 0xc3443087db00f2 0x16c07883e710e2)))) (q (q (q (w 0x10ac02a8999025e 0x15634684ab09d2 0xc361f385cd126d 0x2a341b58d2119e9) (w 0x134e11b84d28b1f 0x1872430c1ad19b9 0xb0c178489b888a 0x229e2178d309147)) (q (w 0x1f842f782130f41 0x22de0b587ac8427 0x226a0bac1750ee9 0x89c30986050366) (w 0x1dd407d833c9137 0x1e4436384010266 0x10ec1de4133858a 0x1e441628be90266))) (q (q (w 0x2fa416187ea8267 0xc0c12b83b90352 0x1f2401d883b0266 0x202c3c882bb03ee) (w 0x1c5462941338c8a 0x6a436c87df0a76 0x1f243d2816708da 0x10ee57482f4867b)) (q (w 0x20ec19e81c306a2 0x59c18181f70076 0xcf63c887c90f4a 0x1984236c485182d) (w 0x11b23d2c6d90a76 0x5cc3c8446d8a76 0x47415987548fbf 0x2d84202840b0636)))))))) (q (q (q (q (q (q (q (w 0x166c1908abd0056 0x185c362881b0be6 0x14ec2bf846d0cbe 0x180441e42b38db2) (w 0x17fc41f87df0566 0xcf41628be90f4a 0xaec099803b1076 0x4ce3c8880b03ee)) (q (w 0x38f2159ca470f21 0x79405987ad00be 0x116c3c68775032a 0x1f8436c844101f6) (w 0xacc41d87910cbe 0x20f40fd85aa8567 0x189433680fb07de 0xdac0d48be9048e))) (q (q (w 0x1f843c888410566 0x197c30b86610bca 0x1dd424e864c83f7 0x1f843c880fb0f1a) (w 0x2dfc115883e8567 0x7ea115c7e10f92 0x7ee3c8822b0566 0x84c0f080fb1911)) (q (w 0x18cc31e8645107e 0x202c09987e103f6 0x1c7441d41338f22 0x19da109c2dd03f7) (w 0x812115c0fb0712 0x8ac11381af111e 0x19b437081db00f2 0x154c2ad83891446)))) (q (q (q (w 0x210441e87a11132 0xb2115c7e11036 0x1c544f582890c46 0x65433783c104ae) (w 0x1e343ba82bf093a 0x1f843e480fb0456 0x7ec423402d83f6 0xa2613a83068457)) (q (w 0x127415280650b25 0xa243d6817b0eea 0x18cc08f88770a76 0x58c06a8845140e) (w 0xebc1d3822b00f2 0x211c10987e106d6 0xafc60787748457 0x197a06ac0d5077a))) (q (q (w 0x1e42fc82b9146a 0x1acc1c885050c2e 0x35418e83b105ce 0xa2442287ad0d22) (w 0x1e343ba40d582c6 0x35606a819501f6 0x7ea048c5f90121 0x84c016822b01aa)) (q (w 0x386a016c8470fc2 0x188430740d58a12 0x14d428f85391bb6 0x12bc256862c82c7) (w 0x7c60f88d5483f7 0x22f423285cd11ed 0x141c62382391566 0x1bc44f083870a1a))))) (q (q (q (q (w 0x84e08185450002 0x24a115c71d0f21 0x24e08185ef03c2 0x328211cc6751615) (w 0x93612686b10cce 0x6041268acb0e21 0xcd41d08e1104da 0x1f743f4817d134a)) (q (w 0x394a126c9c30a02 0x20a41de428992ba 0xafc0ca849d077e 0x21dc319836b0512) (w 0x9343ed80331692 0x9364e186110fc6 0x270c3ed89c90065 0x1e8c12687868513))) (q (q (w 0x53c0de859c849b 0x1372159cb891b86 0x15745dd84c1017e 0x1a3439582411226) (w 0x1ef45c4814f0566 0xda205fc4e90956 0x53e08c831302ce 0x90624b84e90b19)) (q (w 0x14ec2b188990fdd 0x2f6c3ed42b381e2 0xfc39587a30142 0x13a4189814f093a) (w 0x474136899c8573 0x2a5458a89a51526 0x13043ed850502fa 0x354c067876b0142)))) (q (q (q (w 0x1fb43c387dd0fd2 0x13a425580cd1402 0xfc005876a8143 0xae424880a10f46) (w 0xfe274878701e2 0xfc39582410b39 0x299c0a7403f8566 0x3c401f85190aba)) (q (w 0xfe3c384e90956 0x130406680fb029d 0xbcc61986588143 0x28c30b831d0ec6) (w 0x1fb43d189e11236 0x14a42488d0907f6 0x284282872b0a4e 0x12ac26f84e10cf2))) (q (q (w 0x1f443f7878709d2 0x21e43f640a1807e 0x13a42558a01029f 0x14ec01f87d10fde) (w 0x3cc00342418142 0x2ff408c8a790496 0x31fc3ed86fb17ae 0x104c03a895d00ce)) (q (w 0x53a159ca5f0f9a 0xacc1f388d70d76 0x12fc3f28b5b07aa 0x90406687391776) (w 0x14ec2b0855d0e56 0xfc3e887ef0142 0x1e1c05f84e90956 0x22e2050c0b5007f)))))) (q (q (q (q (q (w 0x18f43f38b8907da 0x2f643f786d90c66 0xe841b5824d0a76 0x143d1864b02fa) (w 0x1f6c01f87e10f0e 0x14740c881fe816b 0x2f84634805f12ba 0x1f843c382911736)) (q (w 0xdac05a87db007e 0x2fc37d83a4817f 0xe8205fc7db0f0e 0x1f6c3c380bf0df6) (w 0x6444ae8c68817f 0xfdc1b287e6829f 0x1e1c0a783c7036a 0xcbc18e80b50a52))) (q (q (w 0x1f844e187db017e 0x1e1c3ed8b9b007e 0xfe050803f0fc2 0xbca022c0450dd9) (w 0x21a414440a1839a 0x239a05ac03f0fc6 0x2c043748b270886 0x18742a4874b0e9e)) (q (w 0x153452f40bf8d5a 0x7362998b4a829f 0xfc3f1871d0065 0x1f6a0ffc7870067) (w 0x1f743c381ff014a 0x1c246f241ff8fd2 0x1fb405a87e104c6 0x2c43f740b583fe)))) (q (q (q (w 0x1fa401987db016a 0x1e1c01f87e30fba 0xfe28284fa8067 0x227205ac2491211) (w 0x60407541ff86ea 0x1cc1d040eb82fa 0x29dc135885880e7 0x2444023889c8303)) (q (w 0xe941368de08483 0x16c2126c18b1c1e 0x14ec51e426384a6 0x149c3638c148513) (w 0xae63fd84de8567 0x1002159c0cd0565 0x12ac07d82d3000a 0x30540c982b30982))) (q (q (w 0x1416e42b38a4e 0xae2159c2b309d2 0x9f42c684c108e2 0x158432b84ab09d2) (w 0x149c15980050f22 0x6400a811284fb 0x175c32088df1406 0xed460c865f0c06)) (q (w 0x189c36184970b2e 0xb743c842b38a56 0xd6c00d80ee8573 0x1c4c0a58a0105d2) (w 0xb4e32b84ab09d2 0x1f432f828703ad 0xacc7018b5b048a 0xed414686ef09e2))))) (q (q (q (q (w 0x31fc1a4835b0766 0xb4c5008315028a 0x195c25584e90e26 0x141ac82b90416) (w 0x1e420a2c27d0a4e 0xea016c005005a 0x1c4c01681f7000a 0xb60a2835511d6)) (q (w 0x75e0d381a305e5 0x3aa13ec0050f21 0xddc0be84d7147e 0x202c42387ad01d7) (w 0x23ac3c180051082 0x9f613e802d0002 0x1440588730f59 0x9f41b0831d005a))) (q (q (w 0xb4064835e84fb 0x271a064c27d0f22 0x231c44e870306e6 0xe1628003016e) (w 0xb141af88210191 0x33e2064c02d04fa 0x1e4328427d8a4e 0xa361bf889e850f)) (q (w 0xace1c38d691221 0xae603686eb06e1 0x1cc424787250049 0x18d42aa846885a7) (w 0x25dc359413d827a 0x230c5af869485bb 0x103c0108044860f 0xddc3294045882e)))) (q (q (q (w 0x3d407f86de8627 0xcf62fb857881ff 0x231215ccc250571 0x4ac4238b7d0d1e) (w 0x22da1a4c02d1016 0x202c1a483598a5e 0x23e21a4c53b005a 0x20e440543698522)) (q (w 0xc740958847005a 0x125c1a4859286e3 0x37c0ba434986e2 0x1a7c1a48b091b4a) (w 0x202c3e48b7d0d3a 0xd641b88621005a 0x37e016880b06e2 0x202c06f816717d5))) (q (q (w 0x37e0958847005a 0xda432f86330d99 0x1eb4248816b06fa 0x276c297828b0d1e) (w 0x188442380df119e 0x37e016880b0256 0xca095c133108d 0x200c39e416b8446)) (q (w 0x17e42f987590066 0xbd20bac5e50bda 0xd5417742238e2a 0xd2615d80328517) (w 0x1d220e4c1c90065 0xb441784359910e 0xdc628884fa86d3 0x24a216ec2dd1069))))))) (q (q (q (q (q (q (w 0x338c31e83f716fe 0x19ec4f143a78bf6 0x31ec1d7c56911ca 0x255c09b85ff089a) (w 0x18f442787cb16fe 0x139c49685e2826f 0x278c449838f0cf6 0x18f42b483f91576)) (q (w 0x8f43c943b38d12 0x18ac32f849b0eee 0x5a40f287ae876b 0x1e407d811d02ce) (w 0x4dc5bf80330f26 0xed40d441e58f96 0x213c1d98c7b03ca 0x1f2c5bf863d026e))) (q (q (w 0x278c4f38300826f 0x2ec4103853b07ce 0xdac344863d0f26 0x79609b883b021e) (w 0x7641d9c10f1111 0x2aec29d847913ba 0x4dc41d863d03ca 0x1b543508abb0ad6)) (q (w 0x4dc31e868903ca 0xf9c0ec848a83cb 0xed608185d90bb6 0xc041e3c3e70ce5) (w 0xed411c836b040e 0xfee344863d0206 0x2472133c2b504cd 0x11ac49f44018c52)))) (q (q (q (w 0x2594220cccf080b 0x9b40ce44438cd2 0xe9402083a10986 0x35c196811f0232) (w 0x9040138164889b 0x3140ea4165913a 0x31611b835d010a 0x7560bc81710f25)) (q (w 0x116e6de8db30f25 0x10da234c6011175 0x225421bc55d0ac2 0x1d02236c4e907be) (w 0x4ec4f08c61087a 0x17ec4b786170f6e 0x4ee3e785a1173a 0xec400e80b31879))) (q (q (w 0x1ff417983090e2a 0x1cf41f287c508aa 0x334242845f0276 0x59c66680490826) (w 0x224403c85f9023a 0xcc1e1873b00fe 0xf340d38ac907aa 0x300a09dc1030ae2)) (q (w 0xa9460d8c7f08fe 0x4ee09d8756854b 0x1da42428075082d 0x261439f8c7f0b1a) (w 0x185c35783910a0a 0xf5421b84e91666 0x19621d8c691079a 0x109431184490c9e))))) (q (q (q (q (w 0xf3411d87490762 0x4ba1d8c7590bda 0x158c25584e90806 0x141427a44038d16) (w 0xec44f0868d0bb6 0x25443a381a50e92 0x2b241e985bd0c2e 0xf344cf84e9086e)) (q (w 0x69465684028763 0xf343c283b1079a 0x13e41f3846c8763 0x1e14300803307aa) (w 0x26021d8c3cd0762 0x1d7c0b3876900ea 0xa9627482e9054a 0x1e143e0898517f9))) (q (q (w 0x1d245ad83cd054a 0x13a41f285250632 0x20e2152c3b11c06 0xba418e87c102ce) (w 0xa943ea827d005a 0x13a429283190e92 0xf341d883e51c06 0x144e4874684fb)) (q (w 0xc6613e82a58eae 0x342c3ac85e9146d 0xffc0d287850276 0x1d5c0028747084a) (w 0x1f5c1ef873d04fa 0x4ee1f283cd0632 0x25bc1f683cb0789 0x4ec2d083190fae)))) (q (q (q (w 0x9f43ab83cd0f0a 0xc74510801c8277 0x1f040c583a5089a 0xf0c39d82910576) (w 0x9f61e6813b0ec2 0xf9470184251b0d 0xc8430b823b04fa 0xf343ac8d1b0376)) (q (w 0x1ba213ec73d07aa 0x29f43a5853f156e 0x11142c043198c3e 0x67c5b08319087e) (w 0x9f43ea43b18316 0xec4096427d879a 0x2a2c128803304fa 0x1d642cd83211a36))) (q (q (w 0x1cf41ea83c30e76 0x1d843ab8add0e92 0x4b61e687d50276 0xd542ff87f50065) (w 0xafc22884bb063a 0x29dc47b427d87aa 0xdf44eb86cd11ce 0x10e43b4827d0f82)) (q (w 0xf943478acd0d96 0x4b42e2868d156a 0x1cf41ea83c30e76 0x1d843ab8add0e92) (w 0x37641e687d50276 0x2f2c209412d879a 0xf9c3b484f90066 0xf541e985df159a)))))) (q (q (q (q (q (w 0x1d841e681a51592 0x2a2c019427d8276 0x1d5c346827d0bfe 0xf346ec813b0ec2) (w 0x5fc02f8b8a8763 0x16bc3fc897105ae 0x63c5b443c58606 0x2b241e28493003a)) (q (w 0x1d8425583cd0476 0xaf421284550276 0xe36277838c878b 0xe9414f87170e1e) (w 0xa7e0c5819f130a 0x1cfc1e2868b06b1 0xf341e1873b053e 0x2aa430c8d1b04a2))) (q (q (w 0xf942cd8b511c06 0x1d641ea8acd0ed2 0xcc09d87610e7a 0x4b46ec83b11516) (w 0x1d5c09d8761079a 0xf32096c3cd0f0a 0x23f45d542518f0a 0x5cc07e854718c6)) (q (w 0x32041e1873b053f 0x1d8412883d50872 0xd6609683e50276 0x1cf44f485e90eb1) (w 0x38146e943b18bca 0x9441ac85e50762 0x4ec3b083cd025a 0x104423288d2825b)))) (q (q (q (w 0xce410e805f0566 0x1cfc0ba82bb0c0a 0x141c1c881e9130a 0x17e401989e10a1a) (w 0xf541e1873b0bda 0x1a4409d8761034a 0xf4c56489510e8e 0x4b41e68b330c2e)) (q (w 0x168445841758bca 0x5d61e68175025a 0x185c34682130ead 0x17ec5ce89e904fa) (w 0x4b41e681751592 0x1bb20f4c13b0ec2 0x34406c80e30b5a 0xc74211873105e6))) (q (q (w 0x27841c8850d0a0e 0x84e0668691102a 0x261439f81a90b11 0x9461e68235063a) (w 0x38c2bb8a9b0239 0x108c39880450dda 0x1adc5a8850d0a0e 0x7412886b10cca)) (q (w 0x1da406880d701b2 0x185c10987d7159a 0x5d43c281e90eb2 0x2b240d3813b0ec2) (w 0xf3439d83c307aa 0x17c17c811c808b 0x18ec01985d1043a 0xedc4368291160e))))) (q (q (q (q (w 0x1f043ad818b088e 0x745a887150e5e 0x144428685070cca 0xc7435b8c2f0d62) (w 0x16d4109804505e6 0x3340d281a70c2e 0x5d43c281e90eb2 0xf3409d8761025a)) (q (w 0x1cec1e183d51592 0x7438a8308808b 0x84e09d87610a22 0x246c3598b670fad) (w 0xbc4179831d0426 0x12ac1e681a71592 0x1a4c5e68ad4834f 0x1bb43a884230a0e))) (q (q (w 0x12240d380d101b2 0x1243ab83eb07e2 0x1804019891909f2 0x7a43ac80451666) (w 0xf0c39d80cd0f0a 0x168409d876107aa 0x1160ba83cd025a 0x10fc30080490065)) (q (w 0x278430b80bf1666 0xce412883270e92 0x16841e1873b1316 0x4b41e68acd0ed2) (w 0x124c00e83d502ea 0x37aa05fc13b0ec2 0x105a109c0490aee 0x87402f811f0aee)))) (q (q (q (w 0x84c0198601057a 0x1da40d28ac9017e 0x5d409683cd159a 0x2fe09d876107aa) (w 0x1f0410e818b1875 0xcc1818601057a 0x69428882130ff2 0x185c4c286b68427)) (q (w 0x180413785bd0f82 0x1db40d34251834a 0x24646f5875702fe 0x2fc10982510066) (w 0x2b340f487690eb2 0x5d456483d507a6 0x4ec3b0812d079a 0x1161e680450f0a))) (q (q (w 0x197c5248c790c9d 0x1f0205fc2bf17e6 0x1da424280bf0162 0x1d2403f8acd0092) (w 0x1aac3c2803315ba 0x1f542768d5d0c42 0xf0c1e9873b008a 0x8ec11a8ac907aa)) (q (w 0x1d8409683cd02ea 0x2fe10580458276 0x1d82096c2eb0631 0x1d2439d80bf0162) (w 0x1d1c1e187c11152 0x1e1205fc7470d56 0x2fc01687610e3a 0x14d41cb40bf8e8e))))))))) (q (q (q (q (q (q (q (q (w 0x2fc45487d68277 0x2f3c1a640bf8e8e 0x1d5c3458b4d048a 0x7443d817f000a) (w 0xf4c34d8ba90802 0xb43b080bf07a2 0x1c743b041758e8e 0x1d1c0ba8749005a)) (q (w 0x109c219842d175e 0x143a34175817e 0x3c44b484de834f 0x12fc06685050ae6) (w 0x1d7c0c583cf1346 0x82c3b080bf07a2 0x11404b81750e7e 0x7a60d387570e8e))) (q (q (w 0x1cec37b806b0e91 0x121c2c5406b879e 0x14ec2be857f0a12 0x3c4037850f00d6) (w 0xf0c39d8573023e 0x1d8405f875f0316 0x740ba873f0416 0x1d5c3a38045012e)) (q (w 0xd344d54213834e 0x4740718b290e92 0x14ec03580f109b6 0x1cec2c084890afa) (w 0x1d840c583c307a6 0x7a40ba873f0416 0x25c00e875f019e 0x131428281a70eae)))) (q (q (q (w 0xf443a38213019a 0x1d22035c045017e 0x1d643d580d10572 0x6ac12d85e51bd6) (w 0x17043e3803319f6 0xf4c39d84690c42 0x131204bc0450786 0x7a606680d71bee)) (q (w 0xc84593840b0afd 0x2d84218812d1a2a 0x7f42f9859b033e 0xcb46fb88ad0e92) (w 0x464020824d063a 0x1cec04b873d023e 0x82c3b0818b0786 0x5d439f81a70eae))) (q (q (w 0x10b43af806b03d2 0x1143a380bf07a2 0x1ae0b98ae68083 0x133204bc019017d) (w 0x10940de40bf893a 0x52624d8148825b 0x15a0bac5f70e59 0x181c64a40578c82)) (q (w 0x6f60b88ade834f 0x23da0f4c0450fe5 0x181c58041fd8c12 0x58e29381628427) (w 0xc6a0c0c2710301 0xfcc09e42358bce 0x8ee2f682e2827b 0x15e2126c59b1289))))) (q (q (q (q (w 0xabc019425188ee 0x9be158803284b7 0xca0e1c1c30065 0x1804019427d8546) (w 0xa8e2fe80328523 0xca157c5ff0065 0xaf401942b18606 0xa9e15380328567)) (q (w 0xca03dc07b0065 0x85c01941c7838e 0x7ae0f58032842f 0xca0f6c1ed0065) (w 0x72c01941c5838a 0x82610480328397 0xca10dc21b0065 0x88401942198432))) (q (q (w 0xce10e80328443 0x74a0f9c1f703e5 0x7dc0e841d383ee 0x8760fb830883a3) (w 0x22203fc1f700fd 0xe45fe40898c12 0xddc07d817117ae 0xe8c01c83a083ef)) (q (w 0x13a461080ee8073 0x21841c840ef9276 0x141c51d42b98672 0x2be41658a808577) (w 0x17c4124823d161a 0x1e415ec203128e 0x17ec3ac81e10ebe 0xb8e39d85e50522)))) (q (q (q (w 0x316a175c1c90b7d 0x17c43ac43038226 0xf3c10081d913da 0x1141e985bf0356) (w 0xc263af807905c6 0x16ec2df825f03a1 0xe24060875e8633 0xf4c02282e305d6)) (q (w 0x138c2be43098612 0x139c573853b019a 0x31ec3af811302e6 0x109c1e880450606) (w 0xf3c345842d0866 0x1d22181c3090e92 0xbac3ac8ce309ca 0xf4c18185f90bda))) (q (q (w 0x1d7c17183cf008a 0xc0e31b880885c7 0xb82184c2910b7d 0x264218dcd19120a) (w 0x1adc35885050cd2 0xc6c0d585c10c2e 0xa1614281f28637 0x1d22175c29105d5)) (q (w 0xf3c2ec432193c2 0x1d241e9863d13d2 0x184c0238b70865b 0x6cc4c9817513b2) (w 0x28b43ac404780f2 0xc9c16c85fb0402 0x1cf418d83190672 0x37ac4bf80d1008e)))))) (q (q (q (q (q (w 0x11439d83c300f2 0x17e403684ab07a6 0x162a023c75f0082 0x1b63af873b0786) (w 0x1b42438b550829 0x47412182d9071a 0x1d7c02085f3023e 0xe3415441758376)) (q (w 0xf0c06882d901c6 0x90e020875f0e76 0x1b2154c54100d9 0x464154857d0a0e) (w 0x2d7c154c75f0082 0x5d60ba81bb0486 0xb8433686ad0b55 0x33455f41bb85be))) (q (q (w 0x1142c085050376 0x1042f98cb702ea 0x38c036811c8487 0x1cc4036c0d901a2) (w 0x1cec1e185070376 0x1d7c2f98cb702ea 0x5d612184870082 0xf0c398806d0ebd)) (q (w 0x236c154406d8e76 0x5d42be854100da 0x17cc65b8243090e 0x68c171406d8082) (w 0x11c036873d0612 0x1d7c0b983d3008a 0x1b6157832c808f 0x1d84255804501dd)))) (q (q (q (w 0x107c3ab4047808e 0xa4431840ef808e 0x30c04286610cbe 0xd2424e80bf0166) (w 0x17c03c87690292 0x46c00e816702de 0x1cfc07e8d2f0232 0x1d5c02086a701de)) (q (w 0x2eaa05fc75f008e 0x332c33583e9153a 0x1da46b7853b09a2 0xf0c07e8c630016) (w 0x1d5c3af80410e76 0x3be39e85f3008e 0x2fc06b801d01b2 0x4043ac416f8ebe))) (q (q (w 0x16fc2e08c8f0caa 0x12841e881a3034a 0x64c5fd816f098a 0x11c3ab83d3008a) (w 0x2fc06b801d019a 0x323c3ac41018ebe 0xf4443a81a3034a 0xf4c022831b0942)) (q (w 0x11c3ab8041065e 0x2fec2c9853b01de 0x2fc06b801d01b2 0x11c3af81010e7e) (w 0x644728876881df 0x2b1c309416f8ebe 0x1cf401885f30c0a 0x1d40c3829b1336))))) (q (q (q (q (w 0x12740fd87690636 0xf0c2428491092e 0x3641e980450e76 0x1cfc19780bf01a2) (w 0x1d5c3af80410202 0x1cfc0b780ef008e 0x2fc06b801d0202 0xc602387570ebe)) (q (w 0xc42948d2f0039 0xc602387570ebe 0x11c3ab8b870ebd 0x2d7a05fc0310ec2) (w 0x3be286829f02e6 0x1d7c39d83c3017e 0x1d8402387570082 0x1a2403640318062))) (q (q (w 0x3ec08e875e808f 0x29439f406d8ebe 0x1d7c020873b0786 0x116438a8260817f) (w 0x6542c983c10166 0x17c01880bf0562 0x1d43b482b3093a 0x1b63af806d00f2)) (q (w 0x14ec2b188790e91 0x72036c04100da 0x9dc221401d82d2 0x2fe17e83010596) (w 0x1d7c03682650039 0x13bc07b401d8062 0x2832036c58108c2 0x15f407d86b30a76)))) (q (q (q (w 0x1f0c3a4868b02e6 0x743b081e90ebe 0xf3a07bc0410062 0x14ec06684e703ae) (w 0x44c2be80fb0232 0x1d2434581730956 0x1d840f4875f0f86 0xc740208031003a)) (q (w 0x11c3a440f781ee 0x11c07b82a4808f 0x128c55084b2808f 0x2e45d684d50d92) (w 0x166c61a83ed0206 0x1d642cd83c3153a 0x1043af85f3008e 0xc02023c0f70eae))) (q (q (w 0x7842f08cb9123e 0x312c35941018206 0x304427585050a52 0x1044f18a0d0242) (w 0x3dc3ab8103008a 0x44e06686890ebe 0x1ae462383cf1949 0x333408e81130a76)) (q (w 0x1d6431e868900f2 0x40c02383d30202 0x4063af80f70eae 0xddc6678ba3017d) (w 0x2a740fe40bf8d22 0x153c13b866d0227 0x319418082fd0aaa 0x1042f983c31762))))))) (q (q (q (q (q (q (w 0x4043a480930206 0x1d7c02380f70eae 0x19ac25181128243 0x1b2426a84d107d2) (w 0x1d5c08180410786 0x44e1c3875f01ee 0xe4428982630e35 0x1a4430c83f513c2)) (q (w 0x242c0d7806082df 0x44c5a4816f18ce 0x2fc09083870702 0x40c08087490126) (w 0x1cec1e185f3008e 0x3dc3ab80410062 0xc82023c73d0ebe 0xf3c2628ce30a0a))) (q (q (w 0x185c2df81a307a2 0x1d640668cfb0bf6 0x11c1758891199a 0x1d7c01880f70eae) (w 0x106020804507a6 0x31ba00fc2b1003d 0x11602583ed02c2 0x912023c2b10771)) (q (w 0x170a025c26f054e 0x2ba030c62307be 0x88a026c0b3009a 0x172c4ba409384ea) (w 0x2ce3358103175a 0xbca017c02f00fd 0x143ce40f78586 0x14642928bae8203)))) (q (q (q (w 0x48602a88108227 0x32a0b7c1e51019 0xc7417a40cb824e 0x5d65a78c7a824f) (w 0x18cc3368aa514e9 0x61e0f08cf5149e 0xa8c2cf81cb12f5 0x6965dd87fa8347)) (q (w 0x6ee1c48d631445 0x13e0278053173d 0x2452029c3771085 0x11140d341cb8bea) (w 0xdec31b8a0683af 0x2d244368b6c83d3 0x166c4e286cd1156 0x6e42d541fb8d22))) (q (q (w 0x4dc42542238c36 0x212a09bc853101a 0x159c0ba42438bda 0x1d9a0bac39d07c6) (w 0x2ffc273426188e2 0x2a02130c261092a 0x38448a820100c6 0xcdc19288c901a6)) (q (w 0x38840d98c2901d2 0x21f2031c2c51846 0xb5c424865f0356 0x1ddc15882910936) (w 0x26b4066823d00f2 0x3ec63d8ae7023a 0x19142b3856902d2 0x1ec459787af0b6e))))) (q (q (q (q (w 0xd441a2871504ae 0x1a2c0f2884b0f96 0x6e442440e18f26 0x309c1bf829116ca) (w 0x31ec07d80c1135a 0x19145e286a10ad2 0x9a4155838f0b6e 0x34406c87af068e)) (q (w 0x20d416280a31212 0x207c18e879301c2 0x212c42887cb109a 0x1dda070c68b03ca) (w 0x22741b585890016 0x3ec16281410f5e 0x70c21d40e98f26 0x11c3b881a902ce))) (q (q (w 0x1e4c3e583490562 0x23f453086e28283 0x18ec1de875302ce 0x9ec166836b13fe) (w 0xbfc180863308ce 0x3ec0f089f10686 0x207c07487930282 0x1a2c0f2884b0f96)) (q (w 0x5d2070c85101c2 0x7bc34587090f96 0x5404b40e990a2 0x70c0d44097801e) (w 0x5d62a383b28283 0x3043be836b0b11 0xc743dc81e5847a 0x9ee466890901ae)))) (q (q (q (w 0x3441bf81b90905 0x219c41980c104f6 0x2a842bd427b81f6 0x101c26282350a0a) (w 0x1d6c2d383d50816 0x63c3dc8a550e02 0x843be827b0ee2 0x2b9c11e811d019a)) (q (w 0x20cc04b817301f6 0x1e72010c59b0bda 0x120433040979516 0x70c176427b8c86) (w 0x1b4c3d8867f06a2 0xac434586430ad2 0x11c0a082f48537 0x14d427f41418562))) (q (q (w 0x1eec5fb835b17e6 0x1f6214fc0cd01ae 0xa96467867b0cfe 0x7ac25c804f0431) (w 0xb3c02086bf09ee 0xbd417680ed0cfe 0xd5415880e5031a 0x7b46aa404f8692)) (q (w 0x78438c418d855e 0x5c00d801c854f 0x76295851b0022 0xe24546830d054d) (w 0xaae6c889508553 0xf6317803d03a1 0xa44312826f0cc5 0xa440e485c283a3)))))) (q (q (q (q (q (w 0x158c4ca814684df 0x188c13741478d16 0x17ec41242d79c1a 0x2a9c492827e85b3) (w 0x6542e742e38c7a 0x1b6423d81468613 0x158c25584e9025e 0x1e5c05187b2861b)) (q (w 0x64c2dc431990c6 0x1e5c00587788637 0x1f60f5807c8017 0x1020f5c28d0db9) (w 0x4600d80170022 0x2a9c4d680178922 0x18f44a482af0692 0xef46d382e68037))) (q (q (w 0x131425f8585077e 0x149424b865f08a6 0x1a8c00886b9165e 0x33c422785630cfa) (w 0x1a2431e89491576 0x54018428d8036 0x42018c019001e 0x13a44e6814b05d2)) (q (w 0x7b402b82ac8297 0xab62cf82af0c82 0xb9e0e286251739 0xab61a482ad0635) (w 0x4561de836b0229 0xe2174c66d1b01 0x401cc37501f6 0xc8666a88668637)))) (q (q (q (w 0x229c4618b5d11a5 0x140c65b838d06da 0xb145b1832f1046 0x17b42e48737004e) (w 0xc6e0b8831a864b 0xc3c00884910261 0x1a098c2910392 0x6f4116806f00ce)) (q (w 0x40528651047a 0x217c18d41bd947e 0x42c0f38882845b 0x76410c41e787e2) (w 0xcb6426831a861f 0xeea1a1c1730f39 0xd160c983bf04fa 0xb14511813900d5))) (q (q (w 0x90403986b48273 0xdd45218a3304d6 0x421acc99702f2 0x19ec17188e5092e) (w 0xd6e4a4856313c6 0x18f442783af0021 0xdee052879286db 0xdb21c6c59f0769)) (q (w 0xd2431e82af135a 0x59421786f486db 0xc013c02701ba 0x4443838c6e8007) (w 0x227c2a383b3070a 0x1c1462286e481bb 0x474068844a8223 0x30407d8af911fa))))) (q (q (q (q (w 0x596162817300d6 0xe5e1d188a10741 0x3c41f38c0b0dad 0xea4613858f06d6) (w 0xf9c0c3439d8d16 0x1a2c27084df0cfa 0x205c18d879c830f 0x309c07881868753)) (q (w 0xd361a68244830f 0x39e07389f905e5 0xfbc1bf83850e19 0xb3c16884fc875f) (w 0x2ae03f80aa85a3 0xef2050c35d0141 0xbcc0d481ab0836 0x1a92050c7150142))) (q (q (w 0x32dc183435d859e 0x45c37e81c08763 0xb9207fcad101fe 0x3041d7811b06fe) (w 0x2dc17f40c181f6 0x1b140704117859a 0x32b402e828481c3 0xb96162894a850b)) (q (w 0xebe35982530d5d 0xe921d9c32714e1 0xec21dcc2970666 0x290c56583b90526) (w 0x421e1c1790777 0xb6631e894905b2 0x25fc5af8cb70b15 0x1e44c181730576)))) (q (q (q (w 0xc742b743c582e6 0x12fc0668453106a 0x1bda1e5c53104aa 0xf361f384091256) (w 0x37fa1e7c0750869 0x34540ce43d1928e 0x3e4079806f0dd6 0x3e66628119023e)) (q (w 0x1c241f1851f0021 0xec20cec68b169e 0x290c5658073128e 0x144403643d386ea) (w 0xf4a036c3351906 0x7540ce879d0f32 0x1e140008797115e 0x341a19ac78b0f26))) (q (q (w 0xc8418d43d38492 0xc619a8031033a 0xc6a1f1c8a90339 0xfce19a83e310ce) (w 0x16611f805909cd 0xce0e482910065 0x32dc0cf890b060d 0xf34417423f9596)) (q (w 0x47408f85370d52 0x6f21ffc4ab0d16 0x8bc11481bd86ea 0xcd41f984018636) (w 0x3c00a804087e7 0x32dc63e400f8032 0x58406882bb16be 0x3ec0f3806b02e6)))))))) (q (q (q (q (q (q (w 0x1ee4715879c802b 0x1b60c2806c8033 0x25d41b581d908f9 0xfe427380f1113a) (w 0xfe6255868b0c92 0x205a1f0c3e11821 0xfcc4098811002a 0x3c000819d066a)) (q (w 0x102e1f9880c8807 0x7fc40b44038806 0x7960f2879c83ff 0x1e54012848503a1) (w 0x1cc43ad8725046a 0x32dc5af82bb0e5e 0x1d92012c7990d8a 0x940b381770152))) (q (q (w 0x52054c3e70f2e 0x2a400ac165037e 0x32aa054c3e70692 0x23413381570356) (w 0x445bb85330c56 0x1b5c36c86a10c86 0x139c078889d06d6 0x12ac1ab81e50152)) (q (w 0x256c11b8001033a 0x62046c00f0d16 0x9200cc79d01f6 0x9600a878102da) (w 0x1e640b6837f060d 0x1ed409c40a98f02 0x10e4054849302c2 0x1b6435086430022)))) (q (q (q (w 0x25d41b582730dae 0xf9c27380f1113a 0x23400c8319004a 0x91c000819d0956) (w 0x384007868b12b6 0x66007819d0806 0xc840b283590f15 0xdb42e28001033a)) (q (w 0xdec09b4025801e 0x944268851011b 0x1714000819d0d8a 0x660078019004b) (w 0x1cdc03680030b91 0xd0c01c40038f16 0x6743ce8867102e 0x22aa01cc00f0002))) (q (q (w 0xcc40780bb080e 0x45c1c281d90c76 0x1c3c3728753147e 0x2d7c159805f0e62) (w 0x23f408e82bb196e 0x3ec0b9806b0ede 0x204c40881e7047a 0x4362833507e6)) (q (w 0xce20580390032 0x1ec32180590431 0x3b433f80410da6 0x50404982ed0332) (w 0xd440e185990ffe 0xcc1a4895b0562 0x3c00c84ab0d16 0x219c18d88168067))))) (q (q (q (q (w 0x63449340398f3a 0x3c31e8ad70472 0x32c26c8b1880b3 0x82453f83fd0082) (w 0xd2c5db82ef038e 0x9a44938245059e 0xdac1d0831d0286 0xabc255868b00b2)) (q (w 0xbea02cc00f04ea 0x16413581c301ee 0xc7413a8423060e 0x2d7c15d8cb700e6) (w 0x290c5198acb0f02 0x1e2c50e817906ea 0x231a02cc36d0f32 0x1be439882cd0e0a))) (q (q (w 0x1ac26b8b5f196e 0x5cc07d88fd0576 0x8a40de881280e7 0x135c214407b845e) (w 0x1ec039850f019e 0x3ec03582bb11fa 0x402c807382e6 0x6741b680390b8a)) (q (w 0x6600780190066 0xe400c884d0119 0x1714000819d0d8a 0x66007803306da) (w 0xc600c80311b5d 0x124c4b0834712b1 0x184321849f115e 0x18940e281d10cb6)))) (q (q (q (w 0x67414185e51baa 0x256c11983490486 0x64018800f0d16 0xd4439088048063) (w 0x10046d7895b0562 0xc46ea88af0392 0x67414185e50d16 0xa018c00f0032)) (q (w 0x1e6439b84630492 0x9401840038002 0x7b41a64025801e 0x3c656859f006a) (w 0x28fc11483ce8067 0xdd4052890f1486 0x1660b980fb023a 0x37d46eb80a5109a))) (q (q (w 0xdb434584ab0066 0x940198a1b00f7 0x1a2c00080190062 0x66007819d0956) (w 0x9611382130c09 0x3441b783cf0239 0x9b407c850301b2 0xc619784630742)) (q (w 0x9ec148800d0a45 0x1b4c29486a30096 0x12ac0a38643142e 0x3c34584e90fa2) (w 0x3c157835a801b 0x2b2006c00d011b 0x9ec10b83e5006e 0xd9c4d181970262)))))) (q (q (q (q (w 0xa6c35187890096 0x285c3698529001a 0x27c5d284250c86 0x52c04681471706) (w 0x642748995025e 0x3600784ab0d16 0x6603c82d51bd5 0x3d43758d07072d)) (q (w 0x644bf8a61052e 0xb141a085f90316 0x67404b800c8033 0x7846814037801e) (w 0x9c3ca811703b2 0x1cdc2e4806d1c42 0x9e1728799065e 0x3342998449157d))) (q (q (w 0x18ac60f87810cbe 0x1a3c008879511e2 0x278c1fc884f050a 0xad43cb863d1576) (w 0x9c3c5895b073a 0x4006868b0bf2 0x217a013c00f006e 0xf1410a83cd037e)) (q (w 0x4255868b02e6 0x2aea046c00d0bf2 0xdc013808d1056 0xde0c38862804f) (w 0x2b2c1d28cb71811 0xcbc0ea8b5f0576 0x20341ba81f8811b 0x214400685f901c2)))) (q (q (q (w 0x9e007819d004e 0x37ac530808f07fd 0x3403c85f90316 0x6743ce8867102e) (w 0x23e0078001004e 0x343628a8b15fd 0x32047c027011e 0x1e641e140979516)) (q (w 0x34000808f0f16 0x63c06284e6813f 0x27bc207876507ce 0x1604282872307aa) (w 0x342fc84ab0d16 0x1345c840a984ea 0x314042833f09ce 0x12142468765031e))) (q (w 0x8cc25582750152 0x3c345895b056a 0x18f415387968153 0x12141c281550c66) (w 0x14445398581060e 0x17e465b80a90f02 0x256c15a82470f32 0x2a6007800d0d16)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,3894532159742129427753056157827096),(2,2072663),(3,1176501089039917271056484411686916),(4,66497340275413366634283060),(5,126453501706262),(6,140202632470568),(7,163),(8,14631420108),(10,309516445471638687644333178905),(11,123709689569484),(12,32040113185411285874188313),(13,1148544913673560104),(14,1139534415615680718),(15,9298122889581065306152),(16,23295492524725539688649046368894754992479501754374),(17,29139205824517),(18,309515236287600690278674423861),(19,1148541065181716533),(20,17047003262),(22,16980385985),(23,81922811281449),(24,309517048790827837243093418009),(25,77078097838974297084166184),(26,127008962355252),(27,42374254102383835093981005065665028137),(28,16913006716),(29,1013427576855248936),(30,5132024103121443125865275728502825),(31,121504558489629),(32,9798992004),(34,14456794668666924536489712367167520786),(35,7121298999746991915048),(36,468418346275381273),(37,102266460979240),(38,7674638256168252833927),(39,76472491059861889315405864),(41,38388006936220543708831804),(42,8523409190180356620313),(43,8523427190833897922695),(44,4612122903879488962585),(45,9076798002144061571207),(46,140203236565127),(48,127558718431396),(49,262474724126350174289821769757),(50,130306959990909),(53,6509764628),(54,563003284164976669),(56,68912756696696125531791401),(57,475406757781021659210950443033),(61,5172586444937104365172163575447592),(62,6457112606110146134056),(63,75325540171817),(64,563005483926134801),(65,68010194789996373361197108),(68,20937592538597162213959809439333818386),(69,8301958159064376705157),(70,554634920442859949395043328041),(71,9408848405968622420065),(72,38387305919393553212219417),(73,869295894159401012),(74,572010483352567837),(75,1148539965199360025),(76,68723033743380),(77,53329065615382),(79,77077286141694959428575256),(80,42373787515342087948130821172220993561),(81,68723033743385),(82,563008231967301657),(84,42373645592948756295275794279140950040),(85,515045321926039550268365897769),(88,572015433302425665),(89,463925193283641369),(90,32988906004525),(92,47833453936662),(95,4686036000757518966806),(96,262463237560077312398479917060),(97,16040190086),(98,52291945363584463420923956),(99,127008962699471),(100,16980386006),(106,2150175606465101724096830399414301),(110,30831187460372798630068228),(111,1139536614907363414),(112,77078319168370286485373024),(113,1787965337627672585),(114,103365100068916),(115,66497856856305024539598900),(116,140202765942880),(117,4685950412570973413401),(119,37782843009601085119152153),(124,262463238002839705313404461076),(127,2109618206736825469839018255638549),(128,8322211864),(131,218259367059460),(134,495452590436827177),(136,119989651124392436487471108),(137,123709890871320),(138,3914970572158331010509571885309973),(144,8302003212649144778777),(145,4501284810151336230941),(147,828752501322260532),(149,117656200593472),(150,127008962724045),(151,1108009218291196102),(153,140202094542912),(154,833201118925619224),(157,1139518470817554580),(158,572025879065714767),(160,77076142290418558675877928),(161,15089999660526313381934),(162,139103321989173),(164,923344037020311688),(165,15101255840),(167,8523620411),(168,66498963579883003948712076),(176,29138736037893),(177,9335097462319497199820),(178,3763572676488044281881),(181,8560118009300698333224),(183,1148544913605656640),(186,6510272550),(192,572014334193311791),(193,58830784634918),(195,631416523388494323061677793321),(198,1108012517094187048),(205,172881056695185275556332245608118544809988),(207,3837386693622905561120),(208,216060880781411),(209,127008962027560),(210,66498890018086140924567605),(211,4021840609816753848364),(212,140200686117036),(218,1148541614803247264),(221,8523726873),(224,722988418703555085364703068164),(227,90718635196456),(228,125905154768936),(229,454892702644117542),(230,7564011834922329342097),(231,125905155432500),(233,1026915284114505769),(234,15032918049),(235,4021840619162602684460),(243,6980165639),(244,572025879065534511),(245,4612163447820202090521),(247,139103255052384),(248,9076843046387410395271),(249,95668719894569),(250,126455515504777),(251,572015431222042649),(253,172884213733463819398723349341585698930732),(254,33551455035463848864268334),(255,1135012667535564822),(259,47833453936665),(261,139103322169540),(262,122602459422802),(263,628949710843938551177476055065),(264,11953958589105315053572),(265,32946918338680239438708780),(267,128105520898088),(269,8560118009300832780328),(270,12886417449),(271,20771337599837721755763337266649415684),(272,8560118009300832550952),(273,4612154448320548741165),(277,117656267792470),(278,126450682830873),(280,307041168638452088749129302044),(285,4686036005705455689772),(286,204817),(287,20771337627079959329080285947213783072),(288,4161183751),(289,126458870440032),(290,102266259734690),(294,463926289104052231),(296,65286606431654343961124905),(298,118761350340756),(299,869298643609600052),(300,1067459227310989472),(301,106114751766568),(304,609137833884810179799797645457),(305,468429891147636781),(306,123709487816756),(311,1062975419294580776),(314,10537312308),(316,69825900986415),(318,106114751782952),(319,631425288912419899384035377314),(320,125358687723606),(321,138553901154409),(322,1148544913941979177),(323,4362412057),(324,14966317081),(325,9334921797192131969076),(326,1148544913673560254),(327,1134989028707237940),(328,15638241320),(330,4362461201),(332,103914653884478),(334,1139534415682797773),(335,76776124467294250498990101),(336,17614096554156082120614521895129235460),(337,128108608659496),(338,76473819419125716253704244),(340,67103352950395507575676969),(341,1139538264443027620),(342,571997517454922756885505613864),(343,15638257704),(344,106115287646248),(345,11879456808),(347,43985163067417),(348,38388006927186405009727496),(349,68725987041312),(350,32040371606448308874321928),(352,57181517570055),(359,12550823988),(360,122607560253492),(361,17614380562365940487211595967660310544),(363,8449590683741196812328),(364,1148544913942257870),(366,7969939264491938611253),(369,9408970008657193992354),(370,68723033874473),(371,127008962355240),(372,722987209740900535980469157892),(373,1031448572635545640),(375,846777896961998900),(376,828760198978109492),(377,846774597487591476),(378,846777896022474804),(385,4686022491058282971183),(386,12886417461),(388,77077322904561673210830900),(389,3763527633344072458260),(390,9408947489559142916286),(391,6789194542828612812839),(392,69823015378970),(393,4686036000755170156597),(394,1139534415481471191),(395,69823350874134),(397,7114072089),(400,138551350878261),(402,2535563674878206124311999018237984),(404,8523235353),(406,123151745294361),(408,4686036001857030864941),(414,7969556445325311778857),(416,238718270792998917),(417,138546787393569),(418,68009198652320438107217960),(420,12953460776),(421,842263300809064500),(423,563017030140936269),(424,106115557072948),(425,53332153065504),(426,139101174472756),(430,9076816018191838306356),(431,139102583783488),(432,139100905775156),(433,463926291520200745),(434,56630687834137),(436,828752501322965044),(438,1148544913002471464),(439,262463238002884740209696759812),(440,69827377766429),(445,8264704353255859699777),(454,74357719601440902502604825),(456,69827377856572),(457,17047216301),(463,563017027993190445),(467,9408879935014238167202),(468,138551351017578),(469,5838807047),(470,56628070391816),(471,68727664771117),(472,309517049934530476161894809632),(473,68725651234869),(474,74357719601440902301278233),(475,436884902009765913),(476,562985690569449504),(477,37782843009586240235577376),(483,1148545463831027751),(484,35735805804561),(485,9335178519965226082357),(488,1000287592114193723623049928733),(489,14905446628856175140901),(492,572025879132741702),(494,1459221259950268420),(496,1130524466507579525),(497,140204712902871),(503,3910988990995329368068),(506,68727664648261),(507,1148544913942167758),(509,9408884439713913167897),(514,4095636603756207259692),(524,69823350931504),(529,15053020595190753755202),(533,8523409190731657134287),(544,314473645979548504753575411756),(551,1148544913673674942),(555,139653010145321),(557,123155771826209),(567,563017029201076269),(569,5111741694122328030623351260332189),(588,702630265440608280),(596,1801492083522560018),(600,8322375767),(601,311992023466418580665611681858),(602,77078245480472634096861318),(603,21442624430087),(611,572025879400980509),(613,572025878663061551),(615,85768417280087),(617,58337054090517623159799948),(619,2147688455),(626,8523259929),(631,68725852823612),(632,9335079445721628950732),(636,38487470710809),(637,69825498677277),(640,51682885181459),(641,562985691106353184),(647,53331481591837),(651,1139466786656657432),(654,1148541614735728785),(662,572025875709927444),(667,4990022472863264538348699038982152),(670,53332421566486),(684,869298094524833937),(687,314474552710721136029979852844),(694,2576175538225075449395465035399212),(707,88517196308560),(711,9408839333890665005097),(712,140203236548798),(721,1044962121573064870),(722,69823350874141),(723,722988418740655753939327975428),(724,1044961022799651021),(729,1946361864),(731,1148555360443310255),(739,105562780213273),(740,68723839246356),(746,468430990793498671),(750,572025876515299369),(757,486445391383175204),(760,56627600588825),(770,68726724976693),(775,8707908163813708087502),(776,563003286043729945),(777,68723436593188),(778,468429893093924934),(783,1639378441399271468),(796,1648378493358686254),(799,4706091024053079385222146354610201),(807,1144045712428351662),(832,3837377657284981997573),(835,8449622216636043550926),(844,3209967684045510975492),(862,314468808874110320605791567888),(867,10804731924),(869,4686022491057880162372),(872,69826371108911),(876,140203706269886),(877,68723839246368),(878,37782842964545845110054937),(879,1751936540138848260),(880,8523137049),(882,1787965337157812228),(883,563017027187785773),(885,1823994134176776196),(889,1067409743313969188),(892,19949194611137382822494212),(895,3252517),(899,6308945939),(901,14352044320389790793794),(902,1783483730447679532),(904,1819512527466643500),(905,139103322169532),(906,106115556941876),(910,8523620377),(911,454899300049461268),(913,990910128676118580),(915,3318085),(916,314474552710721136029979795500),(919,14942340130748496445506),(920,14610298737421724516418),(921,1787978535861379090),(922,3285359),(929,68916889231285581740482612),(934,81922609283096),(942,125358822285364),(952,9408708773485896532020),(953,56630687809558),(957,1139548159443738676),(961,16979828788),(964,896305396288897076),(966,22541666271249),(967,631406847849362325410199158806),(973,262474118076930293647676858374),(991,139100570230836),(1000,140202833797270),(1001,5839003701),(1004,584376917884796147473044504628),(1016,1044961019980455988),(1019,66498890018109781162639412),(1024,6912925761),(1034,572024229798355023),(1038,572025879132758024),(1040,5839003698),(1046,8560329651539981877273),(1048,8523538485),(1050,4026966036),(1057,314474552821518694062750154812),(1076,6510272577),(1080,1013431426019229760),(1083,69827377741886),(1084,8523849822),(1087,53332152991769),(1088,9408879931164470018088),(1090,56631157776406),(1091,8523849825),(1093,139654889177175),(1094,47830903496724),(1096,56630687637529),(1099,8254898198),(1101,13429792686745225437225),(1102,4161183766),(1105,828752501322186803),(1106,712771),(1111,15435898904),(1113,105559626350625),(1114,391847254589407257),(1116,4058752127208035762239),(1124,32038969428721474224758790),(1126,3557064724),(1127,139103590645948),(1128,139104060145843),(1129,262470492037476332793191841836),(1139,69825498669118),(1143,571992889958408224),(1148,69823350833184),(1149,8781713125361339580508),(1150,17593863946245),(1151,9664012297),(1155,69827377741889),(1156,4026966052),(1158,572010484829143110),(1159,35737282281494),(1160,4161183782),(1163,69823350874150),(1165,69827377725500),(1175,9298230997419579277484),(1176,454902049835130905),(1183,4095636594410358423596),(1185,53332153065494),(1188,140203236532443),(1192,1139538264443338916),(1197,9408947485158948569250),(1199,9261238420729274294334),(1206,69827377405997),(1213,1044961022799282309),(1215,22542136057878),(1223,47833118089236),(1226,9408852906269715611783),(1228,1108009218291196054),(1233,118761685811348),(1236,139103657705574),(1239,468400752277372953),(1240,69825901289497),(1241,4058752127208035762198),(1245,1013430876934693071),(1250,314470321470415540720478142508),(1252,8523849815),(1253,1013427577928990736),(1256,9076870067985173766183),(1258,1010196854899879905402200621122),(1261,139105000005820),(1264,69827377856604),(1265,140204511650014),(1266,9298194909239468957721),(1270,1040457422433992870),(1273,495453140528324646),(1281,1139516821281816738),(1283,69827377872958),(1294,8389140509),(1298,55531914207237),(1302,2150190453584585897409895756611588),(1303,723016526376655785801453731844),(1305,6510092348),(1307,1148475086497046553),(1311,4160954387),(1312,572010485097168925),(1320,8523726945),(1324,8523227183),(1327,8523595835),(1331,120960776290325),(1334,8389484636),(1335,68726054076475),(1339,69827176046639),(1341,3837386691975114801231),(1342,37480722203628425615786028),(1344,32038895664264827462058000),(1347,2751725593),(1348,8486367012867899990041),(1349,6509895705),(1350,468430990793490473),(1358,563007134804754509),(1359,139103724937380),(1360,468430992672809039),(1363,1148545463832150192),(1364,486445941273698372),(1366,980486898419940586668159139869),(1367,468429892825489444),(1368,15089733919008555704326),(1372,57180846399558),(1374,59380540940324),(1375,120960709066900),(1378,572025876515348512),(1381,68723839295520),(1382,468427692124086289),(1385,269902968640626434001976442908),(1392,69827377766462),(1395,2147688468),(1397,53332622827552),(1401,7181320242),(1403,8523726907),(1404,3355754521),(1405,314468809833471633322033012780),(1411,14905446628855839596585),(1416,21103644601263457654040081686669410348),(1419,999917878961684551),(1424,9076798002144061571218),(1427,122408425186410819356295234),(1430,563003286043754525),(1431,106115355779234),(1440,572025876515299353),(1444,69827377872990),(1447,17114833101),(1455,6510207008),(1457,56629211316271),(1461,454896551270432809),(1463,9408902454662783434928),(1466,563017030878896181),(1468,53332622385169),(1469,60480119693319),(1470,139105000005852),(1471,1148544911525945506),(1474,119687567256963715040862274),(1475,53332488675353),(1487,1108004270018969750),(1489,563017030409134125),(1492,140204712665245),(1493,2150168177918503742550628370685956),(1494,47834259308569),(1496,51682885484566),(1504,436884899660742676),(1508,29139004497942),(1512,6510329873),(1513,563000534513369133),(1515,69823350833177),(1518,1013431976714305681),(1520,140202833731774),(1521,68723839320093),(1523,1139548160517439645),(1529,139104060186781),(1534,69823350931481),(1536,1148557008301646014),(1542,77078319204407881946759340),(1550,139103322169492),(1551,55528894308372),(1558,56630687506451),(1560,69825901322327),(1564,47830433693704),(1571,51682885287961),(1575,1040471),(1576,1026939474309972100),(1578,572010484829003801),(1579,69825297104934),(1585,6107619353),(1588,47833118089224),(1589,53332622811168),(1595,67625804152854),(1603,56631627538473),(1605,12818505781),(1606,69825901010991),(1615,47832916992025),(1619,47833118220313),(1622,140203236565158),(1627,68725986926624),(1634,292763115857379348),(1635,11208220697),(1637,51682885550105),(1638,47831507476500),(1639,69827176546369),(1642,105561505751093),(1644,571992890361118765),(1649,140203236565190),(1653,1139536614571647133),(1655,238715522013962260),(1659,2662693),(1661,129757876101316),(1674,14905446628856040955950),(1683,562985691710447648),(1684,79169199546392),(1687,47832312815641),(1691,1148547661311639727),(1692,1139531664957227170),(1694,4612109407376003186714),(1719,1013431976714281105),(1726,1112516666678870180),(1733,307041168638452088749129244700),(1747,12415574057),(1751,126456722956352),(1768,6913007703),(1770,15436906601),(1771,15301681176),(1775,436900845666435081),(1781,22542136057876),(1782,85768416796696),(1786,125357211328576),(1787,139103053660188),(1792,262463237855265752723526688774),(1798,125908712800453),(1799,436884902144081945),(1804,69822545518633),(1808,55529364168745),(1814,56628405936153),(1815,76472675329111253364154409),(1833,47830702170120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733369 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x394008825f04c1 0x134c06281cd0a42 0x1e0404282750012 0x59c0bb816d0eca) (w 0xad411984ab0152 0x3c345895b06a2 0x40478027013e 0xcb43c94009812e)) (q (w 0x17e40708009101a 0x26004800d07c6 0x300401b828d03fd 0x13a4006889d06d6) (w 0x9e00487d101e2 0x10ac2e4811314cd 0x13a425587970f16 0xa3418640378012))) (q (q (w 0x61c44e836b006e 0x3c4274868b004e 0x342fc80090fa2 0x59c2428594804f) (w 0x9c03c811d056e 0x1f4407884e9001a 0x1a2c004812f07ce 0x13e42c78796804f)) (q (w 0x146400883d50856 0x1e2426082551346 0x265400685f9004e 0x4bc1f384e90956) (w 0x26007868b0012 0x159c0088b4f0f39 0xe2006c0090ad2 0x15a42b38011169e)))) (q (q (q (w 0x17c0a440278012 0x1df45e4811d0f72 0x21441a18bd101f6 0x14ec0068027169e) (w 0x15a42b380110ac6 0x2d3c00840278012 0xde00485690ace 0x218a042ce0d157d)) (q (w 0x135c158836d0042 0xd0c16b885b0072 0x1b1401b88510f3a 0x159c00885630956) (w 0x8601380090ad2 0x1e640ea83250005 0x84000878b0f26 0x1b6a001c0090ac6))) (q (q (w 0x12dc150402783aa 0x8c15d8b5f0232 0x203445980fb15f2 0xb140018cd5004e) (w 0x159c00884390ac6 0x401080090ad2 0xe3c10b83be8007 0x2bc061809d0cc2)) (q (w 0x21c0a4818f009a 0xd245e887650936 0x15f428887808047 0x440118ded0a76) (w 0x2429d85690ace 0x382013c0030042 0xde00485630486 0x15fc20684090029))))) (q (q (q (q (w 0x5607d8173023a 0xc1b68037004e 0x1a9c004853b0002 0x4b46eb40038042) (w 0x5c40184027915e 0xe61578b6e8063 0x8fc0cf81430749 0xacc22980390f2e)) (q (w 0x1d942118485157e 0xaec2bf82750a66 0x1b43c08bd116be 0x1e64013879502f2) (w 0x10e429d80010f16 0x4400182d70042 0x9e00485690ace 0x28ba01cc00100b1))) (q (q (w 0x1c8c2cd88fd0dfe 0x203c03980fb0e62 0x141401c88130f4e 0x18445af82bb0afa) (w 0xb5c01084390a76 0x159c00880030002 0x9c0b980090ad2 0x158c03d8dd4804f)) (q (w 0x15a42b3801105ae 0x8401380010012 0xdec40640278006 0x158c013884d103e) (w 0x1e02013c0090042 0x34dc12b40238046 0x33455f814108a6 0x141428880230d8e)))) (q (q (q (w 0x59c2bf857d090a 0x8429d83490ee2 0x242b485670022 0x3c00180270562) (w 0xc1b680368007 0xe01086a7004e 0x1e0413a87150399 0x2c1c1d240218eca)) (q (w 0x1d2c44d878b065e 0x10e4190870b0e5e 0x15a42b38011169e 0x141c2bf84870002) (w 0x2429d80030afa 0xf842db4023801a 0x13404e807f005e 0x63c0438027815e))) (q (q (w 0x1e043b282bf0292 0x121424685050046 0x1a2c2bf857d165a 0x15a42b380110a76) (w 0x3600680030012 0x9a011c1d50f15 0xafc0a480870a66 0x5b43b287810936)) (q (w 0x340b3802317a2 0xc2b1853b0d16 0x242b485670022 0x41dd878a801b) (w 0x63c3a140238f32 0x1c545e880850eca 0x1414288878104ea 0x14ec25580230afa)))))) (q (q (q (q (q (w 0x2d3c006879d0006 0x242b485670022 0x5b4010878a8047 0x8c0b381d502ee) (w 0x159c0088563001a 0x2a1c006c0090ad2 0x3600681730006 0x8600485630f26)) (q (w 0x382011c003150e 0x5a440687af1752 0x17e4010802302e2 0x242b1800d0006) (w 0x23346c588348007 0x18343048cce8013 0x432010c0b1001b 0x205431a83eb0cca))) (q (q (w 0x271436888d28047 0x1a40f18200804f 0x1e54675878a805f 0x405840378f3a) (w 0x1c9c1ee86ca8073 0x2dac3a781b10426 0x1814193889b0c26 0x14343488227058e)) (q (w 0x414372404d8a0e 0x191c2d4801080b3 0x1a6331865b0cf6 0x245a039c2a30b79) (w 0x534389407b83c2 0x4203fcc1d0296 0x23e14e83151376 0x1a204bc1a50981)))) (q (q (q (w 0x1a634e8b7d0c42 0x3ec2118ab10231 0x15742b08686813b 0x2a60c9814a813f) (w 0x42009c01302a1 0x912056c5330a42 0x3c12b40af801e 0x30e0078a028177)) (q (w 0x2dfa062c00f165d 0x3c69c40cb801e 0x38600787f6819f 0x11ca076c00f04fd) (w 0x3c1d340f5801e 0x41600782ac81ef 0x12a086c00f0689 0x3c171404b801e))) (q (q (w 0x13e007804e822f 0x23a007c00f0611 0x23e2748527013e 0x80a02cc10b00b1) (w 0x5aa085c1dd0302 0x1ca096c21b03ea 0xf546be40738b3e 0x4de12d81a88263)) (q (w 0x4962a881251a79 0x4e616d8e0105bd 0x5065be867b12a1 0x28b2034c06916f9) (w 0x9043cd4147944a 0x2de429d85368293 0xc2c06c80dc829b 0x5464d4886281bb))))) (q (q (q (q (w 0x22120aac5430111 0x204a0abc3ed0f1e 0x21ac4338ccf005a 0x202a0bbc60d0c12) (w 0xf9c5cf4179805a 0xf5408d84f901e2 0x13a460e820b019a 0x21120c3c68d00f2)) (q (w 0xb94060417982f2 0x4e00980aa8183 0x21ac53684c70a29 0x2ae303841d0842) (w 0x4e043808b0025 0x2ac41d987511135 0x21e66683ab0dba 0x1e72045c18101f1))) (q (q (w 0x12ac16e418f805a 0x1a443c0833b09d2 0x5320cbc0030f3e 0x21120a6c189091a) (w 0x59442941898192 0x59441d41998006 0x20620b2c0010332 0xc43781450636)) (q (w 0x13940b281458312 0x2194001883e82cb 0xc0dd886a8333 0x5960b286091082) (w 0x67643780031089 0x59207ac0f50779 0xdac2c841a5989e 0xabc0d4cc9f076a)))) (q (q (q (w 0x13240a8863d0d12 0x59400281a510de 0x7641f389ec82cb 0x6ac1ea820109f2) (w 0x17e43108a9f19f6 0x182c03841a580f2 0xa7c40c40718c0e 0x21ac0008019183e)) (q (w 0xc0d2885310ba 0x594272819d0332 0x211c00c81328363 0x40d881ef1082) (w 0x66272819d02ca 0x67400c81870311 0x660b284e50332 0x640b281030135))) (q (q (w 0xdac14683a88137 0x26c42884b1193e 0x140a884e510de 0xeca00cc0190992) (w 0x2aa04dc60515a6 0x21c6668ab10e8a 0x202a043c0010756 0x532055c8190006)) (q (w 0x12dc04e407580ea 0x5cc2a0854b196e 0xc4358af9002a 0x5616280010256) (w 0x1eec00a80a910a5 0x4ac00180ab0146 0xb141a080c0802b 0x21ac00a883700f2))))))) (q (q (q (q (q (q (w 0x139400c812b0006 0x20ec0018852813b 0x210440d80a48147 0x20dc43580a48183) (w 0x6404e80c10006 0x20dc06e409d89ca 0x41407a83be8183 0x214c0c98c9f06d6)) (q (w 0x1eec15783490182 0x30635388651032 0x209c42580ef170d 0x377c08e40dd90be) (w 0x3f443f854702e6 0x3760b780dc81df 0x140426a83850089 0x14ec1628c9f15f2))) (q (q (w 0x2c0c9852917ba 0x3f441388110f66 0x34bc06080ef01ba 0x11600c809d09ca) (w 0x441f484391755 0x220429d856509aa 0x252400d8813100e 0x30407780dd008a)) (q (w 0x34bc63180fd02c2 0x11604e84e50032 0x30631e86890351 0x140c0688379000d) (w 0x19c56583a1074a 0x5c44c781610792 0x11419780fd18d2 0x2e12003c09d0032)))) (q (q (q (w 0x440838ccb0872 0x14746b781b50a76 0x212c3d9800b0a52 0x3f4631885f10ca) (w 0x21e0778086808b 0x7ac06085fb00e1 0x59c02280870bf2 0x3f40778161023a)) (q (w 0x427280191a5e 0x1e04e800700f2 0x11d46fb80690c9d 0xa44310865b0cc6) (w 0x11614882aa8033 0xb4429829f00d5 0x674055812b0006 0xe2c503406989ca))) (q (q (w 0x156c04d406b8c6e 0x1c61938a5f09de 0x5200bc497002d 0x8200ac06909ca) (w 0x22c5eb40218002 0x5400685ed02e2 0x842034c001000e 0x1bac07183f1049a)) (q (w 0x17b4388870d0e4e 0x6041c583a2810f 0x2ff418f85ed010e 0x34406c800d02e2) (w 0x21c1958bfc810f 0x21e003801500d2 0x206c419807f0f51 0x35c0108087103e))))) (q (q (q (q (w 0x545a0801500d2 0x1c0417485d08043 0xe8c375826b04e2 0x3e41b780f3033e) (w 0x46408f806700de 0x3a442940698bda 0x1a60b8806880df 0x1c03481711989)) (q (w 0xc4354069802a 0x84034807f9082 0x206c001883680d3 0xedc1e98e0e810f) (w 0x135c3758d151212 0x5145b1806f0316 0x364043807f058a 0x21c034803101a2))) (q (q (w 0x1c00a802100fe 0x128c5508088802b 0x2eb444289b30baa 0x17b40818c9f0166) (w 0x22944d88c2d07da 0x1a00ac007002a 0x1cba003c0151c5a 0x143c5208b2715d6)) (q (w 0x86388816d002b 0x1c3cc80010012 0x7642d180108013 0x33c17d85310a3e) (w 0x22018c269070e 0xabc3ce8031029e 0x1e2c001879f058a 0xc3cf8887000e)))) (q (q (q (w 0x2600387970f22 0x1a605480990f01 0x1e2c0048793031e 0x2332004c0070f22) (w 0x1e72037c835049e 0x22043c1ab153e 0x34a41d1400980de 0x1e6c10d8a590566)) (q (w 0x90418f81d90356 0x20d448b88cd060a 0x1e5c157879906ee 0x1c001879f072a) (w 0x560c280148117 0x1e7c04cc7990071 0x276003809b8006 0x1c3c8808b0011))) (q (q (w 0x14b404387948117 0xcac003871f05c2 0x1e7c3cb80090116 0x2600387910006) (w 0x634307851f019d 0xabc063859f0c42 0x52417d40878d1a 0xb1400387990712)) (q (w 0x63c3c98031029e 0x1e7c16282af0f3a 0xc600387970006 0x1e2c001879f110e) (w 0x65a045c0070f22 0xc404587930152 0xc600387910f16 0x98c3c083d50275)))))) (q (q (q (q (q (w 0x1e540dc8909066e 0x1e7c4b6879d010e 0x1e72045c0070006 0x22c6eb808712da) (w 0x1e7c3cb878b0062 0x33400387910006 0x2c43c940318012 0x1e7c3cc8001183a)) (q (w 0x33400387910006 0x1e72004c0310012 0x1e7c00080090626 0xc400387910006) (w 0xcac05a84188013 0x145c4e4879c8063 0x5ba043c009000e 0x6c24282590b0e))) (q (q (w 0x2a9c645865b181a 0x145c157863d01ee 0x1e5c264878b0692 0x1e7a045c009000e) (w 0x1f4c003808b010e 0x8411840098012 0x1e640008835029e 0x63c00482790f26)) (q (w 0x1c001879f0f16 0x66c4644021858a 0x196c3198b7b15ee 0x6431080d301b6) (w 0x1e6400087950522 0x1e7c00485ed0b8a 0x9a043c2c5000e 0x239c31a85cd0c2a)))) (q (q (q (w 0xe24528854d1222 0x9e40108087029e 0xd243cc8001058a 0x242f687930f3a) (w 0xc3cf878b031e 0x1e7a010c0070f22 0x1e44013c003110e 0x1c0344087800e)) (q (w 0x34c0f386ea80d3 0x4054878101b6 0x1e6438885ed000e 0x1c001879f191a) (w 0xc440af82fc8117 0x22c1c08a5f064e 0x1e7c043879300d2 0x1c3c587910006))) (q (q (w 0x8600482c50042 0x1c010809b0f21 0x13c44af83ca80d3 0x12ac1bb808f09d2) (w 0x21c0348792810f 0xc3cf831701e2 0x1e7401080070f22 0x15d45624069800e)) (q (w 0x20542838b1111a6 0x1c42af40878d22 0x1e64000837d0b4a 0x2dd4197891b088a) (w 0x21c001879f0d22 0x1c648d8b75088a 0x1a40f48691065e 0x243cc80010042))))) (q (q (q (q (w 0x1c3c880030f3e 0x30c32381628043 0x11403081410cb6 0x6e43ca82910c42) (w 0x1161a480070356 0x94c00c8abd0f29 0x242e28909066e 0x8400387910006)) (q (w 0xd24010879d008a 0x88a00cc0070f16 0x25b400c40458b36 0x1c3c880030f3e) (w 0xc401040198042 0x1e44001879f0032 0x2bec5034019800e 0xfb41ec813d0476))) (q (q (w 0x1e6400085ed1862 0x1c00480190202 0x322c08781568043 0x1e7c00485ed0032) (w 0x87a010c0070042 0x2ae4332866714f6 0x4245e986e7036e 0xb14160806f1212)) (q (w 0xc619c85ed07da 0x186348846f1219 0xb140188c770dcd 0x64080802107da) (w 0x2600387990012 0x38840d58a9f0f29 0x6600480071212 0x8628284fb0f01)))) (q (q (q (w 0x33ec46783df02c5 0xc606385fb0c42 0x3864031814f0461 0x242fc87990002) (w 0x1c3c5818f0f26 0x6418e80310f2a 0x1c3ce80030f3e 0x33ec00e803c8063)) (q (w 0x167c2fd8a9f0c42 0x38bc60e401d818e 0x1c00e87950a4e 0x1e4a00ec0090bf2) (w 0x1e74018801d013a 0x1e5c0138031800e 0x27c4cc4027800e 0x13a40548113012e))) (q (q (w 0x1e5406380070956 0x9c3c987970d1a 0x126419e403d800e 0x2400384e90152) (w 0x1e5c018803d00c7 0x9e00380270f26 0x9c3c5832f00a5 0x1e5c01887990002)) (q (w 0x9e00380030f3e 0x9a40a780d509f5 0x1e64000803f019e 0x8c3108bf30f02) (w 0x1e44001879f004e 0x4e2018c009000e 0x1e0436f83030592 0x29f45f9874b0d2e)))))))) (q (q (q (q (q (q (q (w 0xf5c1ed86170c3e 0xd8c2cd802f0bd6 0x8c01887950366 0x1e64000818f0f26) (w 0x242fc80030f3e 0x1c3ce8791004e 0x1e7c03d80268063 0x1e2c00380090006)) (q (w 0xc600387910062 0xf62fc804d0765 0x19ac25381470395 0x15b44f084f3034e) (w 0xd3c0ad8a810e5e 0xec45e887111692 0xf40358ae10a9a 0x243cc80010046))) (q (q (w 0x1e7c0188691004e 0x8e00387910006 0x69c16383830245 0x131c035891b088a) (w 0x2a403187810676 0x1a4401380230f26 0x1e44001879f0062 0x1c2011c0070f16)) (q (w 0x4011832f03d2 0xc434880270f32 0x1c3c880030f3e 0x23fc6d385588047) (w 0x92c19b82050f02 0x2743c58019063a 0x1e442fc801d0f26 0x1e740048023035a)))) (q (q (q (w 0x5b45564019800e 0x36c06986e50a9a 0xbc3cc800119de 0xc3cf8023035a) (w 0x1c3c880090bf2 0x2fcc3798036803b 0x1e4c00e87810a6a 0x8c0d6878b031e)) (q (w 0x643cb879d0012 0xa5c66c4019800e 0x1c3c880030f3e 0xb9400c80090046) (w 0x20c400cc0090046 0x185c35688fa803b 0x15c42758251067a 0x6400381010992))) (q (q (w 0x1e4a011c0090bf2 0x1e5429d8023051a 0x3dc64580cb0db2 0x6400384c90c7a) (w 0x8c00e879e8047 0x7600387970f16 0x1e6400085710119 0x640048101003a)) (q (w 0xa142274023800e 0x38843ca402787ee 0x13240118793004e 0x40400e832f0f2e) (w 0x8e00c80070012 0x7401185dd0f3d 0x2400c80070202 0x132c01e8710803b))))) (q (q (q (q (w 0x1dc08588d28047 0x17e41ec82d3004a 0x6cc30981fa804b 0xf643978023004a) (w 0xfb42fc8c31027a 0x19ac10686d88047 0xfb44f985d30c66 0x6464581e1004b)) (q (w 0xbe00e80090bf2 0xae4030807705a5 0x4f41ec8023008a 0x8e1f685f91862) (w 0x74011802f0f3d 0x1e6400480190202 0x20ea003c0070002 0x12c4420400982f2))) (q (q (w 0x760bb884c8033 0x8e3dd80030f59 0x2752017c4a90ce1 0xec40540318a1a) (w 0x186455440379076 0x45c4f1403d87ea 0xfe16c84910aca 0x116003836117cd)) (q (w 0x2bc026c00706b9 0x31c0c682eb1c1a 0x1c346859f006a 0x67438e879c80c3) (w 0x18c62a879c80c7 0x30b429e808880d3 0xfb410383731172 0x1ae08189430bda)))) (q (q (q (w 0x68c01984af0c7d 0x17467186890522 0x17ec1fd4033800e 0x5441fb8ce308f2) (w 0x13243ce883300d6 0x18e034886f00c6 0x67413280eb0f71 0x219c419879d108a)) (q (w 0x1a6003806310a2 0xa444d8882d02a1 0x1e7403483770992 0x5441418a3680df) (w 0x18c4288291007e 0x21bc3ce80690992 0x9c107406f80de 0x18c42889e50bf6))) (q (q (w 0x1bc3ce80690992 0x1a61b4804080c7 0x86c0b58051051e 0x72414883490fe2) (w 0x18c40b80070562 0x9942d987b880df 0x1e7403c871d10a2 0x1c037819d108a)) (q (w 0x279407b888a80df 0x18c40b84c9003e 0x18e003879d00de 0x5404a83d10745) (w 0x1e2a00ac37708b6 0x1143c08015009e 0x1e4c45787970cf6 0x1884148806112a2)))))) (q (q (q (q (q (w 0x1e6400081c9011e 0x143c880030f3e 0xbca00ac063000e 0x13e00386c1097a) (w 0x1be1bb845b0741 0x23c037871d1019 0x13c1aa831d008a 0xa444a8867b0d06)) (q (w 0x1c0e4862104de 0x2ac51980a2808b 0x13c18e8355008a 0x2544137867b0d06) (w 0x1404786210522 0x5403180070392 0xd5418d835e808b 0x9bc33d8683009e))) (q (q (w 0x724310829112a2 0x5403180450032 0x844674015800e 0xe43c583550f06) (w 0x1c001879f0f32 0x23c3c9401980c6 0x1eca00cc0630032 0x2443df80ff03c2)) (q (w 0x3410e8deb12fe 0x17e400083950316 0x2443d34021800e 0x1c10e88130f7e) (w 0x217c04887b28073 0x19ec3ec81ab0be2 0x1e0c46789db11a2 0x1684010803906aa)))) (q (q (q (w 0x8600386210002 0x46f580ff12fd 0x7840b980070bf2 0x6942d0802110ca) (w 0x5400c800300c6 0x8743df87ae8043 0x1c000839501d6 0xd5415289da8073)) (q (w 0x17c40d58039101a 0x214c42580070c42 0x8400e808f034a 0x18c00180150032) (w 0x18c002822a8033 0x62c54340218032 0x1e4400a80210256 0x5603180050032))) (q (q (w 0x6400a80df1075 0x212a00ac063000a 0x1e6405840199122 0xe65f187808043) (w 0x1e4400a879304ca 0x1e2c1bb8099000e 0x13e1b88014808b 0x4b40b5819500f9)) (q (w 0xd240a587f10436 0xac40e480610522 0x13c3c98063800e 0x11415880930f02) (w 0x313c00381c90f22 0x13e4438014808b 0x1e4a037c36b1519 0x382038c015110e))))) (q (q (q (q (w 0x31c097805b0226 0x14ec15487970d1a 0x17e403884e910f2 0x1c3c884ab002a) (w 0x164c032865880b7 0x281c31988770a76 0x114627805a80cb 0x1443a68068808b)) (q (w 0xd243f8821b02d6 0x14600381c90522 0x1ac435781430061 0x3b4134865d0c2e) (w 0x11c425a81f30d1e 0xa14344863d08ba 0xfdc6718cad00ba 0x1c2fd80350002))) (q (q (w 0x2e44e883008063 0x1c0e7897a80b7 0x1e44434879280bb 0x1143cf80698006) (w 0x1e2c09a805080e3 0x1c6003807100a3 0xa4401f88010f2d 0x1443cf80030f22)) (q (w 0x146003804500e2 0x1e5c07b80310f15 0xc3c887991ba2 0x11400a87930f3e) (w 0x1bc012403180a2 0x9c3cb81e107da 0x142c09240258f22 0x17e4012406f8946)))) (q (q (q (w 0x1e7c00180510062 0x4c45664025808a 0xcb4406403180ea 0x86a028c025008b) (w 0x1441588349198e 0x940e4804f0522 0xac4049404f800e 0x405280aa80a3)) (q (w 0x13c03f8015004a 0x8c02f85b280e3 0x1c4158809302d6 0xc018877f0566) (w 0xa4405180250956 0xc600381c9009e 0x401880a50255 0x13c03f8025002a))) (q (q (w 0x18401988468063 0x13c01885ed0332 0x1c0284031804a 0x12945798730809f) (w 0x19c34c86f90222 0x32dc1a9811d11fa 0x1ac0c5806d1782 0x1c081853d0002)) (q (w 0x22e42ea815480a3 0xfb46168773110a 0x20640198daf1022 0x40c29e84c90002) (w 0x14600a8c4f00a2 0x30e417f80cd1145 0x5ac10d805f03b2 0x40c0e482910692))))))) (q (q (q (q (q (q (w 0x144030c0070562 0x212a028c0250062 0x184406803306ca 0x94627805110a6) (w 0xc6a018c0310992 0x340fb403380fe 0xb4a028c0330002 0x156c2a985cd07b2)) (q (w 0x21e40dd86e1047a 0x4846d780678002 0x2ac01b881300aa 0xc42b885a100a2) (w 0xea01bc015004a 0xde018803700c6 0x28740b883751169 0x15c057403b802a))) (q (q (w 0x4fc3d3404b8096 0xbcc0668275111a 0x394020804b059e 0xdac4f08391063a) (w 0x68c173882d0c2e 0x544d8881100e6 0x12e00382910392 0xfc6d78a371021)) (q (w 0x18401d804b1032 0xc401280370522 0x9f41878af88063 0xbd417880bb0586) (w 0x16cc573805f019a 0xde00382b102d2 0x281c693881d127d 0x7840ed82f90332)))) (q (q (q (w 0x1e46f5811d01fe 0x1c00085f90772 0x2b1422089068077 0x49a01fc69111de) (w 0xbe465683a10052 0x47406680ff03b2 0xfc2fc80791bd6 0x168401d85c50772)) (q (w 0xee00380150002 0xb2c35981d70d61 0xe641cd82fb0cd2 0x17c41d682490526) (w 0x1eca01fc07903c2 0x20fc425804b84ca 0x1c0be818b007e 0x24fc0ed89ae807f))) (q (q (w 0x20741cf83230736 0x341bb8053199e 0x17e403c80330d22 0x42d0803f0b8a) (w 0xe5410e803b002a 0xe32006c0250062 0x17ec42986890c7a 0x94653800c8067)) (q (w 0x684017400d8062 0x21dc31c87530e6a 0x664348881d140e 0xbe417b81e103b6) (w 0x37ac08e80b701fe 0x1c03c85f90002 0x60c12486bc805f 0x7842f883ad0216))))) (q (q (q (q (w 0x19a01dc0790bf2 0x542d0884b109a 0x33dc1ee403f8bf2 0x12401583f50382) (w 0x17c41d6803b014e 0x1a4403c85f903c2 0x12c41f402b800e 0xbc38e803f0056)) (q (w 0xae00385a1002a 0x1fc0cc81e10579 0xae03c85f90056 0xfe41f814b1095) (w 0xec095814b0145 0xac0bf817b007e 0x542d0802f02ce 0x2bc0f880408057))) (q (q (w 0x2140a9804d0252 0xd413a8715015a 0x31c2cf85fb00ba 0x2032017c0070d1a) (w 0x52c3d7403580aa 0x19201ac035005e 0x3ec1c4878d1396 0x5438e80351076)) (q (w 0x560b481670bf6 0x2ac01781690045 0x2a1c0b380150256 0x3401880250056) (w 0x52011cc4f002b 0x20a015c02501de 0x2840058bdd05a2 0x59c06687b30a52)))) (q (q (q (w 0x20444258079023a 0x1e443285b3000e 0x1c540628114805f 0xa440c87bb0696) (w 0x3342648033004e 0x1e408e800702ce 0x40c4488ccd005e 0xc403c802b0b66)) (q (w 0x8c0128015001a 0x3e003800e801b 0xbba00ac511099d 0x1c1a84023800e) (w 0x9e00382f2804b 0x1d0a015c00704e9 0x1c3ae402f800e 0xce00386f88063))) (q (q (w 0x1e0a01ac0070ef5 0x1c132403b800e 0x10600385a6807f 0x1c52024c0070f7d) (w 0x1c158404b800e 0x146003828a809b 0x7a029c007038d 0x1c023401f800e)) (q (w 0x1e00380e6808f 0x281c19183330809 0xfba02ac84310ee 0x12c011405780b2) (w 0x43409b83c08047 0x1e7202cc04b0326 0x843c5405d910e 0x1c74010c7930002)))))) (q (q (q (q (q (w 0x172010c021008a 0xd2022c04d0092 0x1b3c27d868f0a0a 0x1143c0854d0712) (w 0x1143c083710f3a 0x14201ac0210e3a 0xca408c82c3019a 0x1243d780fb02d2)) (q (w 0x8a022c793009a 0x2a7439840238056 0xd2411086e50bca 0x5a402f804311fa) (w 0x76401187af0b66 0x156c2a982c30cda 0x21e419486e1147e 0x207c02680fb0712))) (q (q (w 0x344248793109a 0x8401a804510a2 0x1e0401d805c8043 0x31ac5af81fc806b) (w 0x239c62b81e103b6 0x15340b6838914a2 0x8454580350002 0x16cc019811a806b)) (q (w 0x19b40ef8079144a 0xe2419486e1147e 0x34424881f01f6 0x8601080350f26) (w 0xac011805318a1 0x8e006804d009e 0x1cc40d78aaf075d 0x1e52019c5f50e1a)))) (q (q (q (w 0xb440788570636 0x3442d800d0042 0xd60068794805b 0x842b88dd500cd) (w 0x342e2802d10ae 0xa24590402d806a 0x8425584e90062 0xb442a868d001a)) (q (w 0x313c0068035107a 0x1c4c14c814a805b 0x179c01e40358192 0xf601f87908077) (w 0x8401e83770071 0x841bb80350f3a 0xe601d88d2806b 0x29dc235855300aa))) (q (q (w 0xdf447c8a0710ee 0xb43488ba3158a 0xbf401d8728807b 0x2e8c01e815d017e) (w 0xb448383770d22 0xbf405e8732807b 0x7ec39882cb14de 0x1a442cd803b0662)) (q (w 0xe2443b85530ab6 0x941c980468077 0xabc01d8796804b 0x45038633125e) (w 0xe240c786a70f32 0x1b140108349004a 0x960068dd7001a 0x3425580311641))))) (q (q (q (q (w 0x29dc34080568063 0x7f4398822503b6 0x1e02021c389005a 0x18644f08513007e) (w 0xec021403f8042 0x21e4503855b0aa6 0x1a443cc80010712 0x63c01285f5007e)) (q (w 0xd43c880210f16 0x7418d4025805a 0x9436280210ae2 0x281c304803c803b) (w 0x7600e83770002 0x268c38083d50081 0x19b406680790dd6 0x2b9c47e811d147e))) (q (q (w 0x407d83890652 0x59c26b802109d2 0xb401280210296 0xcc401c893e806b) (w 0x154c13b866d0596 0x1b8419486090ab6 0xb400081bb10f2 0x17cc01a40398d22)) (q (w 0x2c5c498402d805a 0x268c26083d50b06 0x37ac08e80cd01e2 0x12ac274814b02ce) (w 0x74405403580f2 0xa0401c401d805a 0x15c400e83950012 0x3401680250042)))) (q (q (q (w 0x4e0c880128013 0x74a004cc4f0011 0x564003802704ba 0xbc342800d0056) (w 0x340c9804b0a52 0x1e44001879e800f 0x1fc18d801d8012 0x9640080218012)) (q (w 0x74004886b0635 0xae004879e804f 0xac00280a510dd 0x24000886b004e) (w 0x9c0018790804f 0x59c5ee8764805b 0x2a74469890f052a 0x14ec2ab85511746))) (q (q (w 0x2ec444b866d0596 0x1e7408783751042 0x14a43cc8795000a 0x21a43c9800d0f02) (w 0x3401680011bae 0x1450e879c805f 0x1352016c02d005e 0xfec29d8c47078e)) (q (w 0x8b4017c103055e 0xb40108027004a 0x13c01b87ba8043 0x8440c879f0052) (w 0x13ac01140258012 0x3bc010878a804f 0x9400180210256 0x543c040298012))))))))) (q (q (q (q (q (w 0x3bc00480030256 0xa400f84eb0046 0x84001812b000a 0x560048571004a) (w 0x1e2c51b802f1021 0x8e00680211bea 0xa625985571109 0x9400180230255)) (q (w 0x9a011c0090042 0x9e026802500b2 0x5bc2f98a371095 0xbe00687931092) (w 0x43c03780810051 0x1e543c087650f2e 0xa600680090002 0x346ea8a3710a9))) (q (q (w 0x375451b800a806f 0x6c01480fb001a 0xc095802f001e 0x24012804d0042) (w 0x14011801f004e 0x9401080030256 0x115a005c009002a 0x1a4007c00b0012)) (q (w 0x3ec0ea897e802b 0x1b9200ac0150016 0x199c3358033144a 0x1344383837f07d2) (w 0x76c29e8bb109aa 0xeac0ba810f0a8e 0x4ac002879d0016 0x1e6400080030f26)))) (q (q (q (w 0x3c00680090f2a 0x5bc00c4001802a 0xc095800b01de 0x2a2400540038012) (w 0x3c0018000800b 0xdac02d4001802a 0x1a244f186d90cf6 0xe5d8853b0c7a)) (q (w 0x1e5c146836b021e 0x1e2c00e800b190e 0xb4006802b0f2a 0x4c008400f8002) (w 0x4e143800a8023 0x13a42b1868b0061 0x4e009800e802b 0x1e401a8e53108d))) (q (q (w 0x2442e80070f76 0x440c800d0016 0x360048013001e 0x394c0058c870f65) (w 0x1e40028037000e 0x21c400840058016 0xa345f085c70f4e 0x1e0058949002e)) (q (w 0x3ec003836b0005 0x47408d80cd1ca6 0x2c002807901f6 0x3400480150256) (w 0x9800f0002 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h60 h64 h76 h91 h100 h106 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733369 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4045,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1013 u28 28) u148 148),(R Z1814 u100 100),(R u120 Z2686 120)⟩,⟨Z262,(R u85 Z1157 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨Z521,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3495⟩,⟨Z791,(R u27 Z1566 27),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4086,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1040,(R u37 Z1885 37),(R u120 Z2790 120)⟩,⟨Z359,(R Z1206 u56 56),Z2064,(R u121 Z3143 121)⟩,⟨Z618,Z1503,(R u106 Z2362 106),Z3604⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3942⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u120 Z2839 120)⟩,⟨(R u65 Z437 65),Z1229,(R (R u106 Z2166 106) u122 122),(R Z3209 u122 122)⟩,⟨(R Z692 u142 142),Z1524,(R u15 Z2386 15),Z3742⟩,⟨Z908,(R Z1658 u128 128),(R Z2592 u122 122),Z3988⟩⟩,⟨⟨⟨Z146,Z4149,Z146,Z146⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R (R u120 Z2910 120) u128 128)⟩,⟨Z491,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,Z3318⟩,⟨(R (R u15 Z745 15) u143 143),Z1545,Z2413,Z3866⟩,⟨(R u27 Z945 27),(R u106 Z1756 106),Z2645,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u36 Z1825 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z289,(R u85 Z1169 85),(R u36 Z2022 36),(R u121 Z3036 121)⟩,⟨(R u27 Z528 27),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2333,Z3517⟩,⟨Z795,(R u27 (R u15 Z1572 15) 27),Z2476,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1048 21),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨Z400,Z1216,(R Z2086 u42 42),Z3166⟩,⟨Z651,Z1510,(R u106 Z2368 106),Z3641⟩,⟨(R u85 (R u65 Z875 65) 85),Z1634,(R (R Z2562 u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2849⟩,⟨(R u65 Z449 65),(R u57 Z1245 57),Z2170,Z3231⟩,⟨Z702,Z1530,Z2390,Z3767⟩,⟨Z924,(R u37 (R u1 Z1677 1) 37),Z2607,Z3998⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4159,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1129,(R u37 Z1971 37),(R u57 Z2925 57)⟩,⟨(R u106 Z503 106),Z1328,(R u106 Z2250 106),Z3323⟩,⟨(R u15 Z778 15),Z1551,Z2425,Z3899⟩,⟨Z959,(R u36 Z1770 36),(R u36 Z2650 36),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨(R Z298 u69 69),Z1182,(R u120 Z2045 120),(R u57 Z3106 57)⟩,⟨(R u27 Z532 27),(R Z1470 u157 157),Z2345,Z3524⟩,⟨Z818,(R (R Z1600 u79 79) u91 91),(R Z2484 u128 128),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2804⟩,⟨Z404,(R u120 Z1221 120),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1514,(R u106 Z2372 106),Z3665⟩,⟨Z897,Z1643,(R (R Z2567 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u120 Z2886 120)⟩,⟨Z462,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z719,Z1537,(R u15 Z2395 15),Z3817⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u59 59) u179 179),Z4007⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1133 21),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z512,(R Z1338 u122 122),(R u37 Z2287 37),Z3375⟩,⟨(R u15 Z783 15),Z1557,Z2435,Z3904⟩,⟨Z981,(R u36 Z1775 36),(R u36 Z2657 36),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1036,(R u37 Z1874 37),Z2770⟩,⟨Z333,Z1194,Z2052,(R u57 Z3118 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u106 Z2356 106),Z3547⟩,⟨(R (R Z825 u76 76) u79 79),Z1614,Z2488,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1064 85),Z1905,(R Z2829 u56 56)⟩,⟨(R u1 Z414 1),Z1225,(R u106 Z2156 106),Z3204⟩,⟨Z677,Z1518,Z2379,Z3689⟩,⟨Z901,(R Z1654 u128 128),Z2586,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R u101 Z1940 101),(R (R u120 Z2906 120) u128 128)⟩,⟨Z473,Z1305,Z2205,(R Z3261 u128 128)⟩,⟨Z723,Z1541,(R u15 Z2401 15),Z3823⟩,⟨Z936,(R u36 Z1725 36),Z2641,Z4017⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1143 21),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨(R u15 Z517 15),(R u27 Z1358 27),(R u101 Z2311 101),Z3417⟩,⟨(R u15 Z787 15),(R u15 Z1561 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨Z990,Z1808,(R u60 (R u36 Z2667 36) 60),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1014 u28 28) u148 148),(R Z1815 u100 100),(R (R Z2697 u100 100) u124 124)⟩,⟨(R Z270 u5 5),(R u85 Z1158 85),Z2009,(R u121 Z2943 121)⟩,⟨(R u27 Z522 27),Z1431,Z2325,Z3500⟩,⟨Z792,(R u15 Z1569 15),Z2465,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4087,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨Z360,Z1213,(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨(R u15 Z621 15),Z1504,Z2365,Z3613⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3943⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u120 Z2840 120)⟩,⟨(R u65 Z440 65),Z1235,(R (R u106 Z2167 106) u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨(R Z693 u142 142),Z1525,Z2387,Z3746⟩,⟨Z920,Z1659,(R Z2593 u122 122),Z3989⟩⟩,⟨⟨⟨Z147,Z4152,Z147,Z147⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R (R u120 Z2911 120) u128 128)⟩,⟨(R u106 Z492 106),Z1322,Z2220,Z3319⟩,⟨(R (R u15 Z746 15) u143 143),Z1546,Z2414,Z3868⟩,⟨Z946,(R u106 Z1758 106),Z2646,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u36 Z1831 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z291,(R u85 Z1170 85),(R u36 Z2024 36),(R u121 Z3037 121)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u21 Z1449 21),Z2339,Z3519⟩,⟨Z796,(R u15 Z1573 15),Z2479,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4091,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨Z401,(R u120 Z1217 120),(R u121 (R u106 Z2093 106) 121),Z3168⟩,⟨Z654,Z1511,Z2369,Z3645⟩,⟨Z883,Z1635,(R (R Z2563 u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2850⟩,⟨Z455,(R u57 (R u27 Z1248 27) 57),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z706,Z1532,(R u15 Z2391 15),Z3810⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),Z2610,Z4000⟩⟩,⟨⟨⟨Z152,Z4160,Z152,Z152⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨(R u106 Z504 106),Z1331,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3325⟩,⟨(R u15 Z780 15),Z1553,(R Z2430 u79 79),Z3900⟩,⟨Z968,(R u36 Z1771 36),Z2651,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1030,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z300,Z1187,Z2046,(R u57 Z3111 57)⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u85 Z1475 85),Z2349,Z3525⟩,⟨Z819,(R (R Z1605 u79 79) u91 91),(R Z2485 u128 128),(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2806⟩,⟨Z405,Z1222,(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z669 u69 69),Z1515,(R u106 Z2373 106),Z3666⟩,⟨Z898,Z1644,Z2577,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u120 Z2888 120)⟩,⟨Z465,(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u128 128)⟩,⟨Z720,Z1538,(R u15 Z2398 15),Z3820⟩,⟨Z932,(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u59 59) u179 179),Z4008⟩⟩,⟨⟨Z158,(R u21 Z1140 21),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨(R u15 Z513 15),(R Z1339 u122 122),(R Z2299 u173 173),Z3384⟩,⟨(R u15 Z784 15),(R u27 Z1558 27),Z2437,Z3905⟩,⟨(R Z983 u91 91),Z1782,(R u60 (R u36 Z2661 36) 60),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u37 Z1875 37),Z2771⟩,⟨Z336,Z1196,(R u120 Z2053 120),(R u121 Z3132 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2358,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),Z1620,(R u57 Z2490 57),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4124,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u37 Z1906 37),(R Z2830 u56 56)⟩,⟨(R u1 Z415 1),(R u120 Z1226 120),(R u106 Z2158 106),(R (R Z3205 u122 122) u128 128)⟩,⟨Z683,Z1519,Z2382,Z3694⟩,⟨Z903,(R Z1655 u128 128),(R Z2588 u122 122),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R (R u120 Z2907 120) u128 128)⟩,⟨Z476,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2206,(R Z3262 u128 128)⟩,⟨(R u15 Z727 15),Z1542,(R u15 Z2402 15),Z3824⟩,⟨(R u27 Z941 27),(R u36 Z1728 36),Z2642,Z4019⟩⟩,⟨⟨Z173,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3420⟩,⟨Z788,Z1562,(R (R Z2457 u44 44) u176 176),Z3913⟩,⟨Z992,Z1809,(R u120 Z2674 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4049,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1015 u28 28) u148 148),(R u36 Z1819 36),Z2700⟩,⟨Z287,(R u85 Z1166 85),Z2011,(R u121 Z2944 121)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2329,Z3501⟩,⟨Z793,(R u27 (R u15 Z1570 15) 27),Z2468,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4088,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨Z366,Z1214,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨(R u15 Z622 15),Z1506,(R u106 Z2366 106),Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z3944⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u120 Z2841 120)⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1239 27) 57),(R (R u106 Z2168 106) u122 122),Z3211⟩,⟨Z698,Z1527,Z2388,Z3749⟩,⟨Z922,(R u37 (R u1 Z1666 1) 37),Z2594,Z3991⟩⟩,⟨⟨⟨Z149,Z4153,Z149,Z149⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨(R u106 Z495 106),Z1325,Z2221,Z3321⟩,⟨(R (R u15 Z747 15) u143 143),Z1547,Z2416,(R Z3895 u76 76)⟩,⟨(R u27 Z954 27),(R Z1761 u100 100),Z2647,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u36 Z1837 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z293,(R u85 Z1171 85),(R u36 Z2029 36),(R u121 Z3039 121)⟩,⟨(R u15 Z530 15),(R u21 Z1456 21),Z2343,Z3521⟩,⟨Z797,Z1583,(R Z2482 u128 128),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4092,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),Z2796⟩,⟨Z402,(R u120 Z1218 120),(R u121 (R u106 Z2096 106) 121),Z3178⟩,⟨(R (R Z665 u69 69) u79 79),Z1512,Z2370,Z3661⟩,⟨Z894,Z1637,(R (R Z2565 u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2851⟩,⟨Z459,(R u57 (R u27 Z1251 27) 57),Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z709,Z1533,(R u15 Z2392 15),Z3813⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2613,Z4002⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨(R u106 Z505 106),(R Z1336 u122 122),Z2276,Z3327⟩,⟨(R u15 Z781 15),(R u27 Z1554 27),(R Z2432 u79 79),Z3901⟩,⟨Z969,(R u36 Z1773 36),(R u60 (R u36 Z2655 36) 60),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4074,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1033,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨(R Z323 u5 5),Z1190,(R u120 Z2047 120),(R u57 Z3112 57)⟩,⟨Z566,(R u85 Z1481 85),(R Z2351 u42 42),Z3545⟩,⟨Z823,Z1606,(R Z2486 u128 128),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u101 Z1901 101),Z2823⟩,⟨Z406,(R u120 Z1223 120),(R u121 Z2109 121),(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1516,(R u106 Z2374 106),Z3668⟩,⟨Z899,Z1646,Z2579,Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨Z470,(R Z1282 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u128 128)⟩,⟨Z721,Z1539,Z2399,Z3821⟩,⟨Z933,Z1712,(R (R Z2619 u59 59) u179 179),Z4014⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1141 21),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨(R u27 Z515 27),(R Z1340 u122 122),(R u101 Z2304 101),Z3412⟩,⟨(R u15 Z785 15),(R u27 (R u15 Z1559 15) 27),Z2439,Z3908⟩,⟨(R Z988 u91 91),Z1785,(R u60 Z2662 60),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4084,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,(R u37 Z1876 37),(R Z2776 u56 56)⟩,⟨(R (R Z352 u69 69) u79 79),Z1199,(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1500,Z2359,Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1627 u28 28) u160 160),Z2511,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u120 Z2837 120)⟩,⟨(R u1 Z421 1),(R u120 Z1227 120),(R u106 Z2161 106),(R (R Z3206 u122 122) u128 128)⟩,⟨Z684,Z1520,Z2383,Z3701⟩,⟨Z904,(R Z1656 u128 128),(R Z2589 u122 122),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z1958,(R u120 Z2908 120)⟩,⟨(R Z481 u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,Z3263⟩,⟨(R u15 Z731 15),Z1543,Z2409,Z3825⟩,⟨Z943,(R Z1737 u42 42),Z2643,Z4020⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1154 u151 151),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨(R u15 Z519 15),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3488⟩,⟨Z789,(R u15 Z1563 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3916⟩,⟨Z995,Z1811,Z2677,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4065,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1016,(R u36 Z1822 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z288,(R u85 Z1168 85),(R u36 Z2016 36),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u15 Z525 15),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2332,Z3505⟩,⟨Z794,(R u27 Z1571 27),Z2474,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨Z373,(R u120 Z1215 120),(R u57 Z2083 57),Z3158⟩,⟨Z650,Z1507,(R u106 Z2367 106),Z3639⟩,⟨(R u85 (R u65 Z873 65) 85),Z1633,Z2560,Z3946⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R Z1931 u166 166),(R u120 Z2842 120)⟩,⟨(R u65 Z446 65),(R u57 Z1242 57),(R (R u106 Z2169 106) u122 122),Z3227⟩,⟨Z700,Z1529,(R u15 Z2389 15),Z3756⟩,⟨Z923,(R u37 (R u1 Z1672 1) 37),Z2604,Z3992⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4158,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1128,(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨Z502,Z1326,Z2222,Z3322⟩,⟨Z777,Z1550,Z2420,Z3896⟩,⟨(R u27 Z956 27),Z1765,(R u60 Z2649 60),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4071,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨(R Z296 u69 69),Z1180,(R Z2035 u56 56),Z3105⟩,⟨(R u27 (R u15 Z531 15) 27),(R u21 Z1462 21),Z2344,Z3522⟩,⟨Z817,Z1588,Z2483,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4093,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1057 21),(R u101 Z1895 101),Z2797⟩,⟨Z403,Z1219,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1513,Z2371,Z3663⟩,⟨Z896,Z1638,(R (R Z2566 u58 58) u178 178),Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4136,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z2858⟩,⟨Z460,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1536,Z2394,Z3816⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u59 59) u179 179),Z4004⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4167,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1132 21),(R Z1983 u167 167),(R u57 Z2928 57)⟩,⟨(R Z506 u76 76),(R Z1337 u122 122),(R u37 Z2278 37),Z3328⟩,⟨(R u15 Z782 15),(R u15 Z1556 15),(R Z2434 u79 79),Z3903⟩,⟨Z972,(R u36 Z1774 36),(R u60 Z2656 60),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2753⟩,⟨Z332,Z1193,(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨Z567,(R u85 Z1487 85),(R Z2354 u42 42),Z3546⟩,⟨(R (R Z824 u76 76) u79 79),Z1609,(R Z2487 u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨(R u1 Z408 1),(R u120 Z1224 120),(R u106 Z2154 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z671,Z1517,Z2375,Z3670⟩,⟨Z900,Z1653,Z2583,Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u120 Z2904 120)⟩,⟨Z471,Z1288,Z2201,(R Z3260 u128 128)⟩,⟨Z722,Z1540,(R u15 Z2400 15),Z3822⟩,⟨Z934,(R u36 Z1724 36),Z2626,Z4016⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1142 21),(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨Z516,(R u27 Z1355 27),(R u101 Z2310 101),Z3415⟩,⟨(R u15 Z786 15),(R u27 Z1560 27),Z2450,Z3909⟩,⟨Z989,Z1791,(R u36 Z2663 36),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4085,Z35,Z35⟩,Z1039,(R u37 Z1878 37),(R Z2777 u56 56)⟩,⟨Z353,(R Z1205 u56 56),(R Z2059 u100 100),(R u121 Z3138 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1501,(R u106 Z2361 106),Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u120 Z2838 120)⟩,⟨(R u65 Z434 65),(R u120 Z1228 120),(R (R u106 Z2164 106) u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨Z687,Z1521,Z2385,Z3703⟩,⟨Z906,(R Z1657 u128 128),(R Z2591 u122 122),Z3984⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z484 u42 42),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,Z3317⟩,⟨(R u15 Z737 15),Z1544,Z2411,Z3854⟩,⟨(R u27 Z944 27),(R u106 Z1755 106),Z2644,Z4021⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨(R u27 Z520 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3491⟩,⟨Z790,(R u27 (R u15 Z1565 15) 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1813 u100 100),(R u120 Z2680 120),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
