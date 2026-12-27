import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2751606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (lf 483375) (lf 5167947789) (lf 1007723)) (node (node (lf 11342585993) (lf 138549740404776) (lf 11342585993) (lf 11342585993)) (lf 3557187603) (lf 1744981) (lf 16712130791)) (node (node (lf 5838659603) (lf 15033262176) (lf 5838659603) (lf 5838659603)) (lf 68723570745373) (lf 123709890978005) (lf 141304358969569)) (node (lf 29140078370853) (lf 125908377182341) (lf 15504023779) (lf 3227973))) (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 6375989319) (lf 139104127590605)) (node (node (lf 936828446616682632) (lf 13423370312) (lf 936828446616682632) (lf 936828446616682632)) (lf 103915996995749) (lf 47834326425623) (lf 8523833435)) (node (node (lf 12349243528) (lf 16912449643) (lf 12349243528) (lf 12349243528)) (lf 516143) (lf 9298167940976811344076) (lf 3350935)) (node (lf 125905424130181) (lf 127007486189767) (lf 1044961022799544484) (lf 3178833))) (node (node (node (lf 1543577607) (lf 876574) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 53331750412361) (lf 17248936173)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622761) (lf 6376104027) (lf 68727664902204)) (node (lf 6241624093) (lf 516145) (lf 69825364418639) (lf 3162395)) (node (lf 127005338443943) (lf 43985364631560) (lf 127008828350631) (lf 3228003))) (node (node (node (lf 1122313) (lf 1335403) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 123709085524113) (lf 811091)) (node (node (lf 99516339626131) (lf 126458065109076) (lf 99516339626131) (lf 99516339626131)) (lf 12550824091) (lf 68725987057755) (lf 69827176546366)) (node (lf 6509813777) (lf 55531042054213) (lf 6510338141) (lf 3260711)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 128108608430249) (lf 3277179)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14027432133) (lf 2056427)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 12148170899) (lf 50583239802900) (lf 16577781975)) (node (node (lf 5838659591) (lf 139653010145376) (lf 5838659591) (lf 5838659591)) (lf 139100906021021) (lf 121510733455517) (lf 17249050849)) (node (lf 55528088969221) (lf 1630279) (lf 59930162520101) (lf 3162439))) (node (node (node (lf 4630814725) (lf 286750) (lf 4630814725) (lf 4630814725)) (lf 3984766962290204639244) (lf 6375989263) (lf 69826438291535)) (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (lf 846777897163571348) (lf 47834259308566) (lf 17114833147)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 8523341855) (lf 9298167940976408625308) (lf 3178773)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 61029808365639) (lf 3178845))) (node (node (node (lf 4764917767) (lf 17046683678) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 12396644407632502292496) (lf 17248886961)) (node (node (lf 46732801122323) (lf 117661166649416) (lf 46732801122323) (lf 46732801122323)) (lf 136351858458792) (lf 8255168603) (lf 141304224653501)) (node (lf 990895282651873428) (lf 565315) (lf 105784551419033653416149022) (lf 3178785)) (node (lf 1035920284480454790) (lf 128106595147913) (lf 9076843046387410583718) (lf 3244397))) (node (node (node (lf 9740061023700435124228) (lf 17046986878) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941055115281) (lf 5839167571) (lf 2056439)) (node (node (lf 12147990677) (lf 138552693194836) (lf 12147990677) (lf 12147990677)) (lf 8389107771) (lf 53332555767885) (lf 141304358756543)) (node (lf 794653) (lf 55531042021381) (lf 123710025212113) (lf 3195179)) (node (lf 128104984289445) (lf 1925325) (lf 136904835899593) (lf 9663922192)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661834789) (lf 121510330671253) (lf 1153058410315186360)) (node (node (lf 117657878806662) (lf 138553766936676) (lf 117657878806662) (lf 117657878806662)) (lf 139100905906333) (lf 123709890928797) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 47833655336967) (lf 59380406698020) (lf 3293511))) (node (node (node (lf 11074084997) (lf 548894) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 14966972615) (lf 13503584176538449985582)) (node (node (lf 5570207763) (lf 15302418532) (lf 5570207763) (lf 5570207763)) (lf 4228276263) (lf 122609976533143) (lf 17114816699)) (node (lf 119859250946194) (lf 4228243487) (lf 53332690001999) (lf 3293461)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 60480052543558) (lf 3342685))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 123709085573265) (lf 1153052362330144944)) (node (node (lf 46732801122309) (lf 13422649416) (lf 46732801122309) (lf 46732801122309)) (lf 8254890043) (lf 14832853147) (lf 1153060609606910140)) (node (lf 2080595991) (lf 1614019) (lf 123710025162959) (lf 3178789)) (node (lf 22542605918217) (lf 1044945627757707400) (lf 136904835916005) (lf 3244399))) (node (node (node (lf 11342520455) (lf 109962437656616) (lf 11342520455) (lf 11342520455)) (lf 11879702673) (lf 5839151123) (lf 2056419)) (node (node (lf 14295670933) (lf 126458199326806) (lf 14295670933) (lf 14295670933)) (lf 4094074925) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 319523) (lf 117111747322053) (lf 123709958095056) (lf 3326251)) (node (lf 128104984289417) (lf 1794243) (lf 16712016041) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1695823) (lf 15906676909)) (node (node (lf 113261375774854) (lf 136351522422836) (lf 113261375774854) (lf 113261375774854)) (lf 32988906012692) (lf 990909030104334484) (lf 2056315)) (node (node (lf 10067542152) (lf 136354877866086) (lf 10067542152) (lf 10067542152)) (lf 1564735) (lf 139103053717709) (lf 3260675)) (node (lf 99517413531813) (lf 98530627489893313900199942) (lf 128108474179749) (lf 3244363))) (node (node (node (lf 11074183301) (lf 14362001438) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 14966972559) (lf 17114718415)) (node (node (lf 10134659219) (lf 1597547) (lf 10134659219) (lf 10134659219)) (lf 4161159206) (lf 1108003719927611542) (lf 68727732019293)) (node (lf 33537051025429) (lf 17047216314) (lf 69825498701855) (lf 3227927)) (node (lf 6912598055) (lf 40136939708425) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 13355835527) (lf 14362632278) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 15101206733) (lf 1153051262549885104)) (node (node (lf 10182981059645083369476) (lf 139651399532616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12819341499) (lf 16846119067) (lf 2089087)) (node (lf 6375858207) (lf 1613893) (lf 140202699579599) (lf 3309861)) (node (lf 22542538801160) (lf 745549) (lf 15638257865) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 797232803100295312) (lf 14295916691) (lf 1859763)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 8389107741) (lf 68725718491165) (lf 141304359002361)) (node (lf 1368227) (lf 125907571875973) (lf 140752589652176) (lf 3326257)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 1925227) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 7315628109) (lf 1941739)) (node (node (lf 13490069641) (lf 139649252048936) (lf 13490069641) (lf 13490069641)) (lf 483379) (lf 51132995624981) (lf 16712130775)) (node (node (lf 2080563207) (lf 15772418144) (lf 2080563207) (lf 2080563207)) (lf 95509714816837451367415836) (lf 139103322218715) (lf 17249067233)) (node (lf 55528357437477) (lf 7822338331541218279556) (lf 8634112179769926238370) (lf 3260741))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 7449731143) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447589) (lf 52232641372183) (lf 8523833403)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 516127) (lf 8265136760400524181660) (lf 3178761)) (node (lf 125906229502117) (lf 127008023060679) (lf 1062975421309026468) (lf 3211601))) (node (node (node (lf 2617319431) (lf 1925150) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 44535523123217) (lf 17248936145)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 136901614280873) (lf 6241869907) (lf 68727664771132)) (node (lf 121508719730837) (lf 499761) (lf 52232641437727) (lf 3195163)) (node (lf 127004935774343) (lf 43985364615176) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 40134925950983) (lf 1925283) (lf 40134925950983) (lf 40134925950983)) (lf 3288719401) (lf 14027399313) (lf 811059)) (node (node (lf 117108525670547) (lf 14227955796) (lf 117108525670547) (lf 117108525670547)) (lf 16845856923) (lf 68725718605909) (lf 69827176415294)) (node (lf 794655) (lf 46734143692805) (lf 6510338129) (lf 3309863)) (node (lf 101716705222823) (lf 1695949) (lf 16712016101) (lf 3309947)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 14832771277) (lf 1941613)) (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 46734747664404) (lf 2039929)) (node (node (lf 10256777031044682629126) (lf 15301697636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996946589) (lf 139103053766813) (lf 17249018081)) (node (lf 29140078338053) (lf 47834058006599) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 2508919334607006007301) (lf 1335326) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12685025453) (lf 14027448519) (lf 69826438291503)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 828761849185206420) (lf 51682885550102) (lf 16980599003)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 4228341791) (lf 1826911) (lf 3195157)) (node (lf 1368103) (lf 118211393151111) (lf 61029808365607) (lf 3244381))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 4058562945784431820814) (lf 123709085573321) (lf 15638077617)) (node (node (lf 29139004465157) (lf 123158724870216) (lf 29139004465157) (lf 29139004465157)) (lf 1531963) (lf 4501428942933745877018) (lf 141304224522429)) (node (lf 990895282651873420) (lf 581699) (lf 105785658228184424664121374) (lf 3211553)) (node (lf 1035923583015338118) (lf 1044949476249747652) (lf 9076870068535266164902) (lf 3309933))) (node (node (node (lf 9740205138888510980100) (lf 98967321215016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288670225) (lf 6107603027) (lf 2023651)) (node (node (lf 14295474325) (lf 139652204838996) (lf 14295474325) (lf 14295474325)) (lf 33539064504349) (lf 68725987057749) (lf 140203773386943)) (node (lf 794641) (lf 97926090784102505085681668) (lf 141302345490653) (lf 3244331)) (node (lf 101716168319113) (lf 1695939) (lf 136904835899561) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 13758931085) (lf 13429788191944845393964)) (node (node (lf 96216999387271) (lf 126455917625396) (lf 96216999387271) (lf 96216999387271)) (lf 29140480991253) (lf 120960574963908) (lf 140754200477880)) (node (node (lf 12416376981) (lf 139653278580836) (lf 12416376981) (lf 12416376981)) (lf 851282596235411612) (lf 139103322218701) (lf 3195139)) (node (lf 88255274378863047984037892) (lf 56629748359175) (lf 55531914428452) (lf 3342663))) (node (node (node (lf 13221568645) (lf 1597470) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 16040714439) (lf 17114718439)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 4228276247) (lf 1108007568553951430) (lf 16846119099)) (node (lf 1286173) (lf 8523341871) (lf 69825498701911) (lf 3326229)) (node (lf 2751782919) (lf 8486466157489704943750) (lf 60480052543526) (lf 3211615))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 14027448465) (lf 1071986469257216176)) (node (node (lf 10182836931262867980292) (lf 15772221512) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228341787) (lf 14967070931) (lf 1153060609606779068)) (node (lf 4228112411) (lf 1630403) (lf 140202833862871) (lf 3195173)) (node (lf 26940786663433) (lf 1044949476249747592) (lf 128108608659657) (lf 3285391))) (node (node (node (lf 13490004103) (lf 116559507521576) (lf 13490004103) (lf 13490004103)) (lf 11879686313) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 99516339626117) (lf 14362173526) (lf 99516339626117) (lf 99516339626117)) (lf 4094074909) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 417827) (lf 125907840344261) (lf 140752589668572) (lf 3178801)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 15638012073) (lf 109960827043856)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 5436465223) (lf 16980484301)) (node (node (lf 3288473609) (lf 138550545711156) (lf 3288473609) (lf 3288473609)) (lf 29140413874196) (lf 120960574849172) (lf 8523849851)) (node (node (lf 12349259924) (lf 138553901154406) (lf 12349259924) (lf 12349259924)) (lf 516155) (lf 121510330736797) (lf 3293443)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3260747))) (node (node (node (lf 13221666949) (lf 15033171998) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 16040714383) (lf 17114718383)) (node (node (lf 12013707411) (lf 1925315) (lf 12013707411) (lf 12013707411)) (lf 4161159190) (lf 1108007568553853078) (lf 68727731888189)) (node (lf 51131384569883) (lf 17047216302) (lf 69825364451415) (lf 3277079)) (node (lf 6912532487) (lf 44535120453641) (lf 131407277777063) (lf 3342687))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 123709085556881) (lf 1007715)) (node (node (lf 10537312403) (lf 117661971955796) (lf 10537312403) (lf 10537312403)) (lf 12685107355) (lf 9224371956933029675162) (lf 69827243532351)) (node (lf 253981) (lf 46734412161093) (lf 1144037465621479630) (lf 3326245)) (node (lf 26391030841352) (lf 745551) (lf 15638257833) (lf 3187075))) (node (node (node (lf 11342520453) (lf 126455112319016) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 14698602707) (lf 1728691)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 33538661785629) (lf 105180088500219139439820828) (lf 17249067261)) (node (lf 1466531) (lf 125908377247941) (lf 1859683) (lf 3309885)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 893035) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 139647641436176) (lf 155655) (lf 155655)) (lf 1433773) (lf 6241755149) (lf 1958123)) (node (node (lf 13490266249) (lf 12080144436) (lf 13490266249) (lf 13490266249)) (lf 417811) (lf 51132995510293) (lf 17114783975)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 103916399665309) (lf 123709890977949) (lf 17249050873)) (node (lf 29139809902597) (lf 8412634141899923931268) (lf 1876069) (lf 3293509))) (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 5302181903) (lf 9298226494919463764140)) (node (node (lf 936845489248256140) (lf 14228676692) (lf 936845489248256140) (lf 936845489248256140)) (lf 101716973625493) (lf 51682885648454) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 17046683755) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1040447) (lf 9298167940976811344028) (lf 3211529)) (node (lf 125906229436549) (lf 118210990497927) (lf 1062977070777794724) (lf 3342673))) (node (node (node (lf 4764803079) (lf 16643981342) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 53331750395977) (lf 17248919761)) (node (node (lf 29139004465171) (lf 17047249022) (lf 29139004465171) (lf 29139004465171)) (lf 16711622837) (lf 8255152219) (lf 563017030879117372)) (node (lf 846763051944411276) (lf 4161241136) (lf 69825364418591) (lf 3244315)) (node (lf 783718705347707014) (lf 114912455614661) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 16644333688) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 15101206673) (lf 679987)) (node (node (lf 117110136283283) (lf 15772319828) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 51133398294557) (lf 69826371108926)) (node (lf 237585) (lf 55530236715013) (lf 6510321745) (lf 3326247)) (node (lf 97318121824393) (lf 1679555) (lf 15638241481) (lf 3342715)))) (node (node (node (node (lf 1335429) (lf 98966515908636) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 15906513101) (lf 68726792429645)) (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 837768498751226002) (lf 414377900465750036) (lf 141303956185273)) (node (node (lf 14429642899) (lf 15772450916) (lf 14429642899) (lf 14429642899)) (lf 139100905971885) (lf 123709890928845) (lf 1157564759124410592)) (node (lf 55528894341157) (lf 56630151028807) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 9463472261) (lf 11274616862) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 14966989007) (lf 13503584176538450182222)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 423386199232135190) (lf 16980598971)) (node (node (lf 102265051635858) (lf 139654889193596) (lf 102265051635858) (lf 102265051635858)) (lf 8523341883) (lf 53332690034775) (lf 3227925)) (node (lf 3154452519) (lf 127008023044231) (lf 56631493189671) (lf 3277149))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 11879702695) (lf 14027448521) (lf 17248690353)) (node (node (lf 46731190509573) (lf 125357748158536) (lf 46731190509573) (lf 46731190509573)) (lf 4228358203) (lf 14967087323) (lf 139104127525053)) (node (lf 8117414155484147122316) (lf 680003) (lf 123710025195735) (lf 3244321)) (node (lf 1384489) (lf 936859236700815496) (lf 9076870067985174806694) (lf 3342701))) (node (node (node (lf 9740205152082650513412) (lf 11274838056) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11215841098488869093392) (lf 5704933395) (lf 2023635)) (node (node (lf 12147925125) (lf 123159664394326) (lf 12147925125) (lf 12147925125)) (lf 68723570860085) (lf 53332555767837) (lf 9445881521099734106334)) (node (lf 1297089471254331408) (lf 97926681079912863791333380) (lf 141302345474257) (lf 3260715)) (node (lf 128104447385737) (lf 1794255) (lf 128108474212521) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 15906611405) (lf 16980484325)) (node (node (lf 113809185431687) (lf 12080472116) (lf 113809185431687) (lf 113809185431687)) (lf 33538661720085) (lf 120960574963860) (lf 136905708339384)) (node (node (lf 12416360585) (lf 15435915366) (lf 12416360585) (lf 12416360585)) (lf 1135011022429913260) (lf 123709890863261) (lf 3227907)) (node (lf 88255274414891845003001860) (lf 56630687948871) (lf 59380406452260) (lf 3162443))) (node (node (node (lf 11074117765) (lf 13422362654) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 13893165199) (lf 16040911055)) (node (node (lf 3422740499) (lf 876611) (lf 3422740499) (lf 3422740499)) (lf 3422871575) (lf 999917328870719638) (lf 9372081034554964132026)) (node (lf 1946378261) (lf 8523341855) (lf 53332690001951) (lf 3162391)) (node (lf 6912548903) (lf 1646665) (lf 56631426072614) (lf 3277151))) (node (node (node (lf 10134610055) (lf 13423108168) (lf 10134610055) (lf 10134610055)) (lf 12819226791) (lf 123709085556937) (lf 1153052362329948336)) (node (node (lf 10182981046450943836164) (lf 136352864600136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8254906427) (lf 16846151899) (lf 1139548160517701820)) (node (lf 4228112407) (lf 1728707) (lf 140202833862863) (lf 3227941)) (node (lf 26940786647049) (lf 1044949476249731208) (lf 128108608659625) (lf 3309935))) (node (node (node (lf 110512261111943) (lf 117659019165736) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 14430150867) (lf 2056371)) (node (node (lf 117108525670533) (lf 15772336214) (lf 117108525670533) (lf 117108525670533)) (lf 8389107765) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 811043) (lf 125908377215173) (lf 1153045214564942032) (lf 3244337)) (node (lf 8560118009301034123428) (lf 1679437) (lf 136904835670185) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 6376005711) (lf 16980484269)) (node (node (lf 5435957257) (lf 139650057355316) (lf 5435957257) (lf 5435957257)) (lf 32988905898004) (lf 1761367) (lf 8389615707)) (node (node (lf 101165137297544) (lf 139653412798566) (lf 101165137297544) (lf 101165137297544)) (lf 4228341791) (lf 139103053717661) (lf 3318163)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3293515))) (node (node (node (lf 13221798021) (lf 15301640222) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 10403111059) (lf 16644595832) (lf 10403111059) (lf 10403111059)) (lf 3355754518) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 4093878293) (lf 4228358193) (lf 52232909938719) (lf 3293463)) (node (lf 88859811084653856798556166) (lf 43985364631620) (lf 135805324288199) (lf 3162467))) (node (node (node (lf 13355901063) (lf 15302156388) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 14027432081) (lf 1007699)) (node (node (lf 12147925139) (lf 123159530176596) (lf 12147925139) (lf 12147925139)) (lf 16845873339) (lf 1810525) (lf 69826438225983)) (node (lf 6509813789) (lf 55530505183301) (lf 1843297) (lf 3211559)) (node (lf 26391030824968) (lf 876623) (lf 136904835915977) (lf 3195259))) (node (node (node (lf 13490004101) (lf 11275165736) (lf 13490004101) (lf 13490004101)) (lf 434227) (lf 14430134419) (lf 1126035161941164210)) (node (node (lf 2080563219) (lf 125359358771296) (lf 2080563219) (lf 2080563219)) (lf 68723570810925) (lf 105181121531399715726917660) (lf 141304359002337)) (node (lf 1859747) (lf 117111747289221) (lf 6913040483) (lf 3350935)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 909419) (lf 126453501706256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469228572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 7315496973) (lf 1925347)) (node (node (lf 7379454313395251101828) (lf 13087703092) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550840499) (lf 50583239802948) (lf 17114783959)) (node (node (lf 5838725143) (lf 138553498501216) (lf 5838725143) (lf 5838725143)) (lf 139100906021045) (lf 139103053766869) (lf 141304224751841)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 59930162520133) (lf 3342661))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 7449862223) (lf 1957999)) (node (node (lf 936845489248256136) (lf 14362001475) (lf 936845489248256136) (lf 936845489248256136)) (lf 846777897163571364) (lf 51682885648406) (lf 114248139091603012690067514)) (node (node (lf 10404369013426501156891) (lf 17047576702) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8523341871) (lf 9298167940976811278492) (lf 3227913)) (node (lf 6641602578041397330052) (lf 127007083520135) (lf 1892455) (lf 3277139))) (node (node (node (lf 2617434119) (lf 16912449566) (lf 2617434119) (lf 2617434119)) (lf 4228243471) (lf 12396576851988690042896) (lf 17248886993)) (node (node (lf 46731190509587) (lf 116561655005256) (lf 46731190509587) (lf 46731190509587)) (lf 16711622825) (lf 6376087635) (lf 68726725247036)) (node (lf 990878240020267148) (lf 1597507) (lf 69825364353055) (lf 3326235)) (node (lf 8486285992611741450374) (lf 114912455614601) (lf 8781695141208057757862) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 16912769148) (lf 40134926016521) (lf 40134926016521)) (lf 3288703017) (lf 1728595) (lf 67076786634802)) (node (node (lf 10537312389) (lf 136353669906516) (lf 10537312389) (lf 10537312389)) (lf 4094124085) (lf 68725718605853) (lf 572024230268092478)) (node (lf 6509797393) (lf 55531042086981) (lf 53332622934096) (lf 3162411)) (node (lf 128104984289447) (lf 1794253) (lf 15638241449) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 14832738501) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 50583239688212) (lf 140754200477928)) (node (node (lf 14429642887) (lf 136354743648356) (lf 14429642887) (lf 14429642887)) (lf 139100905971869) (lf 139103322218709) (lf 3162371)) (node (lf 55528894275589) (lf 56630687899719) (lf 59380406698052) (lf 3260743))) (node (node (node (lf 10000343173) (lf 12080021534) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 16040730831) (lf 13503516619794991923246)) (node (node (lf 3422724115) (lf 15301640259) (lf 3422724115) (lf 3422724115)) (lf 846777897163456660) (lf 122609976631495) (lf 17114816731)) (node (lf 119859250954395) (lf 69823216705567) (lf 69825498701915) (lf 3277077)) (node (lf 25841275035655) (lf 7896134315035445444742) (lf 61029808136231) (lf 3293533))) (node (node (node (lf 10134560903) (lf 548899) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 15101206735) (lf 1153052362330144976)) (node (node (lf 46732801187861) (lf 126457259802696) (lf 46732801187861) (lf 46732801187861)) (lf 4094124083) (lf 16846135515) (lf 1153060609606910172)) (node (lf 990895282651824268) (lf 811075) (lf 140202833862875) (lf 3293473)) (node (lf 26940786663461) (lf 8560226109437932765320) (lf 15638257893) (lf 3211631))) (node (node (node (lf 9731907719) (lf 13087604776) (lf 9731907719) (lf 9731907719)) (lf 11879702697) (lf 6107619411) (lf 2023603)) (node (node (lf 14295408773) (lf 125358687682646) (lf 14295408773) (lf 14295408773)) (lf 68723570860061) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 303139) (lf 97926681115943859833552900) (lf 1153045214564942032) (lf 3309867)) (node (lf 128105521225897) (lf 1925327) (lf 16712016073) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 15906480269) (lf 15906676941)) (node (node (lf 95667176464518) (lf 15772057652) (lf 95667176464518) (lf 95667176464518)) (lf 32988906012708) (lf 117112082825364) (lf 140754200363192)) (node (node (lf 101165137297544) (lf 15772467302) (lf 101165137297544) (lf 101165137297544)) (lf 1135011022429847708) (lf 139103322218653) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 130307766132933) (lf 3195211))) (node (node (node (lf 13221601413) (lf 14227767326) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 16040845519) (lf 16040911023)) (node (node (lf 3025491222364862709779) (lf 1925187) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228177943) (lf 1108007568553951382) (lf 2072701)) (node (lf 6241361947) (lf 12819316910) (lf 69825498701903) (lf 3211543)) (node (lf 56627600613383) (lf 44535120453701) (lf 60480052314150) (lf 3293535))) (node (node (node (lf 11208351879) (lf 14228414548) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 14027432137) (lf 1153052362061512880)) (node (node (lf 10182981059645553156114) (lf 138551887888456) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4501284810151336230938) (lf 14967070875) (lf 1153060608667254972)) (node (lf 6375596055) (lf 1859779) (lf 140202699612375) (lf 3260709)) (node (lf 26391030841380) (lf 647245) (lf 16712016103) (lf 3342703))) (node (node (node (lf 9731907717) (lf 123156577386536) (lf 9731907717) (lf 9731907717)) (lf 11879653521) (lf 14698586323) (lf 1859795)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 8389107757) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 1351843) (lf 117111478853765) (lf 140752589668560) (lf 3309873)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 9150634525732254580904) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 7449747535) (lf 15906480301)) (node (node (lf 2951695233922430500872) (lf 13422362691) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 101716973740197) (lf 52232641470487) (lf 8389615675)) (node (node (lf 12349259912) (lf 16644923512) (lf 12349259912) (lf 12349259912)) (lf 8523341883) (lf 139103053652125) (lf 3326211)) (node (lf 125906229469349) (lf 118211393167559) (lf 1062977070778040484) (lf 3342667))) (node (node (node (lf 1105927) (lf 15435874334) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 1712209) (lf 140203773452463)) (node (node (lf 12013723795) (lf 16912449603) (lf 12013723795) (lf 12013723795)) (lf 4161060886) (lf 1794139) (lf 68727664902236)) (node (lf 6241361941) (lf 516157) (lf 69825364451359) (lf 3326231)) (node (lf 96218610196615) (lf 40136872591368) (lf 128108608413863) (lf 3195235))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 15101206729) (lf 1007667)) (node (node (lf 14295408787) (lf 125358553464916) (lf 14295408787) (lf 14295408787)) (lf 12819325083) (lf 53332555817045) (lf 69827176546398)) (node (lf 253969) (lf 42336097181701) (lf 53332690051153) (lf 3227943)) (node (lf 97318121824421) (lf 876635) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 110512261111941) (lf 15771959336) (lf 110512261111941) (lf 110512261111941)) (lf 3959857203) (lf 14698569875) (lf 17114800375)) (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 68723570810909) (lf 105181121517887267174711324) (lf 17249067257)) (node (lf 1351717) (lf 125907840311429) (lf 106993846205060452603936802) (lf 3178821)) (node (lf 876589) (lf 7315497029) (lf 876643) (lf 15771762704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1292353c6010d4d 0x14c4252492f871e 0x1a6c3714931872a 0x129a49ac3351267) (w 0x1974243493788d2 0x197437149398d7e 0x1a1c2ac84b29277 0x16d433182bc927b)) (q (w 0x25061c784aa927f 0xae24a1c5391269 0x64c1018333035a 0x1c4438b87510ed6) (w 0x2516003870f0e2a 0x251e33686730dd9 0x125430a803b0709 0x11dc35586cf0926))) (q (q (w 0x53c16d81309293 0x197c15d494b828e 0x129a4a7c6e3129b 0x38c00d49518cca) (w 0x254e24984950076 0x1b3c4aac6730929 0x256613e82ba92af 0x1aa4367495b820e)) (q (w 0x257e234848892bb 0x1b0a4b0c687096d 0x41c25449638d36 0x1514253496588d2) (w 0x12ea4b3c469020e 0xe7c25ac4b50cda 0xddc24b44bb8aa2 0x1d824b5c0f912d3)))) (q (q (q (w 0x1be44ae47618fa6 0x226c30a889092db 0x25c633486ce92df 0x12524b9c57d0b61) (w 0x18544ae497581e2 0x220c440887912ef 0x25ee3ef879692f3 0x1b4a4bec45f0add)) (q (w 0x19842c9497f8d52 0x260e30a859c9303 0x17224c2c5ed0b39 0xe8c25c49878746) (w 0x262e32e86de9313 0x1b424c6c3710925 0xe9425a498f8d52 0x264e19286e29323))) (q (q (w 0x25fa4cac5531321 0x1f7c3a149978dfa 0x26662f786968e87 0x266e40680f11029) (w 0x42a4cec66f0551 0x90c15c499f8e6e 0xdc424d4243848e 0x268622f8578848f)) (q (w 0x23ea4d1c27d0535 0x1b5a4d2c67f0d06 0x1c7439e49a78c2a 0x23a4078889a8e3b) (w 0x227407888ea8e7b 0x1dbc3dc879c9353 0x85a4d5c20307c2 0x1a0c34949ad8c76))))) (q (q (q (q (w 0x26c614482a8935f 0x6a4d9c5f50d29 0x1c843b849b5874a 0x1a0c34a47718406) (w 0x26e623a8494936f 0x164a4ddc93b0949 0xc3c36949bd8cc6 0x1ce63ec8738937f)) (q (w 0x266c07480eb1115 0x270628e84949337 0x270e284851b07e5 0x27161e8840907a5) (w 0x6a39fc7210e7d 0x1b5a45ec865117a 0x126a4e3c51f0c36 0x27261b8851b01c6))) (q (q (w 0x7e24dac3531369 0x1b5a4e5c17702f2 0x11a424549cd8c16 0x26462a68990939f) (w 0x193a4e8c6a10dc5 0x1aac26d49d38c2a 0x275e289856e93ab 0x80a4ecc6650915)) (q (w 0x19fc349476f8ede 0x2776268857293b7 0x193a4efc517137d 0x103c1f949e18822) (w 0x15e421889e3899a 0x4ac26d49e58aee 0x24ec25349e788fe 0x43c086801a93d3)))) (q (q (q (w 0x20ac419801a93d7 0x27b6087810d1067 0xe8446449ef9072 0x270c4a949f18752) (w 0x270e27886c292a7 0x91a4f9c4cf0cf9 0x37c00d49f58a36 0x5a440b49f781de)) (q (w 0x27ee0ad883893f3 0x20c08c49fd902e 0x28060b1883893ff 0x254c1be84cf0a4d) (w 0xa3433e8497092a 0x44e089810d13d6 0x27dc24b89e30929 0x222a146c475096e))) (q (q (w 0xc8c1a24953858a 0x27ae19282b893c7 0xa5a4fbc2f512c5 0x39c0904a03830e) (w 0x281e1918836940b 0x19f2504c3750b41 0x199414c46b38d66 0xf844bd87ce9417)) (q (w 0x75a507c62f141b 0x197c4c94a1182fe 0x28562998a1393d6 0x1c5250bc6a90dd9) (w 0x1c3b58a198fb2 0xc1c18682169437 0x1c50c8798943b 0xa40ec4a1987c2)))))) (q (q (q (q (q (w 0x288613e8296943f 0x1642511c7d90f31 0x14cc2524a258cb6 0x28a633182b8944f) (w 0x85a515c27d0571 0x262184c3090622 0x61c2c9431184ae 0x1c7e390871e945b)) (q (w 0x163a390c6650571 0x26c2517c4870cc2 0x61c0eb49b181c2 0x28ce23484a49463) (w 0x28aa51ac69b0d7d 0x1aac33e4a37864a 0x13b406784889473 0x195c116864e9477))) (q (q (w 0x28f63278625045b 0x28fe12681e30389 0x121a520c6b1042d 0x1c540034a4386c2) (w 0x3ec15f47158e2e 0x291623d86b28e2f 0x123a523c3ff0d7d 0x286c1014a498186)) (q (w 0x1dae3b582029437 0x292e244865d0d7d 0xf82526c65b0b1d 0xc1410b47998f32) (w 0x19743614a4f8616 0xef2529c48714a3 0x82419b4a5586c2 0x296629c882c94af)))) (q (q (q (w 0x53a52dc22f0551 0x188c2cf4a5d8112 0x298632f86e294bf 0x1c3c0034a6393d6) (w 0xc8c423470f8e22 0x299629a882e8e23 0x20e2520c6091481 0xc8c15f4a678652)) (q (w 0x29ae50885a094d3 0x28fa536c6a90ddd 0x58c4244a3f82f2 0x29c613e82bc94df) (w 0xaf2539c539106d 0x168253ac4a90cca 0x19942544a778702 0x29ee17a86c094f3))) (q (q (w 0xa6453ec65f0d85 0x1d063ed874094ff 0x2a0643a85331105 0x2032541c15b105d) (w 0x58c4234a8582d2 0x2a2603b80a0950f 0x20d2545c1631059 0x28dc4754a8d82c6)) (q (w 0x2a46382868e951f 0x29a549c5bf0d02 0x2a4c5434a958102 0x2a5e08388469527) (w 0x28aa54cc0cf0531 0xca43714a9b8646 0x2a7e27589f6953b 0x1a6c4c94aa19526))))) (q (q (q (q (w 0x12da552ca931547 0x239447a8aa788ea 0xd4c1d4828c9553 0x17c34081791072) (w 0x14ac2998aa9106e 0xa363408aa1154a 0x2a8634d85331325 0x11d40894aa59402)) (q (w 0x7141078aa50752 0x1a040bc8695058e 0x17042df805f06a6 0xa3c54986b70aba) (w 0xb8433e4113851a 0x2a7c41b428d85c6 0x58c4218a930226 0x41c424411394de))) (q (q (w 0xf844bd87b285c3 0x17060448a8885c7 0x48218ac2db0629 0x2a4e163897b810a) (w 0x1292089c6ff0225 0x58c41b4a9f8cba 0x2aa603d8120954b 0x20ba555c2c50d29)) (q (w 0x1a045558aad82c6 0x2052089c1130b7e 0x9dc54a4aaf82d2 0x2ac60b48826952b) (w 0x1a042df81130d1d 0x2ace26e85748227 0x16fc55ac6810d1d 0x44c38589088b7f)))) (q (q (q (w 0xd6424d41138b7e 0x2ae62888826956f 0x44a55dc42b0ae1 0x20ea089c5bf0dfe) (w 0x11d424b45bf8646 0x2afe083883a957b 0x2064560c15b1075 0x2b1654d883a9587)) (q (w 0x164254ec5451539 0x2b2614d8ac78cc6 0x1942565c4f712bd 0x1b9a566c657081a) (w 0x16c2373c5b10cb6 0x1222567c4a90cc2 0x117c1e64ad189ee 0x2b56385869095a7))) (q (q (w 0x1a042e885810b91 0x18fe31f821695af 0x12ca56cc5510965 0x122a56dc47b0a9a) (w 0x196256ec3611302 0x168a2ddc6550b76 0x15f42d94adf86b2 0x18a431589aa95c3)) (q (w 0x2b9633085b495c7 0xaaa573c051023d 0x2ba607681210062 0x15e2575c5451269) (w 0x1b42576c51308aa 0x14ac2bb4aef8c16 0x2bce34d86de95e3 0x15da57ac44f0aed))))))) (q (q (q (q (q (q (w 0x15e257bc44f0aa2 0x14142b94af98a2a 0x231a57ec54d15f7 0x1f45024aff8bde) (w 0x2c061c485cc940b 0x23e44968545108d 0x47c017811a9607 0x1a042e88694960b)) (q (w 0x2c1e07482ae8ba3 0x30c36986750551 0x2c26243848b09ba 0x712585cae50951) (w 0x1b42586c25500b6 0xe3c2544b0f8c2a 0x2c4e02985c89623 0xa9a58ac0f1092d))) (q (q (w 0x19e41554b178cf2 0x2c6e34485cc9633 0x15e258ec4751629 0x1c7c0034b1f881a) (w 0x2c8634285c48e3f 0x12d2591c54d0969 0xe3c2db4b258aa6 0x2ca61078316964f)) (q (w 0xaaa595c4f70d8d 0x154c4b04a5b94b6 0x2c0048110965b 0x2cc623280a8965f) (w 0xe3c599c57d0b69 0x2cde34c86d4966b 0x2ce622f85d907a5 0x125259dc6990cf9)))) (q (q (q (w 0x33c5684b3d8a1e 0x2d062c085c2967f 0x4845a1c033092d 0x1b825a2c66d01de) (w 0xe9c59c4b478d36 0x1bc431d8a409693 0xbe440e4b4b8dea 0x288c3c04b4d9236)) (q (w 0x168a3c0c36d07c2 0x1bd2511c6cf0ce2 0x20fa379c6f30cd2 0xd8448846f5820e) (w 0x15144994b4f91ae 0xd411881a896a3 0x15e02b8310806b 0xd2188c1791619))) (q (q (w 0x5e40e4403582ee 0x1ad630486b48393 0xec21d9c3530765 0xd5c2c143b186a6) (w 0xebe1a983ae8b07 0xe0a1c3c351070d 0xd441c2438386a2 0x7160bc81c4870b)) (q (w 0x71a0e5c1790395 0x180c31241c782f2 0x6a60bb81a88c4b 0x1a3a0d3c177034d) (w 0x1c2c4cc4b0d8d06 0x184e2fd861296a7 0x6f2308c5fb0c21 0xd3423941bd82e2))))) (q (q (q (q (w 0xdbe1a4836e88e7 0xe621b6c34906d9 0xd2c1ce43998696 0xe6e1a5839a873b) (w 0x18c20c8c16f0321 0xd241b546318bfa 0x18b62fe862c86d7 0x15fa317c5fd0c5d)) (q (w 0x5bc0c9457f8bfe 0x65e0b781968327 0x29a20cac16f0329 0xd444f24a69820e) (w 0x25261f8894893cb 0x2512571c5fd15c5 0x1c6c003416f82de 0x1c4e38980068e37))) (q (q (w 0x80a003c719000d 0x1da410147198ece 0x80e3b682028ecf 0xf823b4c79507c1) (w 0x1e6c1f0476d8f2e 0x1e5e3ce83e08f2b 0x11ca1f0c79f07c1 0x1f042bf44738f4e)) (q (w 0x1e763e2857e8f37 0x15fa3cfc7bf0afd 0x1ef42bf47a78f86 0x1ef63f086a68aff) (w 0x1a9a3dfc7e50d4d 0x1f8c35347c18fba 0x1cd63ed87348d4f 0x1c623c4c7db0f11)))) (q (q (q (w 0x1f6c3b447198fb6 0x15fe3ed857e8ed3 0x1d4a395c7df0e55 0x1f7c38947538fbe) (w 0x1d9e3ef87668e27 0x1e7a3b6c7df0ed9 0x1f7c3e0479f8fbe 0x1c9e3ec87268f83)) (q (w 0x1d52396c7d90e59 0x1f643af47558fb2 0x1e363ec878c8ebf 0x1d5a3cdc7d90f35) (w 0x1f4c3c147578fa6 0x1e3e3e9878e8f07 0x80a003c7d3000d 0x1f4c3ca42038fa6))) (q (q (w 0x1cc63dc87308f2b 0x1e123a7c7b90e9d 0x1ee43c847858f72 0x1ebe3dc87ae8f23) (w 0x1c6a3dbc7b90f6d 0x1ee43cb471b8f72 0x1d6e3be875a8f2f 0x1d923a3c77d0e8d)) (q (w 0x1df439947658efa 0x1de63be87788e67 0x6a3bec8bb0035 0xd5400d43eb87d6) (w 0xd461a8801a86ab 0x6a3dcc8b90035 0xd4c00d4347868e 0xd5e1ab801a86a7)))))) (q (q (q (q (q (w 0x6a1f2c3e50035 0x21bc00d43f187e2 0x1f16458801a8f87 0x6a3e9c8a10035) (w 0x230400d47d9914a 0x1f76462801a8fb7 0x6a3efc8a90035 0x22b400d47e19166)) (q (w 0x1f96443801a8fc7 0x6a3f8c7f10035 0x641f9401b9022 0x204642983f28033) (w 0xfca007c00f07e5 0x218c4084015802a 0x1df6431877c87e7 0x1ee22c1c17d0b05))) (q (q (w 0x21441a347b990c2 0xd5e0be8356868f 0x1e9a3cec1750f39 0x5d42bf47a782ea) (w 0x1e7e0ba879e8aff 0x1f0a0bac1750f35 0x21743e2479b9096 0x1f1642a87d28f87)) (q (w 0x1f6a3e9c8570fb1 0x21a43ee47d990ce 0x1f7642c87de8fb7 0x1f8a3efc85f0fc1) (w 0x21343f247e190b6 0x1f963f587f08fc7 0x252200dc8090035 0x61c56447eb87ce)))) (q (q (q (w 0x1b1c30585a28fe3 0x126c24b84dd0cee 0x214e0c385949023 0x61c437c9bd052d) (w 0x22860398b48910f 0x229617982f51049 0x22a6140827f1435 0x22b614e8299030a)) (q (w 0xaac52d80310351 0x5400c88bc8063 0xf52458c91f001e 0x22ce2f2845f06f2) (w 0xc8c45cc1070575 0x185c22c864e9177 0x153c2aa80149183 0x251619a895a918b))) (q (q (w 0x1ac452d83170551 0x9f414c49498cea 0x67c14482aa937b 0x22241c788929593) (w 0x1bc412d833696ab 0x1c525abc6a9142e 0x129c25584710722 0x244c1b088d896b3)) (q (w 0x2d7613e88ba96b7 0x15ba5afc19d0555 0x2d8e2aa8b61889e 0x25d45b2c47906a1) (w 0x147436b4b678936 0x2dae1ac849896d3 0x28625b6c6a31325 0x164a50cc46d08d6))))) (q (q (q (q (w 0x30c33082af02fe 0xa625b7c48f090e 0x1aa43784b7193b2 0x2dd629789d096e7) (w 0x12e2059c0b30249 0x6d45704b778ce6 0x2dee2b0848896f3 0x121a5bec2850575)) (q (w 0x1a1c5b94b7f89be 0x2e0e26e89cc9703 0xaea5c2c5571161 0x161c3334b878cca) (w 0x2e2e0bf82ac9713 0x1b8a5c6c6ad0da5 0x6d42da4b8f8a56 0x20e25c9c57d1723))) (q (q (w 0x3dc24a4b958646 0x1b4a5ccc51d172f 0xe7c49e4b9b882a 0x2e7e28c898c973b) (w 0xaf25d0c65f0571 0x543ed4ba38366 0x2a25d2c927001e 0x122203cc08900f2)) (q (w 0xcbc3714ba789ba 0x18043608920865f 0x180435f4ba98bf6 0x2eb634f86c29757) (w 0x1a1c37b4baf85de 0x8f411f86e09763 0xd341a484869767 0x1c863908488976b)))) (q (q (q (w 0x2ede30085fd0dc1 0x17ec3b487c70c25 0x2eee0bf81d89773 0x8f411d8ba11765) (w 0x1dce38c87729743 0x1e825dec0270b29 0xe8c25947a18ed2 0x87c3094bbf8d12)) (q (w 0x2f0e37d8a169783 0x17fc2c84bc58c66 0x2f2637d8b80978f 0xafa5e5c6630b69) (w 0xae25e6c23d0476 0x17ec5d54bcf847a 0x2f4610e86c69757 0x2f4e3068367145d))) (q (q (w 0x16d25d6c2e91759 0x8ec5704bd58092 0x15f42c84bd7847e 0x2f6e21385b097b3) (w 0x1dd25eac04717a9 0xfec5e04bdd8e2a 0x2f8618c82b897bf 0x163a5f1c6330cad)) (q (w 0x6245de4be58afa 0xff42018594977b 0xab433a86d297cf 0x2f043b887cc97d3) (w 0x17f436f4beb8bf6 0x100c2c74bed8c02 0x2fc61d185c297df 0x2f525f9c6330bb2)))))))) (q (q (q (q (q (q (q (w 0x118c1e74bf58afa 0x2fe6307859497ef 0x1b025e3c5fb178d 0x2e5a5fdc60f043a) (w 0x16243334b9788ea 0x1b025ffc6b917fb 0xf41a84a4d949a 0x300e35e85949803)) (q (w 0x28963078a2517f5 0x7625fdc4830ccd 0x543e14c05804a 0x2f42603c00f0032) (w 0x18cc37b4bd1843e 0x302e23a89889813 0x12d2600c1771801 0x5fc2ca4c0d8a56))) (q (q (w 0xfdc1fd8a2e981f 0x30361c48c0c9823 0x18ba609c6990ded 0x16343634c158fa2) (w 0x17ec2ff858e982f 0x306e35186e09833 0x149a60ec51d100d 0x285a293c497081e)) (q (w 0x18744c74c1f8c72 0x644194c21861a 0x1f9c28e88029847 0x309e37d897e984b) (w 0x24e2614c01906a5 0x1842615c3f707f6 0x89c616c7970f96 0x30c63eb862e985f)))) (q (q (q (w 0x1dba619c2f71435 0x308261ac26304ce 0x543ee4c218df6 0x30de47a8019001e) (w 0x18cc25e86770b85 0x1bda61cc5d90746 0xdc41e64c3b8ce2 0x155c02788b108ae)) (q (w 0x1a1c5ce84b30972 0x26aa61ec3a508ea 0x4e42654c3f96da 0x310623584868273) (w 0x16d2621c6ad0da9 0x6d42be8b790846 0x2efe23a8bbe988b 0x311e07d83890969))) (q (q (w 0x22c2624c3a307a5 0xe12625c44d08ae 0x313624a8497081e 0x1b42627c00b01ca) (w 0x14e44964c518d5a 0x60c5fc4c53908e 0x315600a8c0097f3 0x125c207800f0709)) (q (w 0x14bc3cb4c57892a 0x11ac5bf4c598a6e 0x316e1878be896ff 0x2e9649380191749) (w 0x2c3262ec3231079 0x189c3724c5f8dfe 0x318e21986f698c3 0x181430486ed124d))))) (q (q (q (q (w 0x319e33a82aa98cb 0x31a607d83890979 0x31ae25e86770b91 0x2dbc636c2e514a5) (w 0xe7c1d28c2898df 0x31c607283529853 0xf42639c47512d5 0xfca4e2c9c5070e)) (q (w 0xd5c1a9817b1472 0x253e192894e98eb 0x17242e182590389 0x160e303858284b3) (w 0x31de1e980330795 0x75a63cc3870795 0xb945774c7b836a 0x31f623e835495df))) (q (q (w 0x53a63fc6391479 0x14644ae4c81811a 0x293c1544c838c36 0x1bfc3474c8581ee) (w 0xcdc37b4c878cfe 0x2f6e1c68bda9913 0x322e1ae860d0b1d 0xe62646c3230575)) (q (w 0x1dcc1364c8f8096 0xc840dc82b88ee7 0x324e0dd82bc9923 0x16c264ac15b1089) (w 0x18c264bc41f0836 0xef444f4c998f9e 0x29244fc34b0692 0x1b1a016c0a7005a)))) (q (q (q (w 0x155c2594c9b8c16 0x327e1128190993b 0x328631985d90b85 0x17125f9c68717e5) (w 0x19fc36c85c30226 0x16e421983b08227 0x10c425883ae8b73 0xf9c29244b180ba)) (q (w 0x4240de45258a52 0x328e07482a88a53 0xcea652c44b0aed 0x276a107c339041e) (w 0x3b409043398e02 0x1c24367433b80fa 0x32a6287849a994f 0x31ba655c6150d9d))) (q (q (w 0xc40904c6f86c2 0x32b61b083be8063 0x1692589c0511625 0x182c2c74caf8c2e) (w 0x32ce38286929963 0xec265ac07306a9 0x11f425c84b70862 0x41c49b4cb78d06)) (q (w 0xf42cc81a89973 0x46c02781209977 0x32fe58c85a0997b 0x3306387877f06d9) (w 0x24ba661c4230735 0x68c2cf4cc595ca 0x39c3cd4cc78c32 0x16042cf4cc981b6)))))) (q (q (q (q (q (w 0x333639983e09997 0x178c3484ccf8882 0x8945dc46918dfe 0x334e23a849299a3) (w 0x164a52dca5b1975 0xdd42494cd586c2 0x33661b0848e99af 0x122266dc45f0aed)) (q (w 0xae266ec4c1098e 0x20c20b8c17102e6 0xec24a417382c6 0x56c4184cdf8926) (w 0xaa41448c009063 0x9f43334ce1855e 0x5ce0b988aa99c7 0x126a407c831101d))) (q (q (w 0x15d2418c0f506ee 0x339e3848ce588ca 0x18f4674c3a10b85 0x67c1574ceb8d0a) (w 0x18cc3764ced8582 0x10fc2b84cef8d0a 0x2aee2a88aba99e3 0x15c2047c08f1295)) (q (w 0x12a24a5c5510896 0x1712679c34d0696 0x15543794cf583be 0x203a67cc63919ef) (w 0x13745da480f8a22 0x33ec40788a299f7 0x228e34484b8901f 0x47267dc233034d)))) (q (q (q (w 0x1a244c44cfd810a 0x33fe1ba84969313 0x31e2680c51d0da9 0xb1c4d94c7998ee) (w 0x12dc21884b89367 0x34162f78c869a07 0x2ad25c7cb8f096d 0x103c24b45dd8bba)) (q (w 0x149c24a4ab5892a 0x341e13b80a88a4f 0x230a684c3a91279 0x175c3474d0b9546) (w 0xc943704d0d8d02 0x3446286849a9a1f 0x344e259805d096d 0x46268ac4d70261))) (q (q (w 0xeac25a4d1780c2 0x1a0c385868e8757 0x346e08784b89a33 0x12e268ec6150b3d) (w 0xc9415d4d1f80b6 0x2852691c27d1a43 0xbcc14c4a15836a 0x2702693c27d1a4b)) (q (w 0x34ae23a8d2981d6 0x34b633486731a25 0x1b5a697c5170ae5 0x135c4ee4b1f963e) (w 0x11541b983cc89af 0x34c60cf82aa93bb 0x1c243818d0b117d 0x342e2b885790a56))))) (q (q (q (q (w 0x3c4699c3750935 0x34de22f8d0a9a6b 0x34dc685843f113d 0xa2423e80c0913f) (w 0x52685c10d01ba 0x15ba4c8c4bb1322 0x11e424a4d378aa6 0x314630a8c509a73)) (q (w 0x1952407c80f113d 0x43c1d5489f849e 0x22ca69dc5510757 0x27744c848b380fa) (w 0x2646039810f074a 0x33fa4eec0fb0231 0x16042d04d3d88f2 0x27562a689d49a7f))) (q (q (w 0xd126a0c0fb1a2d 0x1abc26d4d43864a 0xe8c2e544db8a9e 0xb143494d458d12) (w 0x352623d8d129a8f 0x1b1a2efc5df0d29 0xbd414b4d4b85ea 0x353e23e89889a9b)) (q (w 0x26e26a8c7390215 0x2340544d5381d6 0xc3c4d34d5588ba 0x1aa41878b0e9aaf) (w 0x22d442787729ab3 0x213e0bf85a48ee7 0xf4a6adc1cd0bed 0x10b41e64d5d8742)))) (q (q (q (w 0x357e08784b500e6 0x195a0b9c80f02e5 0x13ac243480f8c72 0x358e07889b89ac3) (w 0x12da6b2c37519a5 0x19dc2ce4d6788f6 0x168467d859c9ad3 0x117c1ea4cfb8cee)) (q (w 0x35b606189dc9ad7 0x47a69ec0df1a79 0x3ec08d4d6f80e6 0xc641a24d718186) (w 0x185437d86ce9ae7 0x9143184d758d52 0x35e637c86929aef 0x7726bdc6ff0d25))) (q (q (w 0x143c2494d7d84d6 0x360637e895c9aff 0x156a6c1c0f10555 0x14ac2b84d8587ce) (w 0x67c06e82aa9b0f 0x362e042811e9b13 0x307a6c6c5530dd9 0x113c63f4c1f8aaa)) (q (w 0xaf263fc70307c6 0x643e94d8f92a2 0x36464728015001e 0x364e06e80ed0fa5) (w 0x12d425b83ad18f9 0x2b450d4c7d8d12 0xae464882bd0636 0x258c2b086e29b2b))))))) (q (q (q (q (q (q (w 0xa9a6cbc3250d36 0x12a26ccc19f050e 0x1a142e14d9b88d2 0x171c34483ae9b3b) (w 0x13041f04d9f8b8a 0x1a246054da18806 0x18cc34285ca9817 0xcb419989aa9b47)) (q (w 0x8bc01e81a69b4b 0x36a62cf8da78b3a 0x36ae0b581630fd1 0x36b610b83091885) (w 0x36be06480d10e3d 0x27526d8c4eb14a5 0xaea4eac50308f6 0xb6410b4db392a2))) (q (q (w 0x36d636986cf046a 0x3272454c8a90531 0x270a64ec68708f6 0x1b0a4e1c69b05fe) (w 0x12144de4db785fa 0x2636286898c9b73 0x1d540848ba30325 0x36ee3b7876b0e36)) (q (w 0xa5c6dec2250d8d 0x12c2544dbf85fa 0x27a26e0c109057a 0x2d7a6e1c3250a66) (w 0x1e343e84b5f81f2 0x371e23280a69b8b 0x26ba4c5c98b094d 0x143c6b14dc98e0e)))) (q (q (q (w 0x373633d82aa9b97 0x29b26e7c47519fd 0x20a26e8c6330d0a 0x2fc20b8c1710646) (w 0xffc1de48298b02 0x11ce3ca847297e3 0xe0a6e9c2c5135d 0x19cc25e4dd58822)) (q (w 0x26da6ecc6f71baf 0x19bc6c14ddb858a 0x14cc36f4ddd8d2a 0x13ac4af4ddf8d36) (w 0x378e30886c09bc3 0x18c26f2c3b70acd 0x10cc1d74de7941a 0x18cc0894de98b8a))) (q (q (w 0x37ae17289cc8227 0x1b526f6c06103b1 0xdc20983870c2a 0xd6424384dd029e) (w 0x30c55b4def8902 0x37c60428118956f 0x44a6f9c42d0af1 0xe241e841138bae)) (q (w 0x37de2a985729beb 0x353a5c1c2e51705 0xf41c14d4f821a 0x186c22c86589bf3) (w 0x2c7e2898b1e9bf7 0x2cf26fec4650aed 0x11642bc4dff88ea 0x1252701c5131c03))))) (q (q (q (q (w 0xd3c3d34e058a22 0x5d61a781748f4f 0x15fa3cec34f0f39 0xd3c3cf457f869e) (w 0x1e7e37d8dd0869f 0x35e26c9c0f11b25 0x1c0c5b14d798cfe 0x356637d8d5896c7)) (q (w 0x36226d0c5fb1b41 0xb146ee4d898582 0x1fae28387ea9ba3 0x30e24a4c6a91291) (w 0x13cc5e94c398d0e 0x32de0088cb697a7 0x2d9a63fc3ef18fd 0x86c5124b6781e2))) (q (q (w 0x30263428c08944b 0x171e2e3866b0b95 0x36222e5c67f0d21 0x11e462746918512) (w 0x30461fc8c10989f 0x2712615c4f31855 0x268a6c4c3d10076 0x13a41f04ddd830e)) (q (w 0x15f45164e0789be 0x355e28b8d56945b 0x26fa62ac01918a9 0x255628e80f712aa) (w 0x221c5218b8310a5 0x2b45ea8a1a9707 0xa6c14b823d059a 0x9f451582bd03ae)))) (q (q (q (w 0xa5a50dc171036a 0x9f450d81d7043a 0x2f5c0eb4a1b836a 0x286c00f829a9c13) (w 0x6d40ec817304fa 0x17f450dc1870afa 0x63c14d4e0b96f2 0x33060b88cc09c1b)) (q (w 0x3392707c6fd142d 0x6d415e4ce58e06 0x53400581309c23 0x26fa0a6c0350352) (w 0xf02709c6ab0a16 0x296c6c14e15887e 0x1a4c336866f162a 0x37e252dc2c501e2))) (q (q (w 0x36bc7034e17881e 0x38660b88a430916 0x5c4136877317b9 0xb3416782b88ee7) (w 0x28a651485b2859f 0xe125eec23f047a 0x16c270dc03d0b32 0x387e2be8e1d871e)) (q (w 0x12941de846716d5 0x301e4868c069c43 0x388e30e830d0dad 0x328a712c5531bf9) (w 0x4343ed4ca38582 0x1ecc2a54e27821e 0x230c4928e298eda 0x3e607c8c709c57)))))) (q (q (q (q (q (w 0x138c2434c71892a 0x1c7c6608e2d87c2 0xa1415e4e2f82e2 0x291c2434e318202) (w 0x9c6194e3389e6 0x5c424484870d86 0x1c3c39480d29867 0xb0408d4e3582e2)) (q (w 0x28cc20e83c09c6f 0x86c0cb4e398716 0x38f63a881969c77 0x38fe08680dd0235) (w 0x390629c853511f5 0x390441c85331091 0x151419a89e89c83 0x59c40349e9820e))) (q (q (w 0x5843f34e438fd2 0x18fa0aece4302ba 0x58634285cd0c0a 0x164c2c782250c25) (w 0xbd46cb463f8cc2 0x3c00c87e49b2f 0x15ca721c7ff002a 0x42471a4df39be6)) (q (w 0x145c36a4e458202 0x1a1c2a984bc9c8f 0x116428a85749c93 0x393617b86c29c97) (w 0xaec15c80470215 0x3945648c4e9c9f 0x13c02984b49593 0x1a241d18ada9ca3)))) (q (q (q (w 0x39564a686e09ca7 0x15c272bc7930735 0x15044d54ba7974e 0x2a4272cc1710a76) (w 0x5c45714e5b8d06 0x22b60b888ac95c7 0x1a387c1710e1d 0x5c4389400782e2)) (q (w 0x28660b88a188e27 0x1c5238fc1710e3d 0x5c438d471582e2 0x1dbe0b8876e8e37) (w 0x1daa3b8c1710ee1 0x5c438c476b82e2 0x1d9e0b887668e33 0x2d62101c1710405))) (q (q (w 0x5c461f4b5982e2 0x26ae0b889aa987f 0x2faa61ac1711869 0x5c46ca4beb82e2) (w 0x36960b88da49b2b 0x36ba454c1711151 0x5c46dd4daf82e2 0x36ee695881c82e3)) (q (w 0x397606d80e71179 0x6f272fc0fb094d 0x1eb2730c71b0ec6 0x174c4144e638f2a) (w 0x399638d876e9053 0x21d2733c7150fa1 0x28a734c8ef030e 0x187411886530876))))) (q (q (q (q (w 0x8c638787228147 0x39ae0c9871b0eb1 0x1f82736c5410dc9 0x240c00c800f002a) (w 0x186c22b864e9cdf 0x39ce38f83e09ce3 0xe2c1de4e758836 0x198c2d94e778882)) (q (w 0xccc5154e79857a 0x61c14d4e7b8372 0x43c72881189cfb 0x1da43d484fa9cff) (w 0x31f41d884b489f7 0xa640128e6a9d03 0x9145154e83852e 0x138c6d289ab168e))) (q (q (w 0x3a1617e82ed09e6 0xd8424582950b29 0x15041c584a49d0f 0xe446d7879c9d13) (w 0x63414b4e8b871e 0x3a3e0568e349d1b 0x3a46298852d0f31 0x15c2749c23f0c5d)) (q (w 0x2a6274ac415081a 0xd6c7394a9985e6 0x121c06680c71d2f 0xe441c584691596) (w 0xddc077849a9d33 0x180c30486d09d37 0x3a7e02983ae9d3b 0x268a750c5a51219)))) (q (q (q (w 0x173c2e24ea38186 0x338433d8b149d4b 0x3a9e0788cbd0552 0x181c30281e919e9) (w 0x171402f85c299eb 0x3aae30386051d53 0x3ab63cc878d0735 0x30c0748acb1041)) (q (w 0x3ac665c88429d5f 0x3ace08f80b90241 0x39ca75ac1b51455 0x14fc5714eb78212) (w 0x2b7a75cc6e11266 0x3ac447a4adf82fe 0x1bbc37986870a56 0x1df2758c6050c12))) (q (q (w 0xcd415f4ebb81be 0x3ec42181b51d7b 0x3b060da81da9d7f 0x395a761c6850ddd) (w 0x61c44b4e578e3e 0x180c30486ce9d8b 0x3b262cf890c9d8f 0x1df2765c101094d)) (q (w 0x712766c0dd01da 0xd844864ecf80b6 0x2b9e02d8ae69da3 0x3b4e1a282e50559) (w 0x210a76ac3291085 0x3aac0e24ed795d6 0x84430286070b8a 0x121c0138e449d57))))))))) (q (q (q (q (q (q (q (q (w 0x23942348d9b174e 0x15c441084dd0a22 0xd1429582f905ea 0x1a2447a83251546) (w 0x98445b83891d56 0x1c0c49387091246 0x181430184650c9e 0x3aae108820b04f2)) (q (w 0x3b6647a89e91085 0x249c30385c30d12 0x180c232864f0e06 0x84410582790c0a) (w 0xd847504eab9d56 0x210a750c60306b2 0x3b764818edb82c6 0x36c1a94eab9d56))) (q (q (w 0x210a76fc11901ce 0x10747394ee182b6 0xef405683f90982 0x122c24384a50952) (w 0x22dc2fc846906c2 0x3b960578bfe9dc7 0x38d427284f50f31 0x3b9e45b85f90e2a)) (q (w 0xaec0b08325124d 0x38c408082850356 0x181c10a88630416 0x2e0c17a89229dd3) (w 0x3ba47738b83910e 0x3b8c24584870716 0x194031836108d2 0x208407481189dcf)))) (q (q (q (w 0x61c44b8ee99dc2 0x6ac0e281d700b6 0x3b9c47a86890b9a 0x984303860500c2) (w 0x24342ec88d30c92 0x21fc1088eab0b9e 0xc940618ed29dcf 0x286433789270916)) (q (w 0x30442e68161112e 0x5fc0c481870836 0xefc1e181ab0366 0x181477381db03ba) (w 0x181c2fc821510c6 0xd8443f8261116e 0x173c48685d911a6 0x3192769c20b1d56))) (q (q (w 0x3a3c25882851a42 0x122c7708ee91c6a 0x1842de8649116e 0xd841df806300ca) (w 0x2434769838910fe 0x3aac2ec88d30b9e 0x389449344b1912e 0x11040e8890313d6)) (q (w 0x19943308a190b26 0x18c1b088b70bf2 0x2e0c25845bd80ca 0x304477188f50b7a) (w 0xefc1de806300ca 0x9e41b08ed30712 0x24342ec88d30c92 0x8441058eab0b9e))))) (q (q (q (q (w 0x35cc76144b190fe 0x18143048d43124e 0x16f6755864904c2 0x181430483371d85) (w 0x8447558649042a 0x3b7428885749707 0x249c19289330a56 0x248c17c88211706)) (q (w 0x23942de82e51d3a 0x3aac324864b0962 0x3cc070877c8963 0xb9417c82af1042) (w 0x1bdc4918319068a 0x181430486851c1e 0x78c0e18edd04c2 0x210a070c4b103be))) (q (q (w 0xc9453182bf02ae 0x3860d580e1124e 0x1a143448ed9124d 0x181c30280e10b8a) (w 0x248c723882081c3 0xb94079c2f505e6 0x9843018609068a 0x249c34286f683bf)) (q (w 0x18143048319064a 0x3840ef88968b7b 0x2952070c5bd1dba 0x145c68088e519e2) (w 0xbd417989231042 0x77e17286030c12 0x3a452acee11041 0xe240ef8897055e)))) (q (q (q (w 0x181c3028cf50b9a 0x234c0f781e71dba 0xb942ea890d0bb2 0x98425880e1068a) (w 0x3cc44b41df8b7a 0x77c0f4866f054e 0x3840f7834505ca 0x12c413086030c12)) (q (w 0x35fa070c5bd1dba 0x22ec42140f388ea 0x14ac252866503bf 0xeb447a80e10712) (w 0x26ee19289ba9707 0x1d9a632c685124e 0x12c2678c75d0442 0x154c76e4cf58bb6))) (q (q (w 0x284c4934d7381c2 0x3842958d731427 0x181430385c50356 0x2e0c1d78cf50d12) (w 0x33d42e34b8387de 0x36745094cf58c0a 0x181467a81ab03ce 0x38429584b10c0e)) (q (w 0x4740778eba83cf 0x363c51980fb11ca 0x79447a83890a56 0xe8c1d381ab03c6) (w 0x12c40f38b8301c2 0x79463285c483cb 0x2e0c2ec83a311ea 0x38429581e70712)))))) (q (q (q (q (q (w 0x210a070c6070c0a 0x5fc51041e58646 0x12c614a848e83cf 0x1bda509c3211355) (w 0x28ce30286090aa6 0x2ccc5c1c4a3057d 0x33d6012819098cb 0x35ce11082270b21)) (q (w 0x9dc3ff815f1085 0x1c471f877c9d57 0x18243438d8c9d77 0xcdc3774d8d8c0a) (w 0xb9c17887709da7 0xc5a770ce071db3 0xa9e15382ab01d2 0x3b12771c08307a5))) (q (q (w 0x1694472890d163a 0xefc0bf83591d42 0xa72750c60303ba 0x98463d4ec585ea) (w 0x3b22773c0e1122e 0x3b9c0bf81d11666 0x98430386031d42 0x3a8646980e1122e)) (q (w 0x12d42958ed51265 0x245c75f8ea10712 0x2a744214ea181c2 0x248c34d8ea111ea) (w 0x180c232864f0e12 0x82c13c89030c0a 0x3a86755887f0422 0x3b260da8bcb13d5)))) (q (q (q (w 0x3b561cc871f0f25 0x8414284a30846 0x75c15f86e10082 0x2a8c76089eb1d92) (w 0xed434d81b5064a 0x193c38489231d42 0x1814301827908ca 0x21fc48182110416)) (q (w 0x98407089171d56 0xbdc4d54ea1916e 0x3a8676d8ea09dcf 0x267a774c3611459) (w 0x193a4cfc2850e26 0x180c30284650e06 0x33161c78cc49dd7 0x3a844938eeb1db9))) (q (q (w 0x8441058eab04f2 0x8c6118806a9d43 0x2c2e1cb81091615 0x3aae34e84e30d7d) (w 0xe0c3be80f11979 0x192475043e987d2 0x3bae17a89bc9dbb 0x1a4407683e90b45)) (q (w 0x1b3a1f4c6070c06 0x248c74e83130286 0x30c1f488971dd6 0x854304820b0242) (w 0x7a40f785ed0c06 0x50e76e8ea103e2 0x7c60da8bcb0571 0xe3c0f280e1122e))))) (q (q (q (q (w 0x38448b8d8d11ea 0x50c43f85e511a6 0x3b6c4818edd1d42 0x24dc6b684888287) (w 0x56c41043e988d2 0x210c1f488e50a22 0x26846fe84dd0a56 0x17dc6c688f50106)) (q (w 0x384108820b04f2 0x2c1c41042798d16 0xb9417a82f9112e 0x7a40f28261068a) (w 0x3b74750827903de 0x50e0a18edb1206 0x18241a282e50da1 0x3b740f282610c06))) (q (q (w 0x3b4a0a1c1431246 0x3b740a1891f0cfe 0x85410886050c12 0x7962958a628287) (w 0x21fc29581b514c5 0x192432582770aee 0x58c0af89030ffe 0xc9407089171d42)) (q (w 0x3864218143124e 0xc947648b8314c5 0xcdc5194143836a 0x7a634382150422) (w 0x1f5a0f7c05f1a3d 0x5fc14b42798ee2 0x192e0c38bd887d3 0xa72368c69b0d81)))) (q (q (q (w 0x198470e491f82fe 0xe3c5c94a33925e 0x182428b86ce9707 0x1641d84bcb8c06) (w 0x347e1b0848a80b3 0x31ba6b6c17f0b45 0x327c2c74d8d89d6 0x9fc14b4c9f8b26)) (q (w 0x3a8614182b89d3b 0x3b4e29b86290dbd 0xd8476ec4e31881 0x3bbe38c87c69ddb) (w 0x772778c71b1869 0x1122779c18304ce 0xda42c947a18f42 0xe5c5994ef58312))) (q (q (w 0xc7c60d4ef7836e 0x3bee12287709df3 0x180c304830f1c8d 0x3bf623085709c8f) (w 0x3bfe3b581b30e29 0x1afa780c1b5122d 0x1b02781c69d0982 0x1bca782c69f05da)) (q (w 0x143c7634f078632 0x3c2600f87149d8f 0x3ec15d827b0cf9 0x181c3048475154e) (w 0x3c3609282d69e17 0x1c7a1aec35d0779 0x17e47144f0f8096 0xb4c0934f11916e))))))) (q (q (q (q (q (q (w 0xb4e3b3875c824f 0x245c2108427159d 0x14ac19185bd1e22 0xb4e16981bc8b7b) (w 0x2b3e193831f0edd 0x29564918e4714a9 0x11a47194e479dae 0x173c76883be9daf)) (q (w 0x239408c85c500c2 0x3c2c07688d3038a 0x1a2463e83a3075a 0x18140e68ec9122e) (w 0xc94303821110c6 0x2a8c29584b50712 0x3b4652a8e4711ea 0xb0408f8b051d75))) (q (q (w 0x391c47a8ed110fe 0x6cc38f8c30960b 0xaec14288b71d7e 0xc9407d82bf048a) (w 0x43c086877d003a 0x21fc1608aa89d77 0x434766877d1d76 0x2a8c2138b05021e)) (q (w 0x295434d83250dc2 0x239252ace4711ea 0x2082554c0f11d5e 0x3b1c4728a991796) (w 0x225c491827d0e12 0x53a582c90314aa 0xcc24d40918122 0x4fc6d784fa9797)))) (q (q (q (w 0x109c2608da1008e 0x2a8c4de82bb0dc2 0x100c13e8325146e 0x1a6c17a86c112c6) (w 0x225c45b85f9160a 0xf8252ac90314aa 0x11942dd4b058846 0x71c13587ff0e06)) (q (w 0x844030805103b6 0x21fc0d580e10c06 0xcde19b8eb0838f 0x19522ddc2150422) (w 0xd841e1843f0e06 0x1ec3be8691121a 0x180c302806100e2 0xcdc47240e181c2))) (q (q (w 0x85410886fd1d8e 0x5841e485c4866f 0x1ffc1358ec1122e 0x218c302820b0106) (w 0xf260308607042a 0x24322ddc7030b75 0x2cd40ec83bf15be 0x173448b81b5071e)) (q (w 0x18141e488d31d3e 0x1274303860307de 0x2e2c0ec43c980c2 0x245c28881b5062e) (w 0x19b43378685092a 0x82c03081c70792 0xcdc4918aa9042a 0x16ec08c88e510fe))))) (q (q (q (q (w 0x71e19b89231552 0xc4415f85cd1e01 0x181430486f70632 0x82e07d887f0c0e) (w 0x30cc76b84e30b79 0xaf418d83210cbe 0x6d41cb8e31057e 0xe241058685122e)) (q (w 0x11a449b8d9b0a56 0x295449388b70bf2 0xeba105c0fb10fe 0x17342e2805d0bb2) (w 0x85630383ef0c0a 0x245c0da8a691085 0x29f210ac49d042a 0x6d441082bd05f2))) (q (q (w 0x125448b84dd0a22 0x3b3c10a866d0d0a 0x71c07d820b11ca 0x248c554821110fe) (w 0x240c52a8927066e 0x38456488e4838f 0x25ec03d88d30efa 0x71c1608cbd0242)) (q (w 0x240c19b89231552 0x77a070ca55124e 0x386070889704fa 0x249c07081e911e9) (w 0x38676d890314aa 0x16ca0e3c0e91c6d 0x6d471841df8cb6 0x82e0d98e3483d3)))) (q (q (q (w 0x14d408389511175 0x85608487148423 0x28aa19bc31b0ed5 0xfbe1a283c9839e) (w 0x1cea2ddc1bb1615 0x123a2dece4f000e 0xd844c045f986c6 0x2a643328a3a8c07)) (q (w 0xc640d58a2a8c0b 0x182606887148c0f 0xe6c022804b03b5 0x1ffe0248e8e8efb) (w 0x5cc2348937094a 0x1df40568d9a9043 0x1e64399878d01a6 0x772421c17307c2))) (q (q (w 0x21fe00f88638312 0xd1244bc02903b9 0x1bf45b9413d827a 0x234e6608486916f) (w 0xf841b684c11881 0x1046cd48e58f0e 0x23d60db839703b6 0x121a481c70913bd)) (q (w 0x316a486c36717de 0x38b248bc7090a2e 0x199a491c78706da 0x108c5794927898a) (w 0x1e543d684fc9303 0x28ee1ed84fc8f2b 0x150452ace931835 0x2b7e3b58aa9959e)))))) (q (q (q (q (q (w 0x1f463e88a550ed5 0x3a4c486865b0dc1 0x1db252ac7d707c2 0xb5c3e78663121a) (w 0x49460d86a30c5e 0x49652a87470ee2 0x138c52ac69d0d85 0x4960928e2896e7)) (q (w 0x39ca5c5c60f0d81 0x6d45bc8e310bfa 0x30ce02581d897df 0x355a620c7a909f9) (w 0x244c4848c5b8e12 0x1f1c34f8de29aaf 0x378e27187691356 0x1722716c69f0d81))) (q (q (w 0x378c6204e478cd2 0xffc2434c418ed2 0xc3c35488269d3f 0x199a757c9a71956) (w 0xd6c72b4eb18d4e 0xafc2fe81b307c2 0x14ec19281431caa 0x11a4254842119e6)) (q (w 0x3b0471d81d899e7 0x1c6c72b8759036a 0x24b46ab88269d77 0x76471d81da9d7f) (w 0x8c1dc8cc09d8f 0x17ec3008a7a9d9b 0x3b46179829c9d9f 0x150434d8ed707c1)))) (q (q (q (w 0x63414e4edb8a76 0x13145824f0185e2 0x1c6c56786e30dca 0x2e2e17b8b8a960b) (w 0x2682785c18303ad 0xc0c1a24f118e12 0xa0c61a81d70306 0x15f40da86670566)) (q (w 0x40438d8e570ef6 0x138c252804902e6 0x11a41ed84c509ca 0xace1b08369126e) (w 0xc0e5ec81cf15c1 0x117c1e585d9107d 0x32e441d477b906a 0xf841ca877a9e27))) (q (q (w 0x5cc65c81010e3e 0x1241c483fd06b2 0xda449b8469094a 0x122478982b306c2) (w 0x1f62159c4690916 0x2fbc72b4f1580e6 0xf7c2ff8667016a 0xd84159860107ba)) (q (w 0x122c1fe817306d2 0x11a425280490912 0x40438f42b3926e 0x3b1a78bc38b07c2) (w 0x330278cc667056a 0x1241fe81730202 0x131478b84a51e37 0x1241fe81731326))))) (q (q (q (q (w 0x3c5e2348937094a 0x1b92630cc610b8d 0x1e4419281431986 0xa40ee8b6d186a) (w 0x12478b83630046 0x330e49b8469094a 0x1e743ac84c51e31 0x1c7c38d83e11e2f)) (q (w 0xe2c1dc838f0202 0xff40b984691e36 0x1bf44bb4f198092 0x226c44e88911e37) (w 0x174c6d14f1d911e 0x232c48488ff1e3f 0x32e40da877b11fa 0x8c01481d90356))) (q (q (w 0xd6449b8f1906c6 0x330c23484a50712 0x330e0cb81d68ef7 0x138c4d582e91881) (w 0x3c661748e2c9883 0xe3c0da8a1f1981 0xe2c7394f219d9a 0x1dec2454f2386c6)) (q (w 0x1dee15984690912 0x3c8c38f871b1e2d 0x3c84766846906c6 0x3c5e1fe80490202) (w 0xab40bf82b503b1 0x207c36080e905ca 0x1c0c4bb89211596 0x137449b8bed124a)))) (q (q (q (w 0x199c13d85fb0912 0x3b3430084690bfe 0x22544858667016a 0x1dec30085ff1202) (w 0x122c1fe81730566 0x11a425280490912 0x1c7c58242b3926e 0xe540d889aa8ef7)) (q (w 0x3c960b5806a960b 0x1642785cf0b0ed5 0xb5c15c865b039e 0x30d41a083430506) (w 0x3ca616886669e4f 0xad42c5876f068a 0x76c0ee81ad056e 0x3c9e77986131e4e))) (q (q (w 0x1d14059816b0462 0x1c7c38a871b0f9a 0xff40b98cb90202 0x24dc23484a50092) (w 0xda427684eb09be 0xadc736474586c2 0x3ab4014842303b2 0x4047908ecd1982)) (q (w 0x8c44b4e6d8092 0x137c78b8e6c912f 0x24dc23484a507fa 0x174c1e74e6d82e6) (w 0x201448e808308c6 0x206a1e7c91311b2 0x1aa437d8977137e 0x235c78f891a92ef)))))))) (q (q (q (q (q (q (q (w 0xf3c4bb8f1f9222 0x7740ec826b0356 0x3c847668cc10052 0xd6426e81730202) (w 0x13ac024838907fa 0x25bc2ce4f2b89da 0x24c444985810ba6 0xc790496f9122)) (q (w 0x22244b787811d5a 0x1d1478b8e6d1e56 0x1241fe835902e6 0x137c49b8469094a) (w 0x3b340ec474589d6 0xab415a817f178e 0x3a4187827b016a 0x2254490881f0cce))) (q (q (w 0x13b43a286010bfe 0xff402482b309d6 0x24dc244848b094a 0x303a159c17308d2) (w 0x1d1636b8be90c16 0x33427284f51ce5 0x301600f8c0492df 0x303e00f802503b9)) (q (w 0x303c13382791d25 0x108c122896f1042 0x50c19286e514c6 0x129402480ad02e6) (w 0x2db45f6893708d2 0x1e841e142798566 0x1d12766c38b1cdb 0x209c6ab830f0e12)))) (q (q (q (w 0xc3c61347459212 0x1d163a28f17900e 0x3cae30085ff0ccd 0x3cb638189a11069) (w 0x232c797c5d91b45 0x3cac7668f2d11fe 0x212442384f309c6 0x6ac15a81b50e8a)) (q (w 0x9460781d904d6 0x30c0b98821003e 0xe2449b848509ba 0x1d1665c8469094a) (w 0x9e61598279027e 0x30d409e4f31851e 0x3cce5f68b6d064a 0x3cca79ac35b07c1))) (q (q (w 0x9c74780ad0e36 0x1240b98f31090e 0xacc49b8469094a 0x9943b54f31851e) (w 0x3c8c15b89d084cb 0x1d641b0835b1d8e 0x11a425280490e36 0xbc414e4f33926e)) (q (w 0xcf45304f378302 0xa414d829d03ba 0x3cdc1fe877b0046 0xbc46a1477b8916) (w 0x1c5438d876b186a 0x32e665c882e9e73 0x1a8c1974f319e62 0x108c35083e0865f))))) (q (q (q (q (w 0x274279dc6e50dc6 0x33040b78f23065a 0x4044d181870302 0x24dc252804904fa) (w 0x11a4244848b07fa 0x3cf65f6817313a3 0x122479e80030ef5 0x11a4252804902e6)) (q (w 0x3ce23bdcbed126e 0x5cc5b68a37035a 0x24dc23484a50092 0x3cc406480d117da) (w 0x3cca3bdcf310ef6 0x3cc623484a50772 0x1fc414e82270c25 0x6144e84f33830e))) (q (q (w 0x6040b749d19346 0x111a0b7c18704fa 0x59c798841b07ee 0x13b43d284870ace) (w 0x2fb40b98e8f0e3e 0x2b423484a50092 0x1f547494167926e 0x13a437284230f2e)) (q (w 0x121c5bf82b7036a 0x9c0128c0f03b2 0x5cc1598167003e 0x2fb423484a5126e) (w 0xb3437141678ef6 0x108c31742cd8d46 0x3ad451586e5035a 0x27446d787d7064a)))) (q (q (q (w 0x1245f6817302ce 0x59e49b8469094a 0x173c31985811b39 0x1e0c1c5836c8ef7) (w 0x13f43d487ad0ed2 0x1e5c3d3478387fa 0x15fa3d6c38b071e 0xdb43c0877f072a)) (q (w 0x1e0c35d86670f5a 0x1e5c758457f87fa 0x24824e8c38b0f5a 0x1e62798cba905ea) (w 0x99279cc4f309c6 0x145c409426584d2 0x17942d242699196 0x8c40ec4f3d8c2a))) (q (q (w 0x1c543b582650476 0xbb474e426582e6 0x137413c8f1c9d3b 0xbbc362427982ce) (w 0xf5c51d42ef8d3e 0x5540a882d69477 0x3c8c3d3892682a3 0x1224245818707fa)) (q (w 0x11a413e8f2b1346 0x7441e14f1d871e 0xc6c1fc8a2b1e7f 0x199c26287bf09fa) (w 0x9f423481871d16 0x1daa7a0c4850f62 0x92a7a1c1d7035a 0x30d419081ad0486)))))) (q (q (q (q (q (w 0xd6c79186a502e2 0x3d0474584870cce 0xe2c1c7862d1e3a 0x1f5c38d84691e56) (w 0x61c13e8a990e3e 0xff46604e8b8302 0x36527a0c4890916 0x28ec4694f45836a)) (q (w 0xb443df48d387ae 0x1b342d142d1898a 0x3440c289a29e8f 0x377478e8f409e93) (w 0x3d2e7a4871b08d2 0x4040848f491d15 0xb9c61a8f429d17 0x3d3613e829705e2))) (q (q (w 0x3ce43638e9f07c1 0x3d3414a8e8b16e6 0x1c7c234827d1e56 0x3d2c7a4871b0e2a) (w 0x3a2e1c581010212 0x121a74fc1d11455 0x1ec44694f359e6a 0x6047a248d38e3e)) (q (w 0x234c72b827d1e56 0x3d3e0b98469019e 0xa5c10e82cf04c9 0x395c0da8f4f03ae) (w 0x9f4795817311a6 0x3d3210ec0cf08d2 0x3cac10e82cf830e 0x1c5438d846904fa)))) (q (q (q (w 0xc843b5421d82e6 0x9ac333834505aa 0x6047a2816d0f4e 0x3cac0b98f4d05ea) (w 0x1b1a7a7c74d04fa 0x38bc2438f5187fe 0x3d3a717c7151e72 0x5cc38a871b08d2)) (q (w 0x3a2c10e82cf019e 0x3d2438a871b1e96 0x5cc234827d1e56 0x87608481070202) (w 0x2c3c7a38581107d 0x121c795896e859f 0x7740eb83b9056a 0x290c60c896e9d17))) (q (q (w 0x4fc2434f4786c2 0x3d560b282309ea7 0x121c66083d71d76 0x4240808469027e) (w 0x18c45bc4f5782e6 0x3d6638f87d71cae 0x3d6e15c82d50ccd 0x2f5e72b8bd71eb1)) (q (w 0x3b1c7acc2b70689 0x7fc4b784870772 0x1d6474581970442 0x3c8a0ffc1730e36) (w 0x3cac3338c350d4a 0xee41ad8ec7056a 0x7fc3ac8279090e 0x5cc38d838f0f4e))))) (q (q (q (q (w 0x87415988210716 0x40408484a502ce 0x12920ffc469126e 0x24dc41084691eae) (w 0x129410e82b303fe 0x7fe0b3893708d2 0xf5c75d809b0461 0x4e204dc1731982)) (q (w 0x13dc2348b730d3a 0x6d41808cc28273 0x26c1eb877d1c5e 0x2eac09c8e991982) (w 0x20840ff84f7090e 0x11a4252821d0566 0x1d6438f879302ce 0x4240b981010e36))) (q (q (w 0xe2c7a3409b926e 0x3d5476041ff88d2 0x42441081ff1cae 0x87415981730202) (w 0x59c49b8469094a 0xc6c78542798136 0x1a9609e82b70642 0x26c38a827907ba)) (q (w 0x59c10e82b31042 0x4040848469094a 0x3c9a13cc173126e 0x1c6c1358231026a) (w 0xf740b9871f0f9a 0x26c0ff836717ae 0x59c10e82b31042 0x4040848469094a)))) (q (q (q (w 0x3d4c13c8173126e 0x59c10e82b31042 0x4d649b8469094a 0x13dc5d587150d49) (w 0x24dc08081730212 0x197c35f41ff9042 0x2ebc61a81fe84f3 0x26c09a84f71756)) (q (w 0x4040b988210e36 0x129410e82b30212 0x26e0b3893708d2 0x3340838745105d) (w 0xacc04d8027090e 0x59c49b84a5043a 0x3cac4e8409b88d2 0x137c6dc829105ce))) (q (q (w 0xedc1ad81dd0ace 0x11a425281730772 0x242c6ba8920826b 0x36bc70381ff924a) (w 0x121c24584dd043b 0x24dc0248173026a 0x4d623484a50716 0x122a148c3431b71)) (q (w 0x11a426e8291043a 0x8761c5804902e6 0x874148cde5090d 0x3ca414c421d88d2) (w 0x1eb4791828113a2 0x36bc24586a588d2 0x11a426f84e91c0e 0x87409a47458716))))))) (q (q (q (q (q (q (w 0x4d62348937094a 0x129409a84eb0521 0x4047a5413588d2 0x129449b81730092) (w 0x3d6210ec48508d2 0x8c47a681db052a 0x34438d871502d6 0x12940248173015a)) (q (w 0x3caa118c93708d2 0x8c6234823104fa 0xb9c1a083c9052d 0x34438d8c3504fe) (w 0x12940248173015a 0x24dc11881ff08d2 0x87424584dd026a 0xfdc2b341ff88d2))) (q (q (w 0x121c05680d11982 0x1240b981ff0912 0x4d449b8469094a 0x248a0ffc1670136) (w 0x3446d7841b07ee 0x12242438bab0ace 0x12409a81ff09d6 0x5cc2348937094a)) (q (w 0x226a09ac09b02ce 0x7fe44e88911aea 0x37ba10ec5650785 0xc3c2e985811c8e) (w 0x244c46c891d079e 0x24b2118c977104e 0x6d410e82311e3e 0x9ac0d5838903fe)))) (q (q (q (w 0x940ee81d9094a 0x59c2348821003e 0x13b427584dd0186 0x4d415984850136) (w 0x9c0b4882082cf 0x1ffa0ffc469090e 0x24dc24384a5004e 0x7fa10ec17308d2)) (q (w 0x26c09a82b302ce 0x1c7c3e68f32826b 0x13a427583690502 0x5cc244848b0536) (w 0x1c547a64167830e 0x129402482318e36 0x3240b9893708d2 0x24dc024816701a2))) (q (q (w 0x26c0c38bc7094a 0xb5a0b3c13508d2 0x41c15b80b30686 0x2f045f587c70e82) (w 0x198c32d821f0476 0x21fc77a8bbd03b2 0x13b4410801f004a 0x4d404d84df09d2)) (q (w 0x2ce49b81670566 0xacc05981ff0135 0x4e473a40b382ce 0x121c10e856706d2) (w 0x2cc2758bd31756 0x24dc05684a50092 0x4d404d817308d2 0x1a9204dc1670566))))) (q (q (q (q (w 0x247c51140b38722 0x4d630a89a705ca 0x4e61ad83911e45 0x2d2c50b82d91359) (w 0x16740bb822f0cd6 0x2c3c30a85e51e7a 0x26820b3c0e10d52 0x11461942918a2e)) (q (w 0x11c02081d88567 0x5b2159c2b30952 0xa54567834504d6 0x5641a243c98302) (w 0x1a962b08486879f 0x1ea425481010e1d 0x13f61fe84fd0f06 0x1e9a05bc101016d))) (q (q (w 0x6b433384270b6e 0x5c43de8f1d07c2 0x1c6c7a0871f02de 0xbac09d80b7000e) (w 0x33746e08f2b1e92 0x122c1fe827d0532 0x268c0c084690912 0x1d0608084a882df)) (q (w 0x3a443c087150166 0x5bc27e85310a66 0x12242458cdd07fa 0x9f46e08f2b1e92) (w 0x3a7c1e040b388d2 0x108420e88d30636 0x13243dd854b0f7e 0x3d143ce86670792)))) (q (q (q (w 0x3cac45d8f4d0302 0x1c5438d8daf019e 0x2cc064870f0e92 0x5cc234827d1b82) (w 0xb543df416f9e92 0x28ac2db879d0cce 0x5bc04d42d584fa 0xadc0e7834482df)) (q (w 0xe6c31684a905aa 0x3d340c082951e8a 0x14cc3eb87930e36 0x381c243835b0a5a) (w 0x3cac7488daf0a62 0x3d2405980c90e2a 0x2ce234827d1b82 0x5ba1e4c6331d85))) (q (q (w 0x2ce04d81730166 0x61c4d180c90461 0x3d247958dc10166 0x2ce0b9846904fa) (w 0x6c42a58ae30b6d 0x1c7c0ba87b301fe 0xf843cc876d1356 0x16dc0e883c081ff)) (q (w 0x5be3c3879d06da 0x1b1c118c3ff0c21 0x1f3417a8dbf09fb 0x1e0e26486668c5b) (w 0x1a142c086331d49 0xe4403183be8f5b 0x13cc1318de28f7b 0x2b3c0ac854a8fff)))))) (q (q (q (q (q (w 0x1db43d987ff068a 0x13cc26084eb0f2e 0x1dbc3a7816c8fff 0x18440ba87c88e9f) (w 0x1d3c34f8e2d0cce 0x1c7c0b7482184c6 0x3fc080841d084e 0x1aec2bf86670952)) (q (w 0x13ac279818105da 0x122c4d18cdd0532 0x3cac7a48b3f0912 0x3fe234827d1b82) (w 0x3d3a0b7c1b50b6d 0x2cfc2758f390a86 0x32438a871b1e56 0x11a413e8dc101fe))) (q (q (w 0x121a2bfcf4902e6 0x3fc6d7857f0c5a 0x3704059809b02e6 0x28aa07fc46904fa) (w 0x1dbc0d68a31047a 0x32417682fd0e36 0x3fc0c389a3052e 0x9f47a48f2b1b82)) (q (w 0x2ce0b984690166 0x223a07fc5451081 0x1e143ac457f8e12 0x11c1e08ec706da) (w 0x108420e84a90082 0x11c254462d8002 0x1d641c880631d8e 0x431687970f02)))) (q (q (q (w 0x234e063896e8c5b 0x6d41428f231d59 0x150c53488bb0952 0x199a48fc469020e) (w 0x1eb449249238db6 0x247c4d6c9151216 0x29a40d581b3036a 0x122424583fd19ba)) (q (w 0x20f2511c54508d2 0x28c637d86a91956 0x18545e0c5cf0b39 0x2f5e489891d0b02) (w 0x1084213816f1462 0x242c78d89009867 0x330e6198e2b1c52 0x30d25bec10116f9))) (q (q (w 0x8c0ee82671552 0xf843ea871f0052 0x2edc2a0862d0f2e 0x330c192814316fa) (w 0x248c5be4aa986b2 0xad42544923850a 0xd8c01181d90736 0x248c333871f0052)) (q (w 0x2ede2a084690f4e 0x1c7c014802303b1 0x33745544cc39c62 0x122424583fd09ba) (w 0x211c0b98a2308d2 0x224a554c1731446 0x378e448889d0f5a 0x379601381391cad))))) (q (q (q (q (w 0x137446989771d7d 0x378c4d68de5090e 0x2df40d581b3036a 0x12a40b9832314d2) (w 0x15145548469020e 0x246a4bbc53d0a86 0x26b60d581b50f5a 0x25dc4888b0314d2)) (q (w 0x1147634977893a 0x12a26f1c1b31607 0x1c4c08481b31606 0x25dc41747538ea6) (w 0xe6a581c09b0166 0x378c6618789036a 0x23941b6875b0efe 0xb3a3c4c3d907be))) (q (q (w 0x30d40ee883d02fe 0x1c6c3ce86670506 0x9c1ac81730e3e 0x201a167c6fd0d52) (w 0x277c51882cf018e 0x2c441c886a90dfa 0x2f5c41d83b908d2 0x11a425187891622)) (q (w 0xf7c013835902e6 0x2f8437942cf8992 0x5bc2da86270cc6 0x19ac5ab4789836a) (w 0xc1c366883d0b46 0x30d40eb817f055a 0x199c13d8283056a 0x1bf43c4879d1462)))) (q (q (q (w 0x1c6c38f83590186 0x23960138173015a 0x168a5ebc6fb0f11 0xad43108c351422) (w 0x199c29185810506 0x2f5c3ce8a3111fe 0x14ac24088e511fa 0x1c6c38f83590136)) (q (w 0x2b40598e450266 0x5cc23484a90212 0x13241678849004e 0x2cc04d83df097e) (w 0x38a41ad839a859f 0x38c42548f2b036a 0x1e3c0028101015e 0x152c3d987b50ea6))) (q (q (w 0x26c0b98469059e 0x308a167c0270166 0x144c2818015001e 0x30cc41d83df81c2) (w 0x2aa41ac82cf0832 0x2c0c04d80b312ee 0x13745188848859f 0x25dc23482cf090e)) (q (w 0x1c7a167c09b0166 0x2df467982bf0366 0x18043704523864a 0x98c1338e9315be) (w 0x391438a871b027a 0x1d4c3e785230212 0x15040b98469004e 0x1e3e0a1832516fa)))))))))) (q (q (q (q (q (w 0x1f3c60782670ecd 0x17f4469862f1c6a 0x395414181b3035a 0xc940b982bb057e) (w 0x199c351874e91cb 0xad479587d102ea 0x764131826704d6 0x391400f8025181e)) (q (w 0x1e3c24388e5027e 0x15041928b7d0286 0x25dc554817308d2 0x1d3c16788468e9f) (w 0xb3e04d80b312ee 0x1d3e34286331c1d 0x85a3e8c5811781 0x3844f2421781c2))) (q (q (w 0xc26070830892ef 0x28f24f2c0e1149d 0x38450e4a1181c2 0x3e070800e943b) (w 0x6200ac0e10029 0x384462401981c2 0x28c60708c56918b 0x30a251ec0e11909)) (q (w 0x3844c84a4f81c2 0x2aa60708db49323 0x315256fc0e11b59 0xa0c33340e181c2) (w 0x2f0635b82ce9607 0x5ba5ebc2831eb5 0x34a611c5fd1e42 0x38d2614ce31180a)))) (q (q (q (w 0x9c0b98c3382d2 0xd6c1a0877c98ab 0x6cc31684a9057e 0x1d4c3c58c550212) (w 0x14c40b980b308d2 0x9c5e0809b0a5a 0xd3c3e0866698af 0xe6c1ad89d0869f)) (q (w 0x12a418d834f0f16 0x1408080af16fa 0x1adc0b9846918ae 0x2f0429685330a62) (w 0x1a145e2434f8136 0x1a923e0c925122a 0x14cc3e08469069e 0x2dec04d852b1782))) (q (q (w 0xd3e5e0809b08d2 0x1a960b98c051865 0x13a46618c2307c1 0x2c2c35284890916) (w 0x14b41a781b51c62 0x26c2348bc10a62 0x24821a7c1730166 0x1d5c0cb46a59756)) (q (w 0x8940cb4b0b8e5e 0x2f061cd84a896f7 0x217443487ad10bd 0x3a4c3704bc582f2) (w 0x199c71a82b1181e 0x5d40d987d51246 0x3ce43998c290f2e 0x3b6c34d84f709e6))))) (q (w 0x13040b980b308d2 0x1a7c58147d58136 0x2c4405680d29247 0x5cc1f087810e66) (w 0x1d5c71d4b03804e 0x38d439782b311ea 0x5cc059846901a6 0x11eb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,936845489248256133),(24,8412544059460740776084),(26,125355601207437),(43,13825794191),(44,1035941177416278159),(60,7674750854955835465861),(71,66498963782544987180384389),(72,544755279439118144215819878532),(77,51682885673001),(81,5132024096773881398442093855252616),(89,47834460495913),(91,3210102791484442050579),(112,981897982156251301),(121,1139534415213011140),(124,7859209291242790887558),(127,69826169790551),(137,140204444541154),(146,2926684231913016685438607314915275274912171521814815801397169640922382354),(147,10404369016175280226331),(154,77380587539282838314983444),(156,2150158273491421285300415744196626),(158,34088081924117),(161,69825901289513),(166,37887460549781589250162963966414004372),(168,4501275802401721540631),(174,10470162529),(176,631419243840446821342454792354),(179,77380661434350473758449860),(183,60480052314153),(184,144296340689158281091032394228289358675972),(185,67),(186,218259904036963),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599102173188),(203,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(222,10847144907794660253702),(226,95668787273862),(227,99517144998038),(228,126455112851590),(229,126455515504774),(239,67627347927078),(242,122604069830694),(243,11073454133),(244,56630687637523),(247,1108003719927357575),(248,56629546958889),(255,29319919527919615060901909),(257,1806001728584532012),(261,163423802734133856290178482180),(263,2080959),(264,6510272543),(266,14647106643978392584196),(267,102266259734690),(270,28413151353713248478396437),(278,1153052362061512877),(280,1639370194458026028),(289,3355828239),(291,990909029768831124),(300,74357498236005667501834374),(306,17613731421257453758138504710075760644),(308,9335047906772287815708),(316,68726725247027),(326,1108009767241474203),(328,1153060607928901789),(339,76169189653278907144962212),(345,391858250309730311),(358,69825297096763),(359,4575242943025103151145),(360,15053110685878018875453),(361,262474118076930293647676858374),(362,67793183675683148521135471698295300134),(368,139646433157143),(369,12950091770787864870978),(375,563009333223710749),(385,4058770141607484596265),(388,1139514621251829917),(392,105014636109975),(394,1135011022027194523),(407,69825297080351),(411,1783483730783223852),(412,140204444491960),(413,110513268105349),(419,80273342496835),(423,1139465687145291817),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,454907547997511750),(437,11953868503918762827780),(438,11953940561512800755716),(439,11953940565911115702276),(449,954875284611965060),(450,1026932878649892996),(451,1026937276964839556),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504854511622),(469,122060220784775),(471,963883583378350214),(472,1035941177416278150),(473,1035945575865442438),(484,1153061709118496958),(487,52230829244447),(495,1139534415615606814),(496,15053020595190753755202),(498,923326993851793540),(500,90713736257586),(501,932334193106534532),(503,279256165802909733),(504,986377388634980484),(505,119860593524899),(569,2150158273189152981948456065581074),(600,3394583752918373408805),(602,122060220711062),(605,1013428127551529110),(619,140752589643931),(621,9408852908469007302810),(637,2150173130585465956269840052797468),(638,110016861721360227189096492),(657,2576101254568499199988907844485124),(658,1135030266232471708),(659,76170591758968490734878868),(660,88859811269304740122779671),(703,1157564204535513140),(705,15436906723),(732,1076488417469587590),(733,6912925703),(734,212945636320730510279267368964),(735,15033172031),(736,936835043887792261),(739,1071984270166769830),(741,140204444524728),(744,136904701681848),(750,140754200355017),(751,1121531562649125033),(764,414377899861377029),(769,454910297179234340),(770,53332018634781),(771,12819161141),(772,119989023840511190087385094),(776,1639370194458083372),(777,1639378441399271468),(786,1135037413527748780),(790,1182075624255299484123335678538351556589592583),(791,1648378493358686254),(792,1648386740299874350),(799,13429788187545255379012),(805,486445391383273513),(840,125906229469331),(850,16912310364),(851,14905536733288342437946),(857,9076816018191502762162),(858,1144052860663316666),(872,69827377856572),(883,4685968447312394502206),(889,1153061708313116862),(890,126450683011095),(903,1751936540138848260),(904,16912449599),(905,1769950938648330244),(906,1787965337157812228),(907,10133946406),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,414377899123326996),(915,3252489),(917,3219733),(918,3252501),(920,3318037),(921,3350805),(922,3186967),(924,3252503),(926,1134989028035821620),(927,3350807),(928,47834259308563),(929,3219739),(930,11510708184479510271538027927847727884066741460998),(931,3350811),(935,1148557008704381150),(937,7971234588540125692578687956959236),(938,3252517),(939,3285285),(941,3350821),(943,3252519),(944,3285287),(946,3350823),(947,1769972931565568044),(948,14352044320389790793794),(949,1783483730447679532),(950,14499618272979467206722),(951,1819512527466643500),(952,1842030525603495980),(953,1176501089039917271056484411686916),(956,3350833),(957,140203236565190),(958,98531217785703672605704233),(960,2150183033198643116711202311913476),(961,441404996392206386),(962,3318085),(964,9445881505696973373481),(966,3252551),(967,2576113636386817552056454067068949),(968,3318087),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(972,14610298737421724516418),(973,756685010740740136),(974,224307217989731),(975,140204712976574),(976,262472305868950137102397882384),(979,222108194734179),(982,140203236565158),(983,3318109),(987,3318111),(988,80273342496875),(990,391853304319385607),(991,15053110685878018850874),(992,1139532759972012134),(993,1026900988382969956),(994,900800198816596040),(1000,129757876101316),(1001,954843394345042004),(1002,172884213733458866731576681698484593958933),(1004,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,1035908187637710950),(1008,1008886589873487968),(1009,810728206269186100),(1010,657604719426961424),(1013,1153060607526346952),(1016,486444288650321940),(1023,170158797759889578950296147656106563698729),(1031,9445881511201579065520),(1032,69218862368708617372147772),(1040,766327098367993757868837924872826517656384408404327890960),(1044,9076870067985376272585),(1048,990909029500035205),(1049,80273342496798),(1057,79327934937812714005050131038843789684041601314365444),(1063,1062977070777794597),(1065,486444289657053225),(1073,454889953395015685),(1079,454900949786730532),(1087,454889953395122181),(1091,454900949786730537),(1099,37936372719621),(1103,9445804952206936891567),(1104,127008694149255),(1105,1040449725517054102),(1106,138548934582325),(1108,2150098844208105591415719610859524),(1110,2150098844208105591415721020260358),(1112,1117012568181407864),(1113,125909182521477),(1115,9408979023552627589310),(1116,47832916967455),(1117,5838880799),(1118,1116972980930379896),(1120,9445804950009323200717),(1122,1148541615004549255),(1129,262471398990104467994314973190),(1138,21103563469147651811405006923559510034),(1146,2089335803481251837495241175351300),(1153,1139548159779184797),(1158,454917444139106381),(1163,9335065910730000933012),(1167,144295509982560145972425443277730352455686),(1169,68726054076475),(1171,441403896880578610),(1175,463922444504809545),(1176,463924093772251215),(1177,69827377741886),(1178,69827377741855),(1179,51682885672982),(1180,563009333223923780),(1181,69825297276990),(1182,1148536116574019782),(1183,56629546762262),(1184,463922444504735766),(1185,69827377766431),(1186,69824827269151),(1187,1153061708313116883),(1188,9408969982265559056532),(1189,1013430876867518665),(1190,8254898198),(1191,8523595798),(1192,51682885394454),(1193,1121512867863625780),(1194,1153060607123431581),(1195,9445872506202152935572),(1196,4161183766),(1197,47832916992031),(1198,1153061709319864540),(1199,50583374045204),(1200,1148539965200285846),(1201,69827377725500),(1202,47834460635167),(1203,69824827531295),(1204,959382182840926341),(1205,959382182841196677),(1206,1148557009912430812),(1207,2150165700526935801809428260470790),(1208,1153060609405583580),(1209,60480052568134),(1210,120960574963893),(1211,1153045213625245893),(1212,77379369779402714337017896),(1213,110513268007060),(1214,1153045214564942025),(1215,1153061709319733436),(1216,572025878461669447),(1217,1139538264443338948),(1218,8707894651363880632489),(1219,74357498236005668642955430),(1220,1040449725517078678),(1221,572017632124526614),(1222,1013427028241260745),(1223,1153061709319864508),(1224,1031448024156020871),(1225,8523825246),(1226,9408852905719019782279),(1227,1148557008301686972),(1228,140754200109240),(1229,81919253839900),(1230,1112492474403037332),(1231,25994340321632332130861060),(1232,140752589652169),(1233,3557064724),(1234,136905774579798),(1235,1153060608197492924),(1236,1143996227424780340),(1237,262470492037476332793191841836),(1238,9408974510600371904551),(1239,140754200223928),(1240,846777897163399315),(1241,136905708085417),(1242,7933005284632488460420),(1243,136904768676024),(1244,120960709206164),(1245,69825297309766),(1246,4026966036),(1247,9445872513898734067869),(1248,1139527817807241364),(1249,572025878662783005),(1250,70126110207819738898301060),(1251,1153060606586618013),(1252,959379434061930643),(1253,1044936279962443912),(1254,1153060607593250925),(1255,47834460618772),(1256,11510708184479510129546303910325294441523952697394),(1257,9445872507302470000848),(1258,1139534415481462938),(1259,9445872500154973159629),(1260,46733808001044),(1261,140754603155640),(1262,9933226007),(1263,9445872513899069612189),(1264,9445804950007913750725),(1265,4026925087),(1266,851279847053607069),(1267,9224371956933029240979),(1268,8523538463),(1269,8523235366),(1270,118207634505758),(1271,83021986971678),(1272,1040445326731427912),(1273,9076816019291618558130),(1274,959379434061930644),(1275,69827377725493),(1276,117658213949526),(1277,14362001437),(1278,14362574934),(1279,110510986133649),(1280,14362091606),(1281,454896551270432809),(1282,110513267908741),(1283,14227767359),(1284,8560320698775009566884),(1285,45633759518740),(1286,13540387581146570522690),(1287,274854729019115366590001463342),(1288,77380550686333686760734924),(1289,262470492037476332793527484460),(1290,572013784035156009),(1291,9445881522749001547998),(1292,262468981064678267941168398340),(1293,477438192128532521),(1294,1139514621721690274),(1295,310770916827136005),(1296,4026966052),(1297,247616723055408213503148023828),(1298,68726255132717),(1299,572010484829143110),(1300,60480052248614),(1301,4161183782),(1302,463926291520200745),(1303,486444291267928132),(1304,68916815457832183499653268),(1305,495452590168531017),(1306,69827377856604),(1307,8523259942),(1308,9335160511064878760114),(1309,12839492374438441771036),(1310,64382089111547529435299997),(1311,101716705206406),(1312,1148555905367113890),(1313,454914145604223049),(1314,9076816018191838306482),(1315,563017029805252677),(1316,81919790981188),(1317,563009333223923732),(1318,563009333827764284),(1319,65894390187793823386845316),(1320,68725651431484),(1321,563000536661000252),(1322,68725651497020),(1323,12819218605),(1324,756674562896945192),(1325,9445854490153905987752),(1326,8117414155483744444549),(1327,9335097462319832473764),(1328,69825297104947),(1329,69825297104934),(1330,810701265616691252),(1331,117656267702335),(1332,5838782495),(1333,70126147164355522254413862),(1334,9445881522749001547966),(1335,17046683745),(1336,3557081110),(1337,954832946501247060),(1338,47833453740054),(1339,8560320698775009263749),(1340,47833453846550),(1341,68727664902197),(1342,68725651243059),(1343,563000534983155732),(1344,9371909852130196578344),(1345,12080021533),(1346,98966516277300),(1347,16912449633),(1348,936828446616682629),(1349,11275083816),(1350,13422567496),(1351,1144030859222229030),(1352,139104933036264),(1353,136902687924372),(1354,114360551874702),(1355,138546787311639),(1356,46732801359901),(1357,3557081119),(1358,69827176357919),(1359,67626274054214),(1360,69827377766487),(1361,8523849822),(1362,14227873876),(1363,1108007568553975958),(1364,77380587633858430155210914),(1365,136905708339381),(1366,12080390196),(1367,116558702321748),(1368,139648446742625),(1369,1153045214564843613),(1370,117112082899092),(1371,120960573808661),(1372,9371959420870940672028),(1373,1013430876867518663),(1374,118211795779732),(1375,123151745474583),(1376,15033171997),(1377,15033663584),(1378,123151745196070),(1379,59380406312996),(1380,7859213796492960931987),(1381,562997787881611284),(1382,1153052362061488304),(1383,1819524075560099884),(1384,562996688168656916),(1385,1013420430366113928),(1386,1121531562716569784),(1387,1121523316177813670),(1388,9076811512392852299974),(1389,1108009218089869510),(1390,454910296507842580),(1391,76473265944715673285705885),(1392,60480052568102),(1393,314470321470415540720478142508),(1394,56630419439654),(1395,12349399175),(1396,101167217918085),(1397,69827377684511),(1398,1153060607928934601),(1399,1153060609605869629),(1400,140752589553759),(1401,69827377872990),(1402,140752589668559),(1403,140752589611215),(1404,1153045213625295005),(1405,1153045214564933789),(1406,1153045214363574429),(1407,1121524414547656776),(1408,9076870067985174544455),(1409,1182079708474470032750469733417023291980480533),(1410,144296839210555928168030771995941166981159),(1411,846777897163456669),(1412,633901771609009859601386586180),(1413,10219946605388084060164),(1414,140754200363223),(1415,1153060609606852796),(1416,463918595878494230),(1417,9076843046387410083975),(1418,117112082825397),(1419,1022420481855627428),(1420,1022418282630906004),(1421,8781690634858913120422),(1422,118211795779765),(1423,1153060607928934588),(1424,9408911461862038323366),(1425,1013430327111630998),(1426,1148541614467629206),(1427,495452589698654246),(1428,1135011021691650204),(1429,563009332753956893),(1430,1148541614467727510),(1431,14362534021),(1432,1013406682913538184),(1433,56631627399206),(1434,463926292795432998),(1435,1139540462862303355),(1436,1040455222471213192),(1437,1108009767241400443),(1438,1139534415078768788),(1439,562996688168853533),(1440,9076870068535266418886),(1441,959382179284066437),(1442,135803981725829),(1443,69827377872958),(1444,1040455222470705287),(1445,77380661402821425928437922),(1446,1135033560404377661),(1447,9298185943824139460677),(1448,572025877991768095),(1449,136904298799288),(1450,8486403092793753395252),(1451,9445881522749001416890),(1452,119989355976491107170304004),(1453,9371972920119111884869),(1454,5838905375),(1455,7859141737249454235781),(1456,1153045214564942031),(1457,140202833838287),(1458,7859263343234412232836),(1459,8117526758669507674244),(1460,9445872506201682968733),(1461,990909030103941189),(1462,8523595835),(1463,56826302738913760392159300),(1464,382843355748802580),(1465,68725584339004),(1466,69825498669118),(1467,1130538760830238870),(1468,60480052568105),(1469,10773389486384832880644),(1470,5838979091),(1471,53332421550148),(1472,9445881522747390746814),(1473,463926292795433001),(1474,77078171589914098054824056),(1475,5570543638),(1476,4501496501875354673202),(1477,68727664844845),(1478,1153060607593251003),(1479,74356870952089782995337278),(1480,56631426072617),(1481,56631627399209),(1482,14362001471),(1483,990910129817165981),(1484,1139527817807437981),(1485,9445872513899875115196),(1486,1148536116574019785),(1487,1139527817807634633),(1488,8523227183),(1489,27490542338055),(1490,1144034165945630846),(1491,8302034746641488691220),(1492,16912310332),(1493,8389484636),(1494,8389361723),(1495,68725651234845),(1496,9408965508355497582782),(1497,69827176046639),(1498,6174711875),(1499,306087041421726674669565274417501541043129540982153222),(1500,37480722203628425615786028),(1501,90712461066248),(1502,486444287844851717),(1503,1040453574143418569),(1504,807167736432570919158875865094),(1505,1148557009711120606),(1506,89618654216292),(1507,7181475876),(1508,1148557008100319422),(1509,990909025943101573),(1510,3288719382),(1511,27491079413798),(1512,68725651152941),(1513,68726255427661),(1514,56631425687559),(1515,53881573171238),(1516,59380540940324),(1517,463924644064911433),(1518,56628137549862),(1519,1639378441399312433),(1520,12818202662),(1521,9445881511203122577584),(1522,59380540940356),(1523,55531578957860),(1524,77380587498732848476881044),(1525,37480722140567033904218156),(1526,8523702366),(1527,17115859191956264768328787596886982660),(1528,490936345016475718),(1529,1148544913740849353),(1530,56631627014151),(1531,8560194582591139094664),(1532,563005483322286121),(1533,4501446957881608257557),(1534,4501496501875354517541),(1535,37782953708079925550268453),(1536,108312969494662),(1537,4612140933121606918180),(1538,22542538678277),(1539,1026940575633997924),(1540,1148555359436914878),(1541,1040449725718405270),(1542,118207567093831),(1543,26391030702085),(1544,55531042119757),(1545,9408947493956987895931),(1546,1783486482179801134),(1547,4612140932571918204965),(1548,7181475908),(1549,69826370846779),(1550,1139532216054038556),(1551,9445881522749001441487),(1552,140204712566957),(1554,8154420226473410658320),(1555,140204712886460),(1556,83419091521087961678708757),(1557,68725181653069),(1558,269902968788186869195566759980),(1559,269902968788186869195566759997),(1560,1837529677708247086),(1562,1819512527466668073),(1563,981902380337037398),(1564,9408879931166014644374),(1565,9408947493957323702462),(1566,77078171553884201188122744),(1567,2576128491365168170659189658861612),(1568,1393940871249035713170429693314288212014104604),(1569,1139540462862303419),(1570,56631627472937),(1571,122060219670551),(1572,8560329699926614810760),(1573,1117012568382709880),(1574,8412674679794329354372),(1575,1026937826452086931),(1576,1153060608197230779),(1577,1144052852139499615),(1578,3578979127262653333510),(1580,122408425186410819356295234),(1581,1139536614907093149),(1582,15301640255),(1583,140204444549335),(1584,70126220825214540153864254),(1585,77078245480477032680317118),(1586,3800484194979173351462),(1587,1130504673687797908),(1588,9076798001593969074199),(1589,609136625549340423124380074134),(1590,851249055224471620),(1591,55617265986633109827395657),(1592,66498779337645340180627590),(1593,968391031363379333),(1594,5132058759699407531524040141357188),(1595,1044949476249747589),(1596,70126110207823587592184006),(1597,56628070391844),(1598,8523395679379461947524),(1599,9408974512256620175567),(1600,8117490733720443977873),(1601,1153061709319676109),(1603,17114800360),(1604,77078245480485829779865774),(1605,563005485335814217),(1606,3355697174),(1607,12027664488512367419431),(1608,6912622639),(1609,56628204453895),(1610,16643981341),(1611,56631426162767),(1612,1765480330611507246),(1613,130300517253180),(1614,140202431144134),(1615,88255311515560969450618884),(1616,9408947490108965724358),(1617,846776247694729373),(1618,1153045214564835529),(1619,1139548160517742812),(1620,1139534415078654100),(1621,1153060609606852828),(1622,454910296508121096),(1623,1044961021390258340),(1624,130298906689604),(1625,139104933036216),(1626,7785431311700773118084),(1627,9187514494832574906515),(1628,810699615812362292),(1629,1049447026616762533),(1630,12349243527),(1631,70126147029240945290018964),(1632,247610980104290664207699984388),(1633,123615875099849319499743238),(1634,463922444504735782),(1635,1044961022799421613),(1636,756691059061342248),(1637,1062977070912282788),(1638,10219973647878851231810),(1639,685850821877394178768682688578),(1640,37480722203628425615786021),(1641,120960709206212),(1642,454917444139032612),(1643,1031445275242807497),(1644,454914145604149268),(1645,140752589668553),(1646,52232909922324),(1647,120960574963845),(1648,7268863942938726662278),(1649,67076786634805),(1650,1148541614937571473),(1651,1139534415682830481),(1652,74357719601440902302261449),(1653,9408884439714182586569),(1654,1031427680908943508),(1655,1153061709118496990),(1656,10884056418588134064165),(1658,10773132750418941878293),(1659,9445881514501254799550),(1660,1153061707440578750),(1661,70126147096801536703266948),(1662,905324691513852052),(1663,1031441426750709908),(1664,9335178530960543547549),(1665,1108003719927685270),(1666,17114800329),(1667,936841640957542536),(1668,1148544913002610895),(1669,118209647952019),(1670,17181909223),(1671,8523825262),(1672,1013427027905642644),(1673,1108007568553951367),(1674,122608030015634),(1675,10067542025),(1676,136904768757975),(1677,1108003719927611527),(1678,1139538264443338916),(1679,454910297112125460),(1680,8523235350),(1681,8523259926),(1682,29140413816852),(1683,3557007380),(1684,139102516822173),(1685,139102651064477),(1686,138003609215111),(1687,1153060607929073821),(1688,8449437547608159887508),(1689,1031445275242733716),(1690,1031445275242733749),(1691,9445881507354093740240),(1692,120960574455955),(1693,123709488226439),(1694,125908377215123),(1695,1044962122512498852),(1696,9932300297),(1697,8523317296),(1698,8781695141207319584934),(1699,140754200477877),(1700,1108007568822427783),(1701,68726725247029),(1702,68723033915428),(1703,127008023060627),(1704,14647102120587555913734),(1705,120960709206173),(1706,923334691171475592),(1707,76776124413268102300336224),(1708,1148557008569802909),(1709,9150634525732254580777),(1710,8560329696078257004680),(1711,7933032307332180639879),(1712,563003285440184388),(1713,120960709206197),(1714,1031445275377049801),(1715,1108007568822427798),(1716,1062977070777917636),(1717,1044958822098567304),(1718,1062975421309026341),(1719,110513267851399),(1720,12348219413),(1721,55531914371117),(1722,140204712960220),(1723,1648386740299874343),(1724,140204713124024),(1725,140204444663992),(1726,22542404427784),(1727,1139534415078768836),(1728,1148557009039925468),(1729,959367887847833764),(1730,1144037465621381325),(1731,123709823778911),(1732,70126110207819738898407560),(1733,110513268007062),(1734,55617265986633110162939977),(1735,51682885287958),(1736,981901280825409620),(1737,99515802632276),(1738,2150190453584290749503065928286212),(1739,69827377766453),(1740,8449455565305607004329),(1741,47834460635158),(1742,9408911461862038323398),(1743,589329584920792348176835461254),(1744,15053034108739421585474),(1745,1148545463832068262),(1746,314468809833471633322033012780),(1747,584377824689863841435209760933),(1748,71335183677961894706446504),(1749,1179745),(1751,15089819494550180372486),(1752,563003285440069692),(1753,51682885484566),(1755,563017029805056045),(1756,418881499220639797),(1757,9335088447423123341340),(1758,563000534983090213),(1759,563000534513369133),(1760,47834259144711),(1761,69825498636310),(1762,3006791),(1763,1013406682913554568),(1764,1139547610023649464),(1765,1139534415213011125),(1766,950360688592978068),(1767,1031442526463664276),(1768,1121523864859746468),(1769,140754200223925),(1770,1067469673342738564),(1771,9261373532570748764310),(1772,631423777755100336306609701014),(1773,136904768676021),(1774,55528894308372),(1775,572025879535558743),(1776,563003285574426644),(1779,311994441502525245713119985710),(1780,4990047236500344315685013342699654),(1781,1153060607592603709),(1782,75319298277412),(1784,110512261218452),(1785,140752589652175),(1786,1044945627622998087),(1787,1153061707440685271),(1788,954875284611965093),(1789,9445872504003465158832),(1790,140752589668497),(1791,1139534415213011092),(1792,140752589652173),(1793,140754468741325),(1794,1013427028240867476),(1795,123314344747336099095494722),(1796,3800484168587807080484),(1797,56631627259945),(1798,454892702778163205),(1799,9408979023553500029150),(1800,56628204609558),(1801,1153060607526084765),(1802,114903864623112),(1803,995412079304810661),(1804,144296507045528899218114112860379381407750),(1805,1049450876786745509),(1806,495452590436966473),(1807,495452590638293065),(1808,544757998046121431976292982854),(1809,1153060607593193645),(1810,1153061707440644241),(1811,1144032512986611838),(1812,2555846082366163931527589801771038),(1814,68726724984891),(1816,5838782483),(1817,563017029335531597),(1818,19949194611137382822494212),(1819,99517144940692),(1820,391859902127611912),(1822,14315123789751604518916),(1823,118209849499795),(1824,139652338819167),(1825,981897982155816976),(1826,26296571781038489540403204),(1828,9408852905719624155286),(1829,1153045214564819101),(1830,68727664771117),(1831,10256777048638680711186),(1832,122060220211335),(1833,1040455223679312073),(1834,69826370846742),(1835,252563344724350999821138575364),(1836,2576128491667288936085707345477676),(1837,139104932921559),(1838,1116979029250982008),(1839,83019436843090),(1840,252559716987521837668862312452),(1841,12876304794493026664514),(1842,262463237744553761983627837444),(1843,1652857348336697348),(1844,8412679160296561352741),(1845,247607956756593339174915981316),(1846,17614218278324869805420976600061706248),(1847,1008926177124515936),(1848,9445872507302469804233),(1849,262470492037476332790507159556),(1851,436896997912944708),(1852,60480052051990),(1853,69825901010991),(1854,454892702778335252),(1855,122060220301447),(1856,549710364806472495737670254724),(1857,2028404386586195586886435954900998),(1858,2576175536713549185944262510354485),(1859,32644723754748930249170997),(1860,572004986935435337),(1862,454896551270432813),(1863,19949194611138482535448580),(1864,119687567288493311217205314),(1865,1648378493358686257),(1866,130307229204685),(1867,17614096571487847391846150224063021060),(1869,120960574890117),(1870,68723436593188),(1872,4161232934),(1873,9999654948),(1875,117110606332085),(1876,9076870068535266394247),(1877,68726725238869),(1878,2150187984958800258232302042628102),(1879,77380587539282837308948508),(1880,1000293637481139055464473378866),(1881,12349235336),(1882,56629010014249),(1883,2150158273491163044391430826115076),(1884,21104030036374498170841165133007650847),(1886,69821538754582),(1888,56628070391816),(1890,68723033800724),(1891,88255274414892394825711620),(1892,69825901150249),(1893,51682885648403),(1894,144295676136059616366715790664555431067656),(1895,8389484597),(1896,29139474292756),(1897,572024229798355023),(1898,212949263467218831024366600196),(1899,563017029469773901),(1900,1842030525804879918),(1901,1010197460063806521014512951362),(1902,68725584339012),(1903,7342533810797765787782),(1904,2150175606465360032561456914800686),(1905,1044949476249747601),(1906,309517956776590750106926620691),(1907,2535563670948496279326199804018734),(1908,3800484189480675614761),(1909,8389042196),(1910,563005484866117705),(1911,1643872141999194156),(1912,262463237744567271133242507268),(1913,55528357437448),(1914,454917444138770437),(1915,463926292795170823),(1916,8523726907),(1917,15089936610131060293671),(1918,1013431976714641553),(1919,2150098843603384418182525842767876),(1920,55528894341140),(1921,68726725271643),(1922,68726724976693),(1923,1153061708313116735),(1924,14647012043646870560774),(1926,46857761528237877659098425386554589202),(1927,15089756444154457636868),(1928,139103322210505),(1929,1008859099398070357),(1930,9298064316948259307644),(1931,9408979009256022065180),(1932,8389492795),(1936,17115838902115696076656199540685291526),(1937,144294679154210597108698960016868626284550),(1938,9740317759665520820228),(1941,7181320242),(1942,1148541614802141214),(1943,1148544912062988454),(1944,16912310325),(1946,8275485589386824681509549414883394),(1947,29140078370836),(1948,119688268305299409180672066),(1949,1010197459362776192571587182654),(1950,1139536613296603300),(1951,2951807851952473432101),(1952,2028451434957481487536541967368196),(1953,119687567112827084340535332),(1956,46732801286149),(1960,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751606,get4 s2751606 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751606 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x330c3c681b5176d 0x4e47908eac976f 0x2cc04d84690c5a 0x3c3f14c2382e6) (w 0x1e5c3168bb69867 0x2cc2348edb1e72 0x26c2a0853b02e6 0x23d25dbc4f30d36)) (q (w 0x6cc62a41e983d2 0x1b1a47acb7d057e 0xee417b81dd16f6 0x1e044d58755186a) (w 0x14b42988e910f2e 0xcfc36343b9975a 0x23d419083b907fe 0x9c0b48e450952))) (q (q (w 0x11a42758d610d4a 0xd3c0b980b30136 0xacc58580d28773 0x99c1e74b0b800a) (w 0x16b43d343cf8ffe 0x30d40cb866703ae 0xf3c17482f70d76 0x3ce471487970eaa)) (q (w 0x3a3c05784a90842 0x5cc05984691c6a 0x13cc04d84c10772 0x4f415b81d6879f) (w 0x12a43a88c3516f6 0x3704210870f0e36 0x1b1c3d9865f0a96 0xbe43a98b730d86)))) (q (q (q (w 0x3340ad84f7175e 0x2cc04d8469018e 0x152a3ffc3b902e6 0x1dac3da81750f06) (w 0x2bc71881ad0406 0x12a42108b0b1c6a 0x38a23c1c1731c8a 0xbdc5b986c707fe)) (q (w 0x7a45d683b90f06 0x9c72284a90842 0x5cc3ff80b3090e 0x82a3c1c09b08d2) (w 0x1e0c1918a6916fa 0x2cc2348487004e 0x38a2105c7ff02e6 0x6cc2548a690842))) (q (q (w 0x2cc23483cf1c8a 0x13043ff83b902e6 0xf3e10584f30136 0x1aec3b581750ccd) (w 0x5d615a882105d2 0x310421085430952 0x98c133826b036a 0x13cc1e78c0f180a)) (q (w 0x26c23487ff0416 0x242105c3b902e6 0x68c0d28e4b19ca 0xb941568703103e) (w 0x2ea413d84dd09ee 0x242c48089251756 0x11a410588951e56 0xd3c04d852b0166))))) (q (q (q (q (w 0x1f52048c3b90186 0x50c37084870bfa 0x150434d83250f1e 0x2cc04d84690122) (w 0x82e033816c8123 0x82a1dcc3210edd 0x3d043a98e390e96 0x404059862d1596)) (q (w 0x2edc71484210952 0x288c6f08cdd0916 0x5cc048848909e6 0x5d2105c4690136) (w 0x764131826704d6 0x82c014802303ba 0x108421384a902de 0x33742458bb71c52))) (q (q (w 0x12242798acb1bc2 0x26c0488a2308d2 0x244511884102e6 0xb3a048c09b02e6) (w 0x27420bac09102d2 0x14cc3c08c23015e 0x391447a831b0952 0x24840b98175004e)) (q (w 0x14c42348489090e 0xd3c167809b0a5a 0x3672105c0910166 0xd6c46b85d30c66) (w 0x246c1c485810416 0x9c72281e90952 0x2cc2348489090e 0x14cc496891102e6)))) (q (q (q (w 0x2441a7809b059e 0x26b448841e982ea 0x330a1e7c92d0417 0xf3c614848b0c5a) (w 0x7a42748e070e66 0x14c4299852d02ea 0xd3c0488921059e 0x5cc059809b08d2)) (q (w 0x76c02084a88123 0x26ac5828e0882eb 0x3a3c25484211d5a 0x1a7c2c6860f0566) (w 0x26c5b986c30d8e 0x290c5e981730166 0x244234848706d2 0x199c0578e3483d3))) (q (q (w 0x3c0c2c685870566 0x76a167c1730992 0x1dc400281b11e4a 0x30d417b80d31086) (w 0xda40f487270e5a 0xf843cb8a43175a 0x13ac6b08de11d22 0x26c23485310a5a)) (q (w 0x2445e981730166 0x57c03581da8363 0x1e5c7148727186a 0x10847568b050f32) (w 0x5cc00280ad0952 0x10840d7817480d7 0x1cc43b48719186a 0x5cc0698e350e52)))))) (q (q (q (q (q (w 0x1a6c5c48a3482eb 0xb3c0ba80af00d6 0x2eb40f4836905ee 0x11a44af8a43090e) (w 0x2445e980b30136 0x3c6461a406b8362 0xacc254858d0efa 0x1e3438a81051dee)) (q (w 0x4163cc87971c52 0x36944d5832b1c51 0x3ab41b08bf9035f 0x12a40d681b50842) (w 0x140808e3116fa 0x2445e9817308d2 0x6c604d84c109d6 0x11a40d788b90249))) (q (q (w 0x2445e981730136 0x7a60d681d6824b 0x248c132c2651e85 0x5cc38a85870c1e) (w 0x5cc38a8264859f 0x196c18086c484cb 0xb3c177859104ca 0x33417c8c170566)) (q (w 0x290c243806b018e 0x1ae04884690912 0xb3e2c682b3059d 0x1b0417482f704c9) (w 0x99615985910cb6 0x109c0d683210495 0x3ce43b58c350852 0x412177c7150e36)))) (q (q (q (w 0x42429184a90842 0x60c2c5892305de 0xda41b082cf04ca 0x2445e9817308d2) (w 0x6c404d84c109d6 0x3c343b3410580d6 0xadc0b6874b0e86 0x9ac09284210952)) (q (w 0x22ec43f8c0504c6 0xacc331857d1c6a 0x13ac0b980b30b26 0x6c427b809b0982) (w 0x1ae423481050916 0x1ac35e80910c1e 0x2ffc1418174824b 0x2cc3078125004a))) (q (q (w 0x13dc04d84c117a6 0x414245806b0362 0x5d2092c09108d2 0x29345de82e905ee) (w 0x6c4082848b024a 0x11a403584c109ee 0x2445e980b30136 0x240422f8ba680d7)) (q (w 0xd8424284eb11a2 0x11a40358c191756 0x1ae048809b0a56 0x140808bef1781) (w 0x1df411e876e820b 0x12a414182bf0306 0x37040d982b31dee 0x1e3408287150212))))) (q (q (q (q (w 0x14c42968e910f2e 0x496469848a820b 0x3bdc4868ef517dd 0x5cc234857d188a) (w 0xd9c08241758122 0x11a4521848706d2 0x158404881730136 0x56c40c41058136)) (q (w 0x99637e85728363 0x38a475681b314d1 0x290c082817302ea 0x244234848706ce) (w 0x1f62167c09b0842 0x14f442342ef8032 0x1ac04d82cf0603 0xd3c54b84a8869f))) (q (q (w 0x1ed21a7c06b08d2 0x152c190831b0406 0x198c72288bb0576 0x24340c481830916) (w 0x11a43ca8be706ce 0x1ac04881730166 0x80e04d84c1020a 0x1c521e7c543108d)) (q (w 0x2df40d986631dea 0x1e641918a691176 0xf3c10184f5108e 0x5cc04d834f0982) (w 0x12a21a7c06b0122 0x41423482cf157e 0x10a429e883a8853 0x3192214c1050136)))) (q (q (q (w 0x2de40da86271e0e 0x1d3c41f45918a56 0x212429586fd0b22 0x10a4048834f0136) (w 0x14f416784a88853 0x26c2348429020e 0x25bc48f848a859f 0x80c5be81b309ea)) (q (w 0x11a42a1832314d2 0x26c16784c102e6 0x20fc3428b568407 0x10a637e8997060e) (w 0x80c082883b1092 0xb3c26e84c102ea 0x20bc04d852b069e 0x148a0bac0b30406))) (q (q (w 0x5cc1b483671d6e 0x26c2a0853b0122 0x80e0ba832516fa 0x1e54722802517cd) (w 0x121c24588e5027e 0xc940a18b7d0406 0x4140ba853b0a82 0x5cc059809b08d2)) (q (w 0x1f02059c06b0122 0x24404d852b16f2 0x1ac05989210bfa 0x1ae04d80b301fe) (w 0xef2048c27d1b81 0x36ba04dc421083a 0x17cc6b540b38122 0x179c65f40ff810a))))))) (q (q (q (q (q (q (w 0x546194105833e 0x152a101c01902eb 0x1e6a167c3d707b2 0x2d5a1a7c00f0032) (w 0x2ca1ecc66f050e 0x17cc5fb40b388d2 0x183c36345238102 0x2c0c33386a70b23)) (q (w 0xcfc0de85ad0ede 0x2df471883210636 0x1d7c0698005050a 0x14c474887970e5a) (w 0x18b60b480270a5a 0xd6c3fd85231199 0x64a291c35906ce 0xa5c6df87550b1a))) (q (q (w 0x1b0c1ff865f1d22 0x12a235dc2f50d8e 0x2cc316ce450c5a 0x1b1c19f894c8d8b) (w 0x226c72287279dae 0x121c1ff8027176a 0x352c423474388d2 0x5a431647438e86)) (q (w 0x25323a7c0270c5b 0x1b1c0b4833f1c8a 0x22043a783ff1dae 0x9c5da828f0582) (w 0x1b123a7c469090e 0x14b429883e102d2 0x121c5da895f004e 0x1d0a362c06b08d2)))) (q (q (q (w 0x20b23a1c3ff02d2 0x1e0e29a875380d6 0x9c5da806b0c59 0xa3c4af8469090e) (w 0x121c1ff87268c5b 0x17b465f472788d2 0x1e3e48888d7033e 0xd6c71b80fb0e4e)) (q (w 0x257c061862d06ce 0x1e0c234848706b2 0x1e0e32f82968c5b 0x18b441786bb108d) (w 0x9c5da853500d6 0x18b64af8469090e 0x1d3a35dce450e4d 0x1b12393c95f00d6))) (q (q (w 0x121c29a87270e86 0x18b6316895f08d2 0x56c3998b7d01a5 0x1b1671483e10646) (w 0x12a407d8e370ea5 0x11a406184210a86 0xc8415f472792be 0x38d4394804b0e32)) (q (w 0x1dc43ce473381a6 0x199c19085870b5a 0x1ccc0578b7d1c62 0x393417c8e450952) (w 0x1b142648f0316e6 0x18b45d687270b0f 0x121c013828f02e6 0x12a2362c95f08d2))))) (q (q (q (q (w 0x41c5348b7d1e1e 0x1c9e71483e10646 0x18b436283cf0602 0x11a4243802702e6) (w 0xbe435d430192be 0x121c1ff80270d8e 0x5cc3c783cf88d2 0xd9c1ac80c3051e)) (q (w 0x1aee234848706b6 0x5cc35d83cf1101 0x257c0358301051e 0x5cc1e786c48603) (w 0x34fa35dc95f051e 0xb0444046c58baa 0xc0603583010d76 0xbbe007801505dd))) (q (q (w 0x36fc14b858d1d05 0x24413e8d4b05ea 0x11a424384890192 0x161c2a1882e8d77) (w 0x5cc316806b0d76 0x11a42448487004e 0xf3a2c3c301175a 0x5cc2c383ff1a96)) (q (w 0xf3e23484870912 0xa5c741821b0689 0x199c0dc87a68b0f 0xb9c17886a70ed6) (w 0x161416a82b70b0e 0x12a407d8df1169e 0x11a43938421084e 0x1c6c38a806b1102)))) (q (q (q (w 0x1eec13e88bb059e 0x1d0e2d681bc85ab 0x128c15d82bd0642 0xadc31885b68e9f) (w 0x1dba2dbc27d0b0e 0x16dc3c7c2e705e2 0x2d3c2c287a71922 0x1d3c25480fb1be2)) (q (w 0xb541ed84c90cce 0x9f43eb871b0ec6 0x226c06480b30122 0x18b403583cf1102) (w 0x121c01380c302e6 0xb5623483010912 0x1692180c7830d85 0x3ac21e7c5e70c2a))) (q (q (w 0x2df4254874f0636 0x34c7228005015e 0x1ac0b483db82e6 0x9c16a828f0d6e) (w 0x14b4298879712be 0xd9c748875f0e5a 0x16de0b98469090e 0x220c16a8d591015)) (q (w 0x12a2316c06b10f2 0x5a431643918722 0x27443c0462d8b6e 0x5ac08285228f07) (w 0x2bc5be831b0f06 0xb041ac80c30d6e 0xa3c72284a90712 0x257c243802702e6)))))) (q (q (q (q (q (w 0xd0411440af88d2 0x654154873305ca 0xa0c15f83ff0802 0x12c3c0875704f6) (w 0x315409c872f1b82 0x391425480af01a6 0x30c0b9828f00d6 0x257c2348487004e)) (q (w 0x16dc31681690582 0x2be16a85310a5a 0x4162a1853d0e4d 0x5cc0358469105a) (w 0x644194195815e 0x10a2114c015001e 0x1064295883b07be 0x109c2a189731092))) (q (q (w 0x25ec41a43df8842 0x1c9c29e80c30582 0x5cc16a846907be 0xd9c1b48195015e) (w 0x164a0cac95f06c2 0x119468343df8afa 0x11a40ca84868853 0x67c1ec82aa832b)) (q (w 0x202c0ad882c8a47 0x1aa437e89df0b6f 0x18b6035888310ee 0x148c58c86c90b45) (w 0x148e160819f19da 0x1b2640d815b1079 0x148c47e86fd13be 0x22ec42447338d52)))) (q (q (q (w 0xaac3c0c27b0eaf 0xb043998913033e 0xd64061852b0c5a 0x2bc0ca8489090e) (w 0x59a057c2d508d2 0x37d425441678df6 0x2cc1ed419581f6 0x1e5c1f0872d0ebe)) (q (w 0x14b429884691d22 0x18b41b3883c8c5b 0x5cc35b806b0266 0x11a42448487004e) (w 0x18b2399c2d50a6a 0x1adc035836702d2 0x121c013817305aa 0x206a3c1c4690912))) (q (q (w 0x1ccc3c188910c0a 0x59c41a4733815e 0x1ac099862d06b6 0xd640b986b70a56) (w 0x11a42448487004e 0x1e0e39982d50a6a 0x18b41ad81671025 0x1ccc3c18a850c0a)) (q (w 0xb5435b852b00d6 0x121c013835902e6 0x59e23480af0912 0x223c302c6fd1a5d) (w 0x181630288768c5b 0x1cce25480fb1be1 0x1d3c39947838842 0x1e0c71484c90cce))))) (q (q (q (q (w 0x25cc0de47339176 0x8045eb8421084e 0x199c26486a71c52 0x9a44bf42018ec6) (w 0xa5c17286fb0e66 0x290c30282010b16 0xb5435b852b00d6 0x1eec16781330186)) (q (w 0x24438d87630166 0x3240b98487004e 0x9f445d84690912 0x9f445d883d02ce) (w 0xb54057852b0c5a 0x414417420182ce 0x11a4448836704d3 0x33c45d8806859f))) (q (q (w 0x5cc10082cf04fa 0x2bc2448487004e 0x37c2100c16708d2 0x65604285ed032a) (w 0x9a2167c1090721 0x21ac0ca888906b6 0xd64061817300d6 0x2bc2448487004e)) (q (w 0x59e100816708d2 0x2c3c1e782e507d1 0x9f445d87530df6 0xb54354820102ce) (w 0x59e234848706b2 0x22740cac27d0ead 0x482057c167015e 0x3441941678102)))) (q (q (q (w 0x15840574201802e 0x235c160897a84d3 0x7c1e18f171102 0x1d8424580c307b6) (w 0x1ecc3da87b70e56 0x152c27983f907fa 0x137403584691c52 0x9a40b980af0982)) (q (w 0x18471c883485ab 0xe46160897b022e 0x366c07d80e90ea6 0x18471c43cf8842) (w 0xb541e7880687b7 0x3ec1c8882c85ab 0x1ac23484210952 0x5433684da8723))) (q (q (w 0xc1c419812d16ae 0x1b3c3698575081a 0x3b442386a90dfa 0x106441d839101ba) (w 0x4cc27b84f51c52 0x130426e852b05aa 0x4b60b98269015e 0x3a40af81670ff1)) (q (w 0x1ac43b82c11032 0x67c2f681f882cf 0xda446588fd010a 0x6ac066848b0272) (w 0x29a40828b7d0952 0x41c0b384f50646 0x1ac23488770582 0x5cc13480af0982)))))))) (q (q (q (q (q (q (q (w 0x33943f64167825a 0x1ac26e852b02be 0xe460cf86c485ab 0xd8c4e7801f1d99) (w 0x366c05784f30982 0xf3c67287f2879f 0x3a44bd810502be 0xb54160810708d2)) (q (w 0x14ac26e84f304d2 0x2bc0b9812d02ce 0xf3c77e881285ab 0xb54082815f0fce) (w 0x11a427b84f3020e 0x9a405784dd0a56 0x4160b3812d02e6 0x26fc16ac15b1015))) (q (q (w 0x1ac44086a90dfa 0x23321f4c0af09ba 0xf0c1c188d70a46 0x7c486801d12f6) (w 0x12c3318e350186 0x22ec5be848b0952 0xfe41fe832314d2 0x11a4240879507ea)) (q (w 0x56c160810702e6 0x150c0b3810507d2 0x2bc260852b025a 0x57c1e7410584d2) (w 0x12a42108e290e4e 0x13cc27584c108d2 0xf6c714412d815e 0x4b407d8107022e)))) (q (q (q (w 0x59e0af87ee825b 0x15ca1e7c107105d 0x13ac44783db8e06 0x41405784dd0a56) (w 0x414532888e87d3 0x234c1b1848a8a47 0x11a416784c10e4e 0x994291460589ea)) (q (w 0x137429583e91136 0x20ea082c105015e 0xbf40d742658a86 0x2cc4ad89bd0662) (w 0x130471481af87c2 0x2bc27588ab09e6 0x2bc2758265020a 0x2df409380b684cb))) (q (q (w 0xa6c24580290e2a 0x11a4048827d0166 0x36bc24541278e8e 0x38a42a583fd0f76) (w 0x49c3d543e98982 0x13041f48a3b0f62 0x22ec093c4690122 0x9f454c827d02e6)) (q (w 0x414057826504d2 0x148e3a8819284cb 0xf0c1de804507d1 0x3bf443843e98136) (w 0x150c0d7454b8fda 0x6be27981730982 0x3cb2316cbff1499 0x38a417a8db90136))))) (q (q (q (q (w 0x130426e84f3035e 0x5cc132855d015e 0x1d0c33346a7820a 0x1c4c3df875d0d8b) (w 0x122c06880c90166 0x12a4198832b07fa 0x41c4ad8795057a 0x1ac35381270a86)) (q (w 0x9942ae80af0982 0x5cc13e84690122 0x162c0c94265820a 0x1c3c3df87510cce) (w 0x4ec17d80b70e3e 0xa64245802905d6 0x99406784f71346 0x414048827d02e6))) (q (q (w 0x2bc260806b08d2 0x4162a18848816f 0x3a44bd812d11b1 0x1ac44184c10582) (w 0x13dc41388c309e6 0x4b605b80af09d6 0xfa407d8df111b1 0x107406184850952)) (q (w 0xbd471489bd0842 0x13cc096889d035e 0x2bc260846909d6 0x2dc461806b1106) (w 0x4ee24e8e40825b 0xc3c65186751205 0x181478888d8835f 0x24240d788271186)))) (q (q (q (w 0x24b413480af09ba 0x2dc0358883025a 0x49a082c0b7020a 0x227413e8b5d1532) (w 0x230c0968269020a 0x1d12057c0af016e 0x7fc24440b786c2 0xb44333410588d2)) (q (w 0x3d04093c71f0b16 0x2dc70c412d8052 0x25ca05bc7450716 0x11a405b41ff8c4e) (w 0x4b44d140b789d6 0x4b613e89bd0916 0xa6c14c8e0d024d 0x1e9422341278916))) (q (q (w 0x36bc1fb841b076e 0x159c243810502d6 0x1294024817312be 0x20ba082c93708d2) (w 0x3ec083882d038e 0x71e03580af126e 0x3c00c80150035 0x41c0e3880684cb)) (q (w 0x2bc08284ed126e 0x4142758a86838f 0x1ac5454269815e 0x3cbc303879e85a3) (w 0x462175c107107e 0xbac3f982fb8102 0x36bc703893102d6 0x3ec080812d0186)))))) (q (q (q (q (q (w 0x12405b84eb0712 0x71c23484a5126e 0x9a40b980af020a 0x1a7426540b785a2) (w 0x4b621f83c2820b 0xc8409e823b0571 0x3c8c660860f0ed6 0x1b0c1ff865f0d3a)) (q (w 0x33417c87150d8e 0x121c5d680ad043a 0x129402481730912 0x2c620e3c93708d2) (w 0x18cc6ce8da303c2 0x20d41c7883f0bb6 0x3ec08b8cfd0712 0x3a440341e1820e))) (q (q (w 0x13dc083875303c2 0x784160882c83c3 0x11a4252806b020e 0x24dc1e781c7126e) (w 0x2c642ea85a0838f 0x20d4521883c83c3 0x67c0f086f4843b 0x11a441a821d071e)) (q (w 0xd6441682c119fa 0x122424384a50186 0x11a449b80fb020e 0x12920f0c0af00d6) (w 0x78465c421d96aa 0x3c8c09241e1815e 0x20d427a84e50716 0x5cc2348cfd100e)))) (q (q (q (w 0x1bf435489df0582 0x20d42728138824b 0x277c0b980ff100e 0x122c1ac86fd0d52) (w 0x20b454b81250186 0x41c0808109094a 0x11a4789893701f6 0x2bc05b81c700d6)) (q (w 0x4960578cb903c2 0x4e4360858d1e81 0x122c32f82810052 0x2dcc2348299053a) (w 0x27e04f816c838f 0x3a320f0c2230436 0xb9c3b7422385e2 0x2bc78942699d06))) (q (q (w 0x3ce424342d1816e 0xbae234838b0272 0x106c21281e11d05 0xa5c6dc8f390c5a) (w 0x1b413e81070d76 0x1c54392874b05d6 0x71c06480d10e26 0x11a459f82f516e6)) (q (w 0x71e024817300d6 0x265c2e481c10611 0x1a1428b85d50b02 0xbae0af880283c3) (w 0x85c0a482df0f3d 0xc6c51543b78612 0x1b5a1e7c1bd0ede 0x8e418483b70c3a))))) (q (q (q (q (w 0x78441e8223079e 0x145c37e827d107e 0x784009820083c3 0xe2454b8835071e) (w 0x344389875d0e36 0x37c406481730092 0x3ec03581c7105a 0x11a425281070186)) (q (w 0x494057893705a2 0x33c0838807016e 0x78609280af126e 0x39aa100c015069d) (w 0xa64093802905e2 0x122c13e81011346 0x1240e381e10912 0x4940b98937094a))) (q (q (w 0x2bc0358469016e 0x4962768826816f 0x2dc05782e1126d 0x2de12081bc815f) (w 0xaf436d83330d89 0x1c7c79a41278576 0x33606680c711a6 0x30c20e3c60b0b29)) (q (w 0x12c0f0c1bd0eca 0x395415f85af048a 0xefa168c4690952 0xb861b1848b003e) (w 0x20b21a7c3631d2d 0xede03580af0a8a 0x7821e7caeb1059 0x298c21185af048a)))) (q (q (q (w 0x12403583250dca 0x2bc49b8469094a 0xb421dbc3b707d3 0x2bc192854100d6) (w 0x122c0668e4485a3 0x2df4234834f05c2 0x33608480af064a 0x128c0668d8b1069)) (q (w 0xb040b982d101f6 0x2bc2a2853b0a82 0x15f448640cd876e 0xede0cf8d3e85a3) (w 0x20ba066c0cd07d1 0x2bc066842593d2 0x111e1128296819b 0x132e3708e930689))) (q (q (w 0xf02272c70916c1 0x12a402081650892 0x2a64140834f0272 0x1e8c29980cd08d2) (w 0x150429d83fd0eda 0xd1209cc349015e 0x2b3c72c858b9766 0x9fc014836d1e02)) (q (w 0xbcc54c829d0cbe 0x1e5c24280cd0272 0x15041fe87690efe 0x1e541a480af0a76) (w 0x150429d853307fa 0x3ce209cc349015e 0x121c06480d10e2a 0xcfc14c46058916))))))) (q (q (q (q (q (q (w 0x181e36f86e50cbe 0x199c3ce8e871d19 0x1b6c19687671b42 0xaec3ae87650482) (w 0x128c1c78127057a 0x15040b9827d08d2 0x1a9e1fc83bc8c5b 0x40438f834f07c2)) (q (w 0x1ac31684a905c2 0x3340b984690122 0xb8605785410a76 0x1e4433385ad0735) (w 0xaf415d87630db6 0x49e2a084a3024e 0x27e5d08243013d 0x9a62c382f104d1))) (q (q (w 0x1b404f81bd05a2 0x10143a687230eba 0x1c3c389871b07f2 0x181406887950e2a) (w 0xc9451b81730916 0x36e2168c27d1532 0x5cc16881391d0a 0x4042a0853b128a)) (q (w 0x24417081270952 0x33403580af04fa 0xfa4057853308d2 0xc9404f8268824f) (w 0x10041fb817304fa 0xd3c1f0806d06ce 0x1ac299853b0a82 0x33c24380af128a)))) (q (q (q (w 0x1c543a6871b0166 0x244068870f0e46 0x49c24480c902e6 0x1b61f480cd08d2) (w 0x24648583610b1d 0x24541b083911215 0x21f42ff85fd1c3a 0x27e1ac806b00da)) (q (w 0x34c2057c0e912f5 0x3064245890b0186 0x14d407f89008167 0xd6404f88d11082) (w 0x2254035887d0166 0x17fc300866704f6 0x2254160846900da 0x336036806b10fa))) (q (q (w 0x17841b483b71215 0x27c48a88d11cae 0x129405985b306b2 0x424333827b056a) (w 0x180423489370202 0x22d42ff85fd07ba 0x21f444a80cd0582 0x338a035c06b00da)) (q (w 0x1ac2ff84690c02 0x37a42e4406b80da 0x27e556888e80db 0x1712059c3fd0f29) (w 0x141445840cd8c6e 0x153c28a88b081ff 0x58c42241278aaa 0x208a134c9050273))))) (q (q (q (q (w 0x5a441142b5992a 0xb86232857885a3 0x56c41143918e12 0xf761fd83bc876f) (w 0x2c1a1f4c1071089 0x1c2465543f9861e 0x18542f3859e8803 0x11a63118216880b)) (q (w 0x366458b8a5f042d 0x7e40fe824d143a 0x16b638586968947 0x27a442346058be2) (w 0x1aee0ad88468c5b 0x1c43ec46c5904a 0x58c41e46db80f6 0x1222393c8fd0deb))) (q (q (w 0x2794157472b89d6 0x5a440e473381d2 0x1d160b287f88e87 0x1d1e37086270b89) (w 0x128a3a5c1ed0241 0x2b52251c19f1396 0x1a042ef474d8be2 0xaac337874c8bbf)) (q (w 0xec6ea474d833e 0xaac01dc5a10b3e 0x39623a7c66b0cde 0x145400c47538c1e) (w 0x91437047578a0a 0x19fc380868e8ec3 0x1ec03883568ec7 0x1a442f384a3080a)))) (q (q (q (w 0x1a147074405833e 0x145407f44a38c7a 0x153c2aa88b081ff 0x1da62958cee8ecb) (w 0x5d6282875702e9 0x1dfe28185130405 0x21122c5c3270b15 0x121414c478396ba)) (q (w 0x10ac1d947a59a96 0x171a1d9c3d107aa 0x57c40047a78c4e 0x1ece22a88b08f57) (w 0x352a3dac02916e1 0xbd46d882970b1a 0x241a3dbc27d09d6 0xc6c50947bb950e))) (q (q (w 0x148426881448f7f 0x1f065ae883a8a43 0x26aa3eac24d0395 0x18423fdc4f309c6) (w 0xb1c30247ff9dde 0x20860b1883e9017 0xe561cb83951ce5 0x1e9a1cbc1bb1cc9)) (q (w 0x2cc24447a78712 0x144c45848438916 0xc6c1dc487f8a06 0x222603483c28773) (w 0x6f2448cae30dcd 0x10ac2ba48b599e2 0xc9475a48b98862 0xd3e1a4834e91a7)))))) (q (q (q (q (q (w 0x1fc614e8deb0fe1 0x3832472c6350b8d 0x6942d048f581a2 0x16c2e4491f86f2) (w 0x215404289ca9263 0x3c00a87c4926f 0x137409a495f8032 0x23961d088e492df)) (q (w 0x25fe31986351749 0x33a24cbc61d042d 0x9f454c49ad8c6a 0x27460c38a20939f) (w 0x19a43358da9161d 0x277e2f187050c2a 0x24723d3c1ab0f4d 0x20fa509c9131dd2))) (q (q (w 0x259441d4a2396ba 0x297e2e78cca92cb 0x2422532c1691035 0x1c6c3c74a8594de) (w 0x2b3e33f868e9597 0x1b3a234c6ad08d1 0x2b3a56ac6210a3e 0x20c3f44acf8df2)) (q (w 0x1b92582c1191607 0x28da583c3250a56 0x11a436b4b0b835a 0x2122234c3090da6) (w 0xc4a59fc82702b6 0x2a7441d4b4f85b2 0x2e26545887696ab 0x29725d3c181052d)))) (q (q (q (w 0xca41a24a5d81ce 0x2ece03181da975f 0x20a25dac06f1179 0x176447248298d12) (w 0x2ede37e8c1e91cb 0x37ea5dec7031c49 0x1c241484bc18e12 0x2be16080ae8523)) (q (w 0x26b2214c0810851 0xd3450c49ad8bb2 0x2fae10f8bea9433 0x31aa5f7c1731c69) (w 0x5cc7474bf78d12 0xb0e161874c982f 0x2ca202c2c10809 0xd2c1ca40b38692))) (q (q (w 0xe560dc8bdc8693 0x3cea051c2750145 0xc3c4d8434b8696 0xaa433d84948e9b) (w 0x26c618780f70a3a 0x165c66f89990709 0x19b424984110d2e 0x1a4c334850f0d9e)) (q (w 0x114c05145978e0e 0xd2e5f6834a8147 0x201a349c0fb0575 0x177a5eec16902c6) (w 0x1ab44cb45df858e 0x265e18486d30dae 0xf4a4c1c5e51305 0x37143174c1980e6))))) (q (q (q (q (w 0x1154225800e983f 0x263e5cd898e9847 0x4625cdce5d0235 0x8cc0a64c2980ee) (w 0x384c36b8be90d5a 0x1c241878517137e 0x26fe3828d0c829b 0x153c46280191865)) (q (w 0x17fc04848c58aaa 0x1e9c37240918bf6 0x1e9e2998a2714c6 0xf161e284090705) (w 0x297a5f4c3250f4d 0x2b2a619c5811b4e 0x57c4024c4181a2 0x28745c6821698ab))) (q (q (w 0x21a43198b20971b 0x20ea590c17902fa 0x3ec6914c579176 0x1764548886498cb) (w 0x1fc60c387f09523 0x22a2635c3291059 0x3216780829d031e 0x270264ac7070d1d)) (q (w 0x126a651c0e308f2 0x1bec48440398072 0x144c6c84cb98e12 0x174c5044cbf8a06) (w 0x10b40534cc18b02 0x141c28c88b09987 0x93e12782169997 0x3376283851904c9)))) (q (q (q (w 0x2052671cc1d0da5 0x3212674c50f0a2e 0x9fc14c4ced8f1e 0x33ce17889bc99e3) (w 0x1e9e299893b0f4d 0x42415e804b0955 0x348c2948a3699fb 0x341e03287148a53)) (q (w 0x19a433886990e8d 0x5400c83508e8f 0x34be1c0837b07e6 0x262c5ac84231829) (w 0x92449d4b598956 0x262e5ac898b094e 0x5c60c3818102e1 0x5c260ac9e91075))) (q (q (w 0x129a0b8c17304fa 0x1d7c2944d3188de 0x73c0de45298ed6 0xbcc09e82971742) (w 0x1c4c394875d01aa 0xc9413e81730e1e 0x1ca406a413d946e 0xa5a3afc1730e1e)) (q (w 0x3b2a69fc75f004a 0x199414b4d6188e2 0x36660ad88329b17 0x366e06f80ef0fc1) (w 0x35fa5d1c1091745 0x641f9835506a2 0x1fac22c8015001e 0x143c4d085791be6))))))))) (q (q (q (q (q (q (q (q (w 0x2b1c50147eb8e12 0x23f43058187158f 0x2daa6d0ccab0d9e 0x2dae3f888870186) (w 0x61c4438ab70539 0x30c63b88c30956f 0x4f24a2c9451075 0x9f44de8297004a)) (q (w 0x1fac4a28908827b 0x25143f5888e928b 0x35fe1c28d7e928b 0x23ac6d3c9e9106d) (w 0x36424a2c06b128a 0xbcc58f8ce91be6 0x35a467f4ce985ca 0x35a630a83750bca))) (q (q (w 0x19bc4b581a90559 0x296c34b496b8cda 0x141c23b849294b7 0x18542e78c329b53) (w 0x36b60da8cc49867 0x5f41f984770cf9 0x8ac32a4db582f6 0x81452b4db98c3a)) (q (w 0x37162f7868e94af 0x9f43258aef1405 0x296e1628a5a95df 0x44e0be811310bd) (w 0x36826eac4110935 0x214a5b5cb6b0ce6 0x19cc305849906b2 0xb946d0c6d30dae)))) (q (q (q (w 0x1fc63f880c316d6 0x4d624c80c30269 0x113c27284370ca9 0x2dae2a78cee89cb) (w 0xd642c7866318ad 0x257430580f10932 0x37860838db298af 0x378e29583191076)) (q (w 0x315c336894714da 0x315e42d8a1d0c76 0x23fc3cf8de319dd 0x1d126f2c6a91706) (w 0x232c226865504e2 0x141c3668e6f1bca 0x216c50e863b18ae 0x1b3664189551032))) (q (q (w 0x25ac5368de3142d 0x18e46f288cb01e2 0x39bc43b88fd1842 0x1b346418c270a0e) (w 0x164a366c8fd10ee 0x24ba3a2c18906ca 0x1474561496b88de 0x141c28c8e6e9843)) (q (w 0x143c66f8d7e984f 0x35fe3e0888e98af 0x20da6f1c3f306a9 0x15542514de19bc2) (w 0x22ec3328b108947 0x388c5c64de5820e 0x1b3c3108d90971b 0x1b36366888e9bd3))))) (q (q (q (q (w 0x280c17282f319c5 0x22ec41e86a9105a 0xacc38d4ce384fa 0x9fc1408027186a) (w 0x280c443829d0cca 0x201a13fc187178e 0x20bc4aa828182d2 0x20aa5e3c211110f)) (q (w 0x58c4434deb82c6 0x1b3667186cd110f 0x250449782b71275 0x220c5408ce3998a) (w 0x382c43b849d10e2 0x209c28e8da09bdf 0x280c06182e505e6 0x368613e88831bba))) (q (q (w 0x289c21182451861 0x28dc5b6893b0dca 0x36842998bed064a 0x1b3413e8def0446) (w 0x1c9c14786cd128a 0x3bca393c8870d9b 0x1f3c389876700ca 0x298c74482450c5e)) (q (w 0x3584084893b0dca 0x2db45c1894f064a 0x223c4aa8ac28c5f 0x1b363668727110f) (w 0x125408c84791969 0xb943058ac68e4f 0x1aa40c386d312ba 0x1c9e74d872692bb)))) (q (q (q (w 0x2124403851d12b9 0x2f1c545816902c6 0x108c60f839a92bb 0xae451385af048a) (w 0x42449d86e514c2 0xe6e2998dc3064a 0x1bd4366895d076a 0x30843f888868d9b)) (q (w 0x1b36366887711fa 0x12744bc8a811325 0x7446c547f18d32 0xefc7208cc5125e) (w 0x127448e88d9071e 0x257622987e8910f 0x11a24bcc2710fd1 0x195418989791056))) (q (q (w 0x189c0b5895d1b72 0x221c29981630dbe 0xd641ba8d2f0fe2 0x1adc1478c33026a) (w 0x19cc30a8d750b0a 0x32ac35586ad0d32 0x3aba09ac9a705ca 0xc4e6ba889d02d2)) (q (w 0x32ac34c8a9d105d 0xa02234c1350626 0xc4c2348955153a 0x4d66558699026a) (w 0x4d40b181691839 0x30846ba41358d9a 0x85a189c1350d9a 0x2d54484427184e2)))))) (q (q (q (q (q (w 0x32ac34c81350626 0x4d609a8c210d9a 0xf32189cd610ebd 0x119c72f44698106) (w 0x1fc60da8e788d9b 0x1c9a443ce6309fd 0x45a366c4950d9a 0x1a844c9472780de)) (q (w 0x25e65f6892492bb 0x2a2c1cd81730c5d 0x4d437d8a6f12f2 0x1bec720462f8aba) (w 0x4d43178a81893a 0x2d62317c6f50aba 0x3884032838f0942 0x197436f82490786))) (q (q (w 0x119c24c83591276 0x1b3607586cc953b 0x1c3a563c17f14bd 0xf04011847100c6) (w 0xe2c73b87a9094a 0x2fa227fc88709fe 0x20744c585cf0942 0x12861c78173104e)) (q (w 0x3ac37d8a9d1091 0x20fc2e78be88f53 0x19425087a91092 0xff41de83c3071e) (w 0x1ac35b856709fe 0x2a2c0b9816902c6 0x4d437d89790c5e 0x2b1c0ee44a18aba)))) (q (q (q (w 0x26ec1c783bb103a 0x25e44138b6d186a 0x5fc52f883e89ff 0x21245b68c3503ba) (w 0x25e430a838f0776 0x1ef468383be8777 0x119c238849906b2 0x13fc07583bb094a)) (q (w 0x110422287970f32 0x5cc0b481630942 0x25e431786151516 0xeee2ae81350df6) (w 0x58c1dd895d1091 0xeee2ae81350df6 0x11144ae879709fd 0x33742b388270832))) (q (q (w 0x5a41dd84dd0a3a 0x18bc30a8a8b02e6 0x157409a86fb12f2 0x521ddc163106a) (w 0x1f9c5cf80730146 0x3ac33b8357034e 0x36a42ce80f101de 0x34f42f28f3d1ad2)) (q (w 0x18bc30a83bb06ea 0x4d4540816b02d2 0x4fc4de40a38aba 0x34fc4de41418282) (w 0x126610888488777 0x8e41728d3f1909 0x201c28e89970da6 0x20ac41e884102d2))))) (q (q (q (q (w 0x358403586a902e6 0x1bec13e8cfd0422 0x12865e382111092 0x126625086fb0931) (w 0xbc437282450a51 0x2db409e8a37064a 0x3a240f0413d97da 0x24ec0848245125e)) (q (w 0xc944a78a630dca 0xe6c24c80a3039a 0x1b3440341e18932 0x4f21cdc8351056) (w 0x9f467e8d6119c6 0x12666ba8848827b 0x18e413b86fb0cad 0x3374612882708a6))) (q (q (w 0x179c35b84990a3a 0x1e9c49d821c88a7 0x5ac2298325027a 0x1ac2f3840502c6) (w 0xed40f080a3039a 0x17b41ea413d82d2 0x204c21f8375010a 0xe6c26e851d0ace)) (q (w 0x78409e816302d2 0x40410a413d8146 0x17f470f891483c3 0x1db41228c98842b) (w 0x85470f8b35043b 0xe6e18d8766842b 0x20fc1c7835d0429 0x20f435486fb19de)))) (q (q (q (w 0x14c4299852b02e6 0x4f42b185350a5a 0x101616089b086bb 0x1d7c229c4710e81) (w 0x35d224cc38f0b76 0x14d40b488070a3a 0x1c4a1aec35d027a 0x8c034872508a6)) (q (w 0xe3c2dd83bd0782 0x19c42e6445382e6 0x4f41ae813a8943 0x265c04988328277) (w 0x1e4053851d1946 0x201c042827708c6 0x5a441a882b1b56 0x28c29a813b0df6))) (q (q (w 0x4f424e8e41027a 0x28e13e83ba8127 0x4ee20684090b39 0xd140aa81591281) (w 0xd76534883a827b 0x3bc67d43bb836a 0x14a60ad883e89ff 0x2e1c588462f903a)) (q (w 0x1c6c0f08c928d9b 0x1d0618d83b90ed6 0x1ea62268457001d 0xeba3dec2611a85) (w 0x221e2e185c500be 0x30540498cb90269 0x24c56041358126 0x262e0498d7e92bb))))))) (q (q (q (q (q (q (w 0x262c4ae84051031 0x24e3f581350126 0x46209ac3270689 0x2b43af44059626) (w 0x262e6948ab092bb 0xa5a4cbcc6b1105 0x1d740c7876705ce 0x42411181bd1cc2)) (q (w 0x9f45158b7d0576 0x26ee2998ce2837b 0x238a540c5530965 0x1a9426e84eb1aca) (w 0x61c66a4a9d9242 0x2d5627586c2958f 0x21025acc4750965 0x17f430086e10652))) (q (q (w 0x17fc2fe85b2970f 0x2d0631a8b408bff 0x12225cfcc7706a1 0x840eb4a0b9416) (w 0x2a0e541880c978f 0x6b477f4be9858a 0x30760ad882497db 0x1e6479c84e70ebd)) (q (w 0x206260fc1730e2a 0x1c2c4834c218e16 0x326609f8962984b 0x1c2c37f89090532) (w 0x9f44528c21184a 0x32644de4be997d2 0x126c27f84929843 0x2fa65ee8be889ff)))) (q (q (q (w 0x325c20e86610949 0x2b860dc8ae09933 0x17142e1805f0389 0x33762818572998b) (w 0x2054671c15b106d 0x341e0ad881499f7 0x34fe0bd817d0cf9 0x3596445806b1119)) (q (w 0x24c6b4c06b0fa5 0x362e1b08be49aff 0x3642652c5511949 0x17326c8cc3700d6) (w 0x1a242598da18cee 0x370e3438e0e9b53 0x37be21580150761 0x2a026fac54d19b9))) (q (q (w 0x19a45bb4a818d0e 0x156a6fdc6cf16ef 0x134e25a84b909a6 0x382631e83a91b39) (w 0x382e23182750151 0x22de3438553116d 0x383e0908b031069 0x38663bd805f0f59)) (q (w 0x2e3a5d3c2fd174d 0x2e3e33486730d32 0x3b9a711c4e107c1 0x12ca712ca53175a) (w 0x12ca714c66f0cf6 0x15c2715c35306aa 0xd1426e81d31c2a 0x14ac4994e158d86))))) (q (q (q (q (w 0x4dc27d4e2f8ae2 0x2a8429d854105ae 0x4de03589331cb2 0x189c31986e10fb5) (w 0x38d63858d0c85af 0xc6419288b70fb5 0x38e60b188329c6f 0xb9417c899b0551)) (q (w 0x2a9446e4e3b851e 0xd12723c3391c8b 0x24c46e4e5785ea 0x35b414e4e5980d6) (w 0x34cc66b80c30cee 0x1b0c36084dd0c16 0x198468f4cd786ea 0x5f42e44ac7958e))) (q (q (w 0x216434483a302f2 0xf2c0f78b9e9adb 0x7be1d186891a9e 0x2e7e44680931ac9) (w 0x280a72fc15b1019 0x399613e8e6385ea 0x1d9a735c50507e5 0x28643c58bd797ae)) (q (w 0x87c0eb4e738732 0x1d9a0c1c18317b2 0x2f543e782bd0506 0x2f660358e730c62) (w 0x2c6e0be81791635 0xa9a739cd9710b5 0x84c0bb817b040e 0x39d675a87de854f)))) (q (q (q (w 0x20aa73bc6ff1331 0x3a161a28e798646 0x20aa6bdc6831af5 0x2a6c4194e879536) (w 0x1e6c3f18113036a 0x5c6bd82c7058a 0x216a6bdc013001a 0x5c41981631a32)) (q (w 0x1e6a744c013001a 0x3400b85f111a6 0x175c42f4e8b8026 0xb141534e8b9d16) (w 0x1adc7448e8b109a 0x216a153cd7b10d2 0xfe46e4801b02d2 0x4c0068017058a))) (q (q (w 0x1a0c6594e8982ee 0x1e6c4df8e749967 0x3a243f18cb3058e 0x21a419282a710ce) (w 0x4c00680171af6 0x202c4dd885a854f 0x32ce1928eb51096 0x1c143cd8e6510cd)) (q (w 0x3400b8999126e 0x215642a85ef0026 0x21541638eb50f35 0x4c00680171966) (w 0x1ac6c94855864a 0x4c0bd82c50556 0x24de153885902ee 0xa9c42c885510d1)))))) (q (q (q (q (q (w 0x3400989370fc6 0x2f6c4974855802e 0x276e37f89da9333 0x1f12659c2f51441) (w 0xb1c3cd8dc51706 0x215433f86ff13b6 0x3400982a710b2 0x38d47394855802e)) (q (w 0x44c4348a9110ce 0xebc42f88650d02 0x175c2e485c50c6a 0x5e442a885f0d02) (w 0x24dc3f182a702fa 0x5c006801310ca 0x19042ee83ae8227 0x1a0456b85c50c6a))) (q (q (w 0x178c2cf81790026 0x216a2eec17d02ee 0x1c2c434879b142a 0x1a543478c87058e) (w 0x178c009800d002e 0x19fc36888688c83 0xbd42ee87df0c82 0x167c305861510ce)) (q (w 0x5dc089885d0bc6 0x1f8c153885902fa 0x340098865126e 0x185452f4113802e) (w 0x33540e88cac854f 0x196c23a89eb10ae 0x1d1c16b8d3f0cbe 0x4c0068017064a)))) (q (q (q (w 0x1a242e483890b8a 0x21a43cd817d02f2 0x35fc3ee82a70f86 0x4c006801702ee) (w 0x59469588088bbb 0x20465687e50fa6 0x35fc3ee89cb00c2 0x190600b8013001a)) (q (w 0x1e52347c4751a7d 0x24341de809b0abe 0x215c54c83611486 0x190416087e30d1e) (w 0x132432f865b0cba 0xc94372874705ae 0x21a415387c30bba 0x1f14430885102ee))) (q (q (w 0x171431385c90712 0x219c6bf87dd0d12 0x5f40098017001a 0x1a242e2863302f2) (w 0x5e44338d7f0fba 0x5c009800d02fa 0x132628a8e6a85af 0x189c73c8b471641)) (q (w 0x5e40be86890b8a 0x1b216bc85f05ae 0x1b60be81790026 0x1a1443489e91065) (w 0x217c16b885900da 0x1b600b8013001a 0x219c16bcaeb1055 0x4c00680171afe))))) (q (q (q (q (w 0x21344cd82ac8bbb 0x5ec17282f505f2 0x55c415464182ee 0x219c52884a50952) (w 0x1a142e683891afe 0x3400980170fb6 0x1d1e0bc817d10be 0x215623784c10949)) (q (w 0x212a353c3fd0d4d 0x21443cb8c350bb6 0x266c710486590c2 0x9fc0b485610aca) (w 0x1954381879b10b6 0x38b43058bc50bb6 0x1f4c1a2826110ca 0x1a9c26e806b0c82))) (q (q (w 0x17341c4885510a2 0x5f442f87db0d0a 0x4c6bf886702f2 0x20aa13fc00d002e) (w 0x554255431d863a 0x1d1c13f883302b2 0x1a142e683890856 0x217c0be81790fb6)) (q (w 0x4c6bf88670c82 0x1064035800d002e 0x5c03687c50bba 0x4da0aac013001a) (w 0x87c20188650506 0x1b042a0853b1742 0x258c4c983251a86 0x173434288690d36)))) (q (q (q (w 0x219c3208155075e 0x5e442c8d7f00d6 0x217c430885102fa 0x1b400b8013001a) (w 0x55620184fa826f 0x1b040ad89430a7e 0x109c25b89ef12c6 0x1a6c5a389330a56)) (q (w 0x127443088510c82 0x5c00687d308ea 0x349c3f141598026 0x146455a8d630186) (w 0x219c6958c750036 0x343e9847502b2 0x1a3a0acc013002e 0x26f43f1427f8d52))) (q (q (w 0x2ad406180f10bbb 0x3400b86af07e6 0x3222347c4750026 0x1a3c0b1885b0aa6) (w 0x20cc13f88670c82 0x84c10681590fb6 0x4c00b800d0fa6 0x159452141599cf2)) (q (w 0x30443cb87cb0c7e 0x1f0c1b083bd0882 0x3400b8b750b9e 0x83643088510026) (w 0x15c213fc2e30a91 0x202426485730c8e 0x250c0ad852b10b6 0x1c242b942e39266)))))))) (q (q (q (q (q (q (w 0x56c00d45498a2e 0x5c29585490c7f 0x34fa323c013001a 0x56c4048549095e) (w 0x216c32386e30d32 0xe241718867041a 0x1a2458d83a902b2 0x1f14036813710be)) (q (w 0x39e400b8013001a 0x154c6e141599056 0x154c26483da841b 0x2c6c1d4816310b6) (w 0x4c00680170c7e 0x4dc41581590fb6 0x5c009800d10be 0x56622d8570826f))) (q (q (w 0x1f6a171c325168d 0x3400b82e30c66 0x3952171c6270026 0x12d407d84af864a) (w 0x1b42dc8869160e 0x1b600981370c4e 0x5c2a98e3910b5 0xfca2a4c013001a)) (q (w 0x37d42bb85730816 0x37ac42d45b98dfa 0x18f42a485b90c7f 0x4dc171886700da) (w 0xb5c434406d90be 0x21646bf88670c66 0x3400b813700da 0x1d4a036c85f0026)))) (q (q (q (w 0xc7c19386c10806 0x2d1c34d896315e6 0x190466087c31642 0x17646b6806b0fa6) (w 0x5dc009800d002e 0x20aa09bc86110a2 0x4dc42f42d78652 0x35b2171c06d026f)) (q (w 0x219c6bf831f8bb2 0x3400b862705c6 0xb8e036885f0026 0x28322a4c3a31635) (w 0xd143608e930c1a 0x150429d8cc10f86 0x1ac49987d30c82 0x4dc430885102ee))) (q (q (w 0x219c34d885f05ae 0x3400b80131afe 0x4de42f854910b2 0xb5e24d84dd0d8d) (w 0x1f6c34285d90b89 0x217c03682e3026e 0x3400b817d02f2 0x17cc425406d8026)) (q (w 0x197c66b87c3030e 0x3c43f18299053a 0x4c00680170186 0xd24270885a826f) (w 0x36d42da8e3116c6 0x25d43368673036a 0x1e6c0c48187109a 0xdc42be85930be6))))) (q (q (q (q (w 0x34cc24d87c306b2 0x1b04361840309ba 0x2184009800d002e 0xd2645d882a85c7) (w 0x4dc17185498cbe 0x1b403587d30c82 0x3400b8d7f10ce 0x152436141378026)) (q (w 0x1204320849b09ba 0x5c0098d7f10ce 0x388c42d42e3801a 0x31141428b630e3e) (w 0x1e6c6da8ef70312 0x25d4160866d0ce6 0x137413e884d1b06 0x18341a4865f0d86))) (q (q (w 0xd641b88be50b26 0x19043e1857d05c6 0x5dc0bd84811412 0x1b4430885102fa) (w 0x3400b8d7f10ce 0x215a09bc1370026 0x4de09b82e380d6 0x1ac3208d930bb9)) (q (w 0x35fc43381370186 0x4de009800d002e 0x17cc1a4c1430f35 0x152600680170026) (w 0x3400b80130691 0x2143de81f68693 0x5dc24086410692 0x4c6bf886702f2)))) (q (q (q (w 0xb8c2a4800d002e 0x4de036813710d2 0xb8e0be81770b3d 0xd140b28e1504d9) (w 0x1b743bb885b09f6 0x30fc3cb852b0a66 0x2cd4307862b0c52 0x182c17187c31c3e)) (q (w 0x258c36088550806 0xe3c43088510d36 0x35fc433806b0c82 0xd2600680170026) (w 0x1840e981f71095 0x984329843f0782 0x25022a4c17902ee 0x1f5c3188bdb056e))) (q (q (w 0x15241a2831d0ee2 0xe3c430860b0c1e 0x15f41a4806b0c82 0x387c59a82450c4e) (w 0x5c0098d7f10ce 0x7843cc431d801a 0x1a7458884a5084e 0x2f9436083650cba)) (q (w 0x15f470f8c8b063a 0x19041c7886110a2 0x4c6bf886700d6 0x16d218ec00d002e) (w 0x1a9c64b8e1d043a 0x1b1c1de865b0d3a 0x168430583590d82 0xd2418e885d05c6)))))) (q (q (q (q (w 0x2184428817d02ee 0x219c0358641071e 0x3400b80131afe 0x9142138de6843b) (w 0x1a9c70e85b5094a 0x196c32e869b0d3a 0x218442886c10d8e 0x4c6bf8867071e)) (q (w 0x20aa171c00d002e 0x179c3cd81d3027a 0x168c1ac83bf043a 0x5dc32082e30c16) (w 0xe3c035885d02fa 0x1f146bf886700da 0x5c009800d026e 0xc762b8885a827b))) (q (q (w 0x19c42a855f0f41 0x19843cd86c3094a 0x4f42da85e70cb6 0xef41df83fb1932) (w 0xb8c30585a306b2 0x21440be817710ba 0x1ac320838f10c2 0x1f1410e8d7f10ce)) (q (w 0x3400b806d026e 0x157c18e413d8026 0x1ac32086c309ba 0x4c6bf8867087e) (w 0x5f6295800d002e 0x169c34d869d0429 0x183c61f821485c7 0x1b0c360817d10aa)))) (q (q (q (w 0x21844288c9905c6 0x1ac320838f0b4e 0x2cd4122857d1916 0x4c6bf88671c3e) (w 0x360a0bec00d002e 0xb8e0bb817b0582 0x63438d8e2d0edd 0x126451080c50b1a)) (q (w 0x1f8c64283bd0046 0xf0402185f705c6 0x169c345858502fa 0x21843e9838f043a) (w 0x914428806b0c82 0x1f1409e8e1f166a 0x35fc433806d026e 0x44c009800d002e))) (w 0x227 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,936845489248256133),(24,8412544059460740776084),(26,125355601207437),(28,990909029164556421),(29,70126147164364328548991125),(43,13825794191),(44,1035941177416278159),(53,712789),(54,1335398),(60,7674750854955835465861),(71,66498963782544987180384389),(72,125351506911305),(73,16980287575),(77,52232104517700),(79,15033860148),(81,3099323249499784232966),(87,110513066680477),(89,307041169819187842248950194204),(91,10847144917140509089798),(102,9076843046387410395302),(112,981897982156251301),(121,1139534415213011140),(124,7859209291242790887558),(127,9150598491985956544632),(130,4612109407376003186714),(137,1335383),(146,9371648620262064889941),(147,77078171598925696362324088),(150,114903864606728),(154,69823015288879),(156,16643981409),(157,1044961022799651021),(160,6241558557),(161,69825901289513),(166,76472970819332340091953300),(168,4501275802401721540631),(170,2211045119104011747347490360803356),(172,1013431976714674321),(174,10470162529),(176,631419243840446821342454792354),(179,98965710602271),(183,60480052314153),(184,2150150837085292667578302660231172),(185,67),(186,68010231742057156204273716),(193,463926289976598566),(200,10773132750418941878276),(201,10773348923201055662084),(202,139646433157173),(203,10773348927599370608644),(211,810742502202318980),(212,1026915284316102788),(215,1139534412930949277),(216,123155772080159),(222,2150187988283678258524364005031976),(226,95668787273862),(227,130298906443812),(228,126455112851590),(229,126455515504774),(239,67627347927078),(240,1787976885251268612),(242,122604069830694),(243,11073454133),(244,26391433519140),(247,574474001627545014367587459234),(248,56629546958889),(255,131398552559686),(256,981897982156013608),(257,981897982156111924),(261,9408974452874400833575),(262,1148557009174143191),(263,2080959),(264,6510272543),(266,38217860717472568246997265673957744706),(267,102266259734690),(273,55528894382125),(276,119860593524766),(278,1153052362061512877),(280,1639370194458026028),(289,3355828239),(291,990909029768831124),(295,860289795288826018),(300,74357498236005667501834374),(306,981897982155915292),(308,16644833400),(312,837766849014022289),(316,68726725247027),(319,2150173131189928875084353894891550),(320,10469777438),(326,1108009767241474203),(328,139103322054813),(339,139103724937380),(345,391858250309730311),(346,16644276344),(353,9187509996729230762132),(358,69825297096763),(359,47834259333127),(360,136349911810145),(361,262474118076930293647676858374),(362,92369446043679),(363,7859195762299483553852),(368,140752589652113),(373,138548129792031),(375,1135026966690889852),(381,92918800089233),(384,563000534983155748),(385,4058770141607484596265),(388,1139514621251829917),(392,105014636109975),(393,28412966872730374338822148),(394,1135011022027194523),(399,127007083225174),(407,69825297080351),(411,1783483730783223852),(412,140204444491960),(413,110513268105349),(419,80273342496835),(421,15053115172981817532478),(423,262470492295739760873408970758),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,123151745474598),(437,11953868503918762827780),(438,11953940561512800755716),(439,11953940565911115702276),(449,954875284611965060),(450,1026932878649892996),(451,1026937276964839556),(456,139103322210449),(458,6912614447),(459,2150190453584585906418744278794244),(460,12027664488512367419398),(461,1769972931901112364),(462,12027736550504854511622),(469,122060220784775),(471,963883583378350214),(472,1035941177416278150),(473,70126184003803232857030790),(475,136349911810079),(476,222108462866476),(477,1008862947822985257),(482,954878033323925636),(484,1153061709118496958),(487,756674564775927848),(492,9445881522747390468275),(493,140202833854684),(494,490934695480574020),(495,56631627382820),(496,15053020595190753755202),(498,923326993851793540),(500,136347495620631),(501,932334193106534532),(503,279256165802909733),(504,986377388634980484),(505,119860593524899),(508,1139511872942538909),(512,1139548160047980764),(514,74357498236005664280445063),(530,98964570038324),(532,123706400710796),(547,490925348289396781),(553,3800421136337113251856),(564,936859236700815505),(569,2150158273189152981948456065581074),(592,9261373541367915528358),(593,1148557008704381135),(599,8523726870),(600,3394583752918373408805),(602,122060220711062),(605,1013428127551529110),(612,1013431426018992285),(613,110621398517228526578942012),(617,76775866352537745550262422),(619,140752589643931),(621,9408852908469007302810),(626,77380587570810786097520816),(637,2150173130585465956269840052797468),(638,110016861721360227189096492),(639,70126147137343280272277672),(656,5111721884058794669231065498026124),(657,14315123785353289572356),(658,1135030266232471708),(659,76170591758968490734878868),(660,15435874333),(677,68010268698575899948548112),(703,1157564204535513140),(705,15436906723),(707,2028404387190916764624879892971526),(709,69827176136751),(712,563005484933021741),(715,1139547610023633080),(726,136904768757944),(731,11275567144),(733,6912925703),(734,212945636320730510279267368964),(735,15033172031),(736,936835043887792261),(739,1071984270166769830),(741,140204444524728),(744,136904701681848),(751,16711999657),(764,414377899861377029),(767,7181492262),(769,454910297179234340),(770,136904298660009),(771,572017632124248084),(772,119989023840511190087385094),(776,1639370194458083372),(777,1639378441399271468),(786,1135037413527748780),(790,138546988941399),(791,15436316774),(792,1648386740299874350),(799,1835171),(800,89618586959933),(805,486445391383273513),(840,125906229469331),(841,10133946418),(850,16912310364),(851,51132458672198),(857,9076816018191502762162),(858,1144052860663316666),(861,16912449565),(866,16912711804),(868,15302099044),(870,463918595274424342),(872,69827377856572),(877,1135000024628928636),(883,4685968447312394502206),(889,1153061708313116862),(890,15301640289),(903,1751936540138848260),(904,16912449599),(905,1769950938648330244),(906,1787965337157812228),(907,10133946406),(908,1751958533056086060),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,414377899123326996),(915,828744804741554311),(917,563003285440184340),(918,3252501),(920,3318037),(921,6789217066326187851933),(922,3186967),(924,3252503),(926,1134989028035821620),(927,3350807),(928,17614360247760827874223877889919696900),(929,126454307012705),(930,454917443333464069),(933,1049439879589830804),(934,1139511872942481555),(935,611612505554079163135789801636),(938,3252517),(939,1013431426018943123),(941,3350821),(943,3099179116718851145732),(944,572024227046481959),(945,140204444549345),(946,9408956494009484279928),(947,1769972931565568044),(948,1153061709118496863),(949,1783483730447679532),(950,14499618272979467206722),(951,1819512527466643500),(952,1842030525603495980),(953,1176501089039917271056484411686916),(956,3350833),(957,140203236565190),(958,98531217785703672605704233),(959,9335065932723052249140),(960,139649990246487),(961,136347495620661),(962,3318085),(964,9445881505696973373481),(966,3252551),(967,1819512527668027438),(968,3318087),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(972,14610298737421724516418),(973,756685010740740136),(974,224307217989731),(975,140204712976574),(978,37782916742520988477333554),(979,8560329651540653170750),(980,119860794826885),(981,136349106503711),(982,140203236565158),(983,3318109),(985,74961702832839809687953528),(986,3136216737647807332357),(987,563005485268770869),(988,80273342496875),(989,16913268860),(990,11879309372),(991,32039854985043497655459884),(992,123151745474613),(993,1026900988382969956),(994,900800198816596040),(1000,129757876101316),(1001,954843394345042004),(1002,126455716831366),(1004,1134987379439861884),(1005,1143994578694602878),(1006,963850593599782998),(1007,1035908187637710950),(1008,1008886589873487968),(1009,810728206269186100),(1010,657604719426961424),(1013,16980386005),(1016,60480052076566),(1021,2535563671855448907461402672087084),(1023,32947139744644019507281964),(1029,16711950505),(1031,9445881511201579065520),(1032,69218862368708617372147772),(1040,15435874401),(1044,1071983720276877513),(1048,990909029500035205),(1049,80273342496798),(1057,20605184107795874617124120365495451668),(1063,1062977070777794597),(1065,486444289657053225),(1073,454889953395015685),(1079,454900949786730532),(1087,9335169517714511872120),(1091,609138438975003871660595593416),(1092,653656521952603979257793789956),(1096,21103583754034646625214811952111894572),(1099,37936372719621),(1103,9445804952206936891567),(1104,127008694149255),(1105,1040449725517054102),(1106,138548934582325),(1108,2150098844208105591415719610859524),(1110,2150098844208105591415721020260358),(1112,1117012568181407864),(1113,125909182521477),(1114,2150187976193350061137708989063174),(1115,1148557008301646014),(1116,1153045214430617799),(1117,5838880799),(1118,1116972980930379896),(1120,9445804950009323200717),(1122,9408852910117267865652),(1129,69825901010985),(1138,127007486189734),(1146,454910295165779973),(1153,1139548159779184797),(1163,9335065910730000933012),(1167,8560320698774204096645),(1169,68726054076475),(1171,441403896880578610),(1175,463922444504809545),(1176,74357498236005667501695111),(1177,69827377741886),(1178,69827377741855),(1180,563009333223923780),(1181,69825297276990),(1182,1148536116574019782),(1183,56629546762262),(1184,463922444504735766),(1185,69827377766431),(1186,1144053405653401687),(1187,1153061708313116883),(1188,9408969982265559056532),(1189,1013430876867518665),(1190,8254898198),(1191,8523595798),(1192,51682885394454),(1193,1121512867863625780),(1194,1153060607123431581),(1195,9445872506202152935572),(1196,4161183766),(1197,47832916992031),(1198,3099179117818564100100),(1199,981897982156275784),(1200,1148539965200285846),(1201,69827377725500),(1202,1008859098928291910),(1203,69824827531295),(1204,959382182840926341),(1205,463922444773285961),(1206,1148557009912430812),(1207,77380587539269637263237140),(1208,1153060609405583580),(1209,60480052568134),(1210,120960574963893),(1211,1153045213625245893),(1212,17046528094),(1213,110513268007060),(1214,1153045214564942025),(1215,1076487319165960318),(1216,572025878461669447),(1217,1139536614974365892),(1218,8707894651363880632489),(1219,74357498236005668642955430),(1220,1040449725517078678),(1221,9372085517262259208289),(1222,1013427028241260745),(1223,9445881522749269713084),(1224,1031448024156020871),(1225,8523825246),(1226,9408852905719019782279),(1227,139649251532840),(1228,3800470679781909323849),(1229,81919253839900),(1230,1112492474403037332),(1231,25994340321632332130861060),(1232,140752589652169),(1233,3557064724),(1234,136905774579798),(1235,1153060608197492924),(1236,1143996227424780340),(1237,262470492037476332793191841836),(1238,1108012517094449353),(1239,140754200223928),(1240,1139527816062607517),(1241,136905708085417),(1242,7933005284632488460420),(1243,136904768676024),(1244,120960709206164),(1245,572013784035156041),(1246,4026966036),(1247,16980582631),(1248,1139527817807241364),(1249,572025878662783005),(1250,70126110207819738898301060),(1251,1153060606586618013),(1252,959379434061930643),(1254,1153060607593250925),(1255,5704687645),(1256,55529364168745),(1257,9445872507302470000848),(1258,1139534415481462938),(1259,9445872500154973159629),(1260,46733808001044),(1262,9933226007),(1263,9335174033409303806120),(1264,9445804950007913750725),(1265,4026925087),(1266,851279847053607069),(1267,9224371956933029240979),(1268,8523538463),(1269,8523235366),(1270,118207634505758),(1271,83021986971678),(1272,1040445326731427912),(1273,9076816019291618558130),(1274,959379434061930644),(1275,69827377725493),(1276,117658213949526),(1277,14362001437),(1278,14362574934),(1279,110510986133649),(1280,14362091606),(1281,454896551270432809),(1282,110513267908741),(1283,14227767359),(1285,414377898989232148),(1286,13540387581146570522690),(1287,274854729019115366590001463342),(1288,77380550686333686760734924),(1289,628943061603883818725048492073),(1290,572013784035156009),(1291,9445881522749001547998),(1292,32039670540121858879045636),(1293,477438192128532521),(1294,1139514621721690274),(1295,310770916827136005),(1296,4026966052),(1297,126450683011125),(1298,68726255132717),(1299,572010484829143110),(1300,60480052248614),(1301,4161183782),(1302,463926291520200745),(1303,486444291267928132),(1304,68916815457832183499653268),(1305,495452590168531017),(1306,69827377856604),(1307,8523259942),(1308,9335160511064878760114),(1309,12839492374438441771036),(1310,64382089111547529435299997),(1311,101716705206406),(1312,1148555905367113890),(1313,454914145604223049),(1314,9076816018191838306482),(1315,563017029805252677),(1316,81919790981188),(1317,563009333223923732),(1318,563009333827764284),(1319,65894390187793823386845316),(1320,68725651431484),(1321,563000536661000252),(1322,68725651497020),(1323,1564845),(1324,756674562896945192),(1325,1153058408100176040),(1326,990895282651799685),(1327,129757876101284),(1328,69825297104947),(1329,69825297104934),(1330,125354795368545),(1331,117656267702335),(1332,5838782495),(1333,70126147164355522254413862),(1334,9445881522749001547966),(1335,17046683745),(1336,3557081110),(1337,954832946501247060),(1338,47833453740054),(1339,8560320698775009263749),(1340,47833453846550),(1341,68727664902197),(1342,68725651243059),(1343,563000534983155732),(1344,1148541614467727558),(1345,12080873524),(1346,17047486590),(1347,16912449633),(1348,936828446616682629),(1349,11275083816),(1350,13422567496),(1351,1144030859222229030),(1353,136902687924372),(1354,114360551874702),(1355,138546787311639),(1356,46732801359901),(1357,3557081119),(1358,9298190455675271602273),(1359,67626274054214),(1360,69827377766487),(1361,8523849822),(1362,14227873876),(1363,1108007568553975958),(1364,77380587633858430155210914),(1365,136905708339381),(1366,12080390196),(1367,116558702321748),(1368,139648446742625),(1369,1153045214564843613),(1370,117112082899092),(1371,8117526714682196795433),(1372,9371959420870940672028),(1373,1013430876867518663),(1374,118211795779732),(1375,123151745474583),(1376,15033171997),(1377,15033663584),(1378,123151745196070),(1379,3726625148993387438100),(1380,7859213796492960931987),(1381,262463237855265752722788368388),(1382,1153052362061488304),(1383,140204713124072),(1384,562996688168656916),(1385,1013420430366113928),(1386,9445872513899338244253),(1388,9076811512392852299974),(1389,1108009218089869510),(1390,454910296507842580),(1391,76473265944715673285705885),(1392,60480052568111),(1393,314470321470415540720478142508),(1394,56630419439654),(1395,12349399175),(1396,101167217918085),(1397,69827377684511),(1398,1153060607928934601),(1399,77380587633794102684196905),(1400,140752589553759),(1401,69827377872990),(1402,140752589668559),(1403,140752589611215),(1404,1153045213625295005),(1405,1153045214564933789),(1406,1153045214363574429),(1407,1121524414547656776),(1408,9076870067985174544455),(1409,110510112751632),(1410,905305998405910544),(1412,633901771609009859601386586180),(1413,69822545518633),(1414,140754200363223),(1415,1153060609606852796),(1416,463918595878494230),(1417,9076843046387410083975),(1418,117112082825397),(1419,1022420481855627428),(1420,1022418282630906004),(1422,118211795779765),(1423,1153060607928934588),(1425,1013430327111630998),(1426,1148541614467629206),(1427,495452589698654246),(1428,1135011021691650204),(1429,563009332753956893),(1430,1148541614467727510),(1431,14362534021),(1432,1013406682913538184),(1433,56631627399206),(1435,1139540462862303355),(1436,1040455222471213192),(1437,1108009767241400443),(1438,1139534415078768788),(1439,17046929534),(1440,9076843046387611984070),(1441,959382179284066437),(1442,135803981725829),(1443,69827377872958),(1444,1040455222470705287),(1445,77380661402821425928437922),(1446,1135033560404377661),(1447,860291444757594268),(1448,572025877991768095),(1449,136904298799288),(1450,563017030140862524),(1451,9445881522749001416890),(1452,1108007568553976006),(1453,9371972920119111884869),(1454,5838905375),(1455,7859141737249454235781),(1456,1153045214564942031),(1457,140202833838287),(1458,7859263343234412232836),(1459,8117526758669507674244),(1460,9445872506201682968733),(1461,9445881521098727366875),(1462,8523595835),(1463,56826302738913760392159300),(1464,382843355748802580),(1465,68725584339004),(1466,69825498669118),(1467,138003139313814),(1468,60480052568105),(1469,10773389486384832880644),(1470,5838979091),(1471,53332421550148),(1472,9445881522747390746814),(1473,463926292795433001),(1474,77078171589914098054824056),(1475,1040491),(1476,15033761832),(1477,68727664844845),(1478,9445872497403442348194),(1479,1130521714037350462),(1480,56631426072617),(1481,56631627399209),(1482,14362001471),(1483,990910129817165981),(1484,1139527817807437981),(1485,9150413809213103980664),(1486,1148536116574019785),(1487,139102583685172),(1489,47832111587335),(1490,1144034165945630846),(1491,562979093835259945),(1492,16912310332),(1493,8389484636),(1494,8389361723),(1495,69823015288863),(1496,9408965508355497582782),(1497,328789163828887559),(1498,9150242665829321703544),(1499,1148557009711014095),(1500,37480722203628425615786028),(1501,90712461066248),(1502,140202833797265),(1503,1040453574143418569),(1504,1139538264174731440),(1505,1148557009711120606),(1507,216195324652363781),(1508,1148557008100319422),(1509,990909025943101573),(1510,3288719382),(1511,27491079413798),(1512,68725651152941),(1513,68726255427661),(1514,56631425687559),(1515,118780872928278789386240038),(1516,94294533977179900340212753463208008966717754380173316),(1518,1278049),(1519,1639378441399312433),(1520,12818202662),(1521,9445881511203122577584),(1522,59380540940356),(1523,55531578957860),(1524,1157563659410940060),(1525,4575283464424686755886),(1526,262463237744544753136515039236),(1527,1918587496001439842308),(1528,490936345016475718),(1529,1148544913740849353),(1530,56631627014151),(1531,70126220933327874010955926),(1532,563005483322286121),(1533,4501446957881608257557),(1534,4501496501875354517541),(1535,37782953708079925550268453),(1536,108312969494662),(1537,4612140933121606918180),(1538,22542538678277),(1539,1026940575633997924),(1540,1148555359436914878),(1541,1040449725718405270),(1542,118207567093831),(1543,26391030702085),(1544,55531042119757),(1545,9408947493956987895931),(1546,123153825923159),(1547,1918587497101152796676),(1548,1044949476249747591),(1549,69826370846779),(1550,138548935098399),(1551,2535563671855190644012429787316228),(1552,572025876179755037),(1553,1013429776953188485),(1554,1157563659410440288),(1555,9335061429123894853728),(1556,82473305383045),(1557,68725181653069),(1558,269902968788186869195566759980),(1559,269902968788186869195566759997),(1560,33551602663459632861003820),(1561,9335092958717722132648),(1562,1819512527466668073),(1563,981902380337037398),(1564,9408879931166014644374),(1565,9408947493957323702462),(1566,77078171553884201188122744),(1568,2150145887743282344719585862893574),(1569,1139540462862303419),(1570,56631627472937),(1571,122060219670551),(1572,8560329699926614810760),(1573,1117012568382709880),(1574,8412674679794329354372),(1575,1026937826452086931),(1576,1153060608197230779),(1577,1144052852139499615),(1578,139647641436191),(1579,76472970819349935096955080),(1580,122408425186410819356295234),(1581,1139536614907093149),(1582,15301640255),(1583,140204444549335),(1584,70126220825214540153864254),(1585,77078245480477032680317118),(1586,10134478901),(1587,1130504673687797908),(1588,9076798001593969074199),(1589,92367500075048),(1590,851249055224471620),(1591,55617265986633109827395657),(1592,66498779337645340180627590),(1593,968391031363379333),(1595,1044949476249747589),(1596,70126110207823587592184006),(1597,56628070391844),(1598,8523395679379461947524),(1599,9408974512256620175567),(1600,8117490733720443977873),(1601,1153061709319676109),(1603,17114800360),(1605,563005485335814217),(1606,3355697174),(1607,12027664488512367419431),(1608,6912622639),(1609,56628204453895),(1610,1139547611433074913),(1611,56631426162767),(1612,463918595811434566),(1613,130300517253180),(1614,140202431144134),(1615,88255311515560969450618884),(1616,9408947490108965724358),(1617,139102516387987),(1618,1153045214095073481),(1619,1139548160517742812),(1620,1139534415078654100),(1621,1153060609606852828),(1622,454910296508121096),(1623,1044961021390258340),(1624,130298906689604),(1625,8389042212),(1626,7785431311700773118084),(1627,9187514494832574906515),(1628,141304223744096),(1629,1049447026616762533),(1630,12349243527),(1631,9335065932723455115348),(1633,8228180198764080906376),(1634,74357719601440902301991080),(1635,1044961022799421613),(1636,756691059061342248),(1637,9335169515514951745656),(1638,10219973647878851231810),(1639,685850821877394178768682688578),(1640,37480722203628425615786021),(1641,120960709206212),(1642,454917444139032612),(1644,454914145604149268),(1645,140752589668553),(1646,1153060607929073883),(1647,120960574963845),(1648,7268863942938726662278),(1649,14227767325),(1650,1148541614937571473),(1651,1139534415682830481),(1652,633901772974222060485586952245),(1653,9408884439714182586569),(1654,1000287592003346619396503273478),(1655,1153061709118496990),(1656,32989308690452),(1657,3557138452),(1658,10773132750418941878293),(1659,9445881514501254799550),(1660,1153061707440578750),(1661,14228357204),(1662,51682885386247),(1663,1031441426750709908),(1664,9335178530960543547549),(1665,1108003719927685270),(1666,17114800329),(1667,116558702215199),(1668,1148544913002610895),(1669,118209647952019),(1670,17181909223),(1671,8523825262),(1672,1013427027905642644),(1673,1108007568553951367),(1674,122608030015634),(1675,10067542025),(1676,136904768757975),(1677,1108003719927611527),(1678,1139538264443338916),(1679,454910297112125460),(1680,8523235350),(1681,8523259926),(1682,29140413816852),(1684,139102516822173),(1685,139102651064477),(1686,138003609215111),(1687,1031444175731146949),(1688,51683154124822),(1690,1031445275242733749),(1691,9445881507354093740240),(1692,120960574455955),(1693,123709488226439),(1694,125908377215123),(1695,137455463973027),(1696,9932300297),(1697,8523317296),(1698,8781695141207319584934),(1699,140754200477877),(1700,1108007568822427783),(1701,68726725247029),(1702,68723033915428),(1703,127008023060627),(1704,14647102120587555913734),(1705,120960709206173),(1706,923334691171475592),(1707,76776124413268102300336224),(1708,1148557008569802909),(1709,9150634525732254580777),(1710,8560329696078257004680),(1711,7933032307332180639879),(1712,6308945939),(1713,120960709206197),(1714,117661972725812),(1715,1108007568822427798),(1716,954843394345042007),(1717,1044958822098567304),(1719,110513267851399),(1720,12348219413),(1721,55531914371117),(1722,140204712960220),(1723,1648386740299874343),(1724,140204713124024),(1726,22542404427784),(1728,1148557009039925468),(1729,959367887847833764),(1730,1144037465621381325),(1731,123709823778911),(1732,70126110207819738898407560),(1733,486445391383535689),(1734,55617265986633110162939977),(1735,51682885287958),(1736,981902380739707084),(1737,99515802632276),(1738,2150190453584290749503065928286212),(1739,69827377766453),(1740,80273342496797),(1741,1008923424519667808),(1742,9408911461862038323398),(1743,589329584920792348176835461254),(1744,9076870067984168173734),(1745,1148545463832068262),(1746,314468809833471633322033012780),(1747,116556756082772),(1748,8781690632659889864870),(1749,1179745),(1750,463922444504735785),(1751,15089819494550180372486),(1752,563003285440069692),(1753,51682885484566),(1755,563017029805056045),(1756,9445872507300859060397),(1757,9335088447423123341340),(1758,563000534983090213),(1759,563000534513369133),(1760,47834259144711),(1762,140754200477897),(1763,1013406682913554568),(1764,1139547610023649464),(1765,1139534415213011125),(1766,950360688592978068),(1767,1031442526463664276),(1768,1121523864859746468),(1769,140754200223925),(1770,1067474072261730452),(1771,9261373532570748764310),(1772,631423777755100336306609701014),(1773,136904768676021),(1774,55528894308372),(1775,572025879535558743),(1776,954814803888209982),(1777,65894242622850078675615876),(1778,56630687899679),(1779,311994441502525245713119985710),(1780,5192923331761019356561456697557076),(1782,75319298277412),(1783,8486484173537817460935),(1784,110512261218452),(1785,140752589652175),(1786,1153060607929049303),(1787,1153061707440685271),(1788,954875284611965093),(1789,77380587570808036982833302),(1790,140752589668497),(1791,1139534415213011092),(1792,140752589652173),(1793,140754468741325),(1794,1013427028240867476),(1795,123314344747336099095494722),(1796,9408884439714182652111),(1797,905318642589204616),(1798,454892702778163205),(1799,828743700128710672),(1800,56628204609558),(1801,1153060607526084765),(1803,995412079304810661),(1804,140203236565127),(1805,1049450876786745509),(1809,1010196854899879905402200621122),(1810,20771337597365468786936038550950920238),(1811,1144032512986611838),(1812,122060220711091),(1813,74357129229031411410845828),(1815,8302025739445052874814),(1816,5838782483),(1817,563017029335531597),(1818,16711999713),(1819,76472860093812657825546303),(1820,80273342496865),(1821,6789217068522593222717),(1822,14315123789751604518916),(1823,118209849499795),(1824,139652338819167),(1825,981897982155816976),(1826,15034122324),(1827,1148554808405721172),(1828,9408852905719624155286),(1829,1153045214564819101),(1830,68727664771117),(1831,10256777048638680711186),(1832,122060220211335),(1833,1040455223679312073),(1835,68723637919792),(1836,139103254085719),(1837,139104932921559),(1838,1116979029250982008),(1839,98966515908639),(1840,252559716987521837668862312452),(1841,563005482315694121),(1842,68726255165481),(1843,1652857348336697348),(1844,8412679160296561352741),(1846,17614218278324869805420976600061706248),(1847,1008926177124515936),(1848,9445872507302469804233),(1851,140204444295352),(1852,1335359),(1853,69825901010991),(1854,454892702778335252),(1855,122060220301447),(1856,549710364806472495737670254724),(1857,2028404386586195586886435954900998),(1858,10939236400),(1859,10939179046),(1866,130307229204685),(1869,120960574890117),(1870,68723436593188),(1872,4161232934),(1873,9999654948),(1875,117110606332085),(1876,9076870068535266394247),(1877,68726725238869),(1881,12349235336),(1882,56629010014249),(1884,21104030036374498170841165133007650847),(1886,69821538754582),(1888,56628070391816),(1890,68723033800724),(1891,88255274414892394825711620),(1892,69825901150249),(1895,8389484597),(1896,29139474292756),(1897,572024229798355023),(1898,212949263467218831024366600196),(1900,1842030525804879918),(1902,68725584339012),(1903,7342533810797765787782),(1904,2150175606465360032561456914800686),(1905,1044949476249747601),(1906,309517956776590750106926620691),(1909,8389042196),(1910,563005484866117705),(1912,262463237744567271133242507268),(1913,55528357437448),(1914,454917444138770437),(1915,463926292795170823),(1916,8523726907),(1917,15089936610131060293671),(1918,1013431976714641553),(1922,68726724976693),(1924,14647012043646870560774),(1928,139103322210505),(1930,9298064316948259307644),(1932,8389492795),(1938,9740317759665520820228),(1943,1148544912062988454),(1944,16912310325),(1947,29140078370836),(1948,119688268305299409180672066),(1950,1139536613296603300),(1951,2951807851952473432101),(1956,46732801286149),(1960,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751606 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4de1ac858d05ad 0x4f664b838d0779 0x1f6c34c86871a7d 0x125426e89630d86) (w 0x11d432089bd0186 0x4c00b800d0fa6 0x6c0ad882a82fb 0x5f44338d2b043b)) (q (w 0x4c00b800d0fa6 0x4c00680170fba 0x143c288831682fb 0x358c1568e3910b6) (w 0x1f4c0be884d1b26 0x84c0bb817b040e 0x4c00680170fba 0x4c006821c82fb))) (q (q (w 0x2f5460b4207802e 0x197c32d8027057a 0x29443618db10912 0x13741ed421389d6) (w 0x39e415c421d8d86 0x6d42a9821d0cbe 0x4c00b800d0fba 0x99c14189aa843b)) (q (w 0x109c26084f304c6 0x258c6a189eb168e 0x87443483251546 0xc3c433821310b6) (w 0x1e6c0da82070266 0xab415582e50582 0x2184428817702f6 0x2134089817d00da)))) (q (q (q (w 0x5de00b8013001a 0xc947648c0d14c5 0x3a4103417b836a 0x57c3f24207909a) (w 0x5de10381768427 0x81e35486fb161d 0x3a1a10ec62904fd 0x34036879b036a)) (q (w 0x16f216bc0170026 0xb8e13e80c901a2 0x31641a58b751121 0x1c24434885b064a) (w 0x218442889c70df6 0x20243c7877107ea 0xbcc17382f110ce 0x21844de82e505ea))) (q (q (w 0x3a1a18ec27d1922 0x21443c7871b0376 0x2fd415e434990c2 0x1d5438a81930376) (w 0xd9643088510ed6 0xe360af877504d9 0x28ac0dd82e30e2a 0x214410d83650636)) (q (w 0xd2451082d7039a 0x324418e80c901a2 0x5dc0be806d04fa 0x3441a48e850226) (w 0x1b4648831d0192 0x5dc089827d02fa 0x46c6f882c882fb 0x212c07d82fa85af))))) (q (q (q (q (w 0x26f40618eb50576 0x20ac191815f0fca 0x4c006827d00da 0x37d2036c177002e) (w 0x256217dc3f30e12 0xd2625a831d81f6 0x145c17d85511576 0x5c009800d1c6e)) (q (w 0xd96064860885f7 0x219c40482fb0c7d 0x5f403682f505e6 0x5c08987dd02ee) (w 0x1222006c013001a 0x10ac1d8401388da 0x1b65288488802f 0x44e2d98c8f0b61))) (q (q (w 0x2a9a0bbc5110935 0x14042b9417d8aa6 0x14445cb42fb8a9a 0x126645c83ae87b7) (w 0xfce286850107e5 0x198426e89cd0b1d 0x1a1c2a98e2a8a93 0x16ce71c8e6e8abf)) (q (w 0x344a2dccd990035 0x197425445dd8a9a 0x182607784968bef 0x18fe06e80ed0fb9) (w 0x31ba320c0f10551 0x1ec3ee464789ee 0x2b415d468f80e2 0x2ad470d84968e8f)))) (q (q (q (w 0x1dde53e8a028ea7 0x121a3d0c4eb1259 0xb1475346038c06 0xa8416280308f97) (w 0x32f43ed42a18f96 0x39044a0480988f2 0x37b408e482b81f6 0x6d438589091056)) (q (w 0x236434a89b7134a 0x202458a8cff1976 0xa842e881a5123a 0x296c44182c502fe) (w 0xe12150c7cb045e 0x19b458a8ab512f6 0x6743a582c50d2a 0x26a416282a1033e))) (q (q (w 0x2d02150c89d11d6 0xa8449545d18752 0x1d2e0da8a708543 0x209a01cc03d0071) (w 0xbd4179892d16d2 0x69c119822f03ce 0x1c1c2878039051e 0x24b20f3ca6f1212)) (q (w 0x5fc0f387cb9966 0x165c3e541e79256 0x24223e5c17f058e 0x24ac42487cb02c6) (w 0x79e47582a103ce 0x30c0bf89a31351 0x1f2e4758dcf0543 0x125c01e8e270231)))))) (q (q (q (q (q (w 0x202647582a108ea 0x12d421b84cd01c1 0x98421f83890ca6 0x220c0ee83c3077e) (w 0x1d4c55a849502fe 0xf4713859b06b2 0xa8446c8475092e 0x202403088eb0f96)) (q (w 0x3840f5811a81c3 0x11d424b803d1c4e 0x38640488eb0542 0x12e426684311a5d) (w 0x7ae344847518fa 0xa8621984370969 0x3a12cc93104b1 0x2b62219c51b0a12))) (q (q (w 0x247221fc6890752 0x1f2e4c4859b87be 0x1f2a404c5010929 0xd64489847502fe) (w 0x389c01e8475189a 0x37c3ed47cb807a 0x11d434484b9075a 0x5fc2cd87cb007a)) (q (w 0x23ac07083591226 0x2ac2070c03d1c4e 0x3cc24989090a3a 0x26a40618ec481e7) (w 0x38423a849702fe 0x1434700459b91d6 0x166c079892c8f97 0x38647580e108ea)))) (q (q (q (w 0x2f605c80bd0289 0x18c2079c4d10261 0x35f444141319cce 0xb04090459b80c2) (w 0x24c4968cb3113a 0x24742cc82589057 0x19dc0a781b5006a 0xa8c534805d0cda)) (q (w 0xb244248b6712ea 0x144409081190936 0xd644180eb10d2 0xe601c85111509) (w 0xe434580351509 0x101c015403591f6 0x1e5c38d80d707fe 0x1a7415984190e62))) (q (q (w 0x1b0c5288ba5186a 0x14245d683010d8e 0x230c49284dd0a36 0x24b40ee83430266) (w 0x23ac07088fb0126 0x2ac23c849502fe 0x166c402806f0fb6 0x3ac01c803500c2)) (q (w 0x79c47580e102fe 0x20aa015cb3f1106 0xd659f80eb02fe 0xe60a38315029d) (w 0x204402815f1091 0x23ec475802b006a 0xfdc1b7402b81c2 0x1c2c2f18696806b))))) (q (q (q (q (w 0x12241ac896e81af 0x15346b340e18916 0x113c385856e828f 0x9661bb860883cf) (w 0x24b2159c5090929 0xbd417988271a52 0x5de0758176862b 0x12521fbc5110ae1)) (q (w 0x396a203c47901ca 0xce447545998bde 0xce4483459b91ba 0x165c49646099af2) (w 0x166e2cd86091212 0x22040da8ae50959 0x12b61c781070a8a 0x181448d8eb51101))) (q (q (w 0x165c2ae8c251a1a 0x181636d81208a8b 0x48424a803316c9 0x18262888177197a) (w 0x12042cd83250a89 0x182436245458aba 0x26cc56486048b37 0x165c2a2873d1136)) (q (w 0x2a4c1c246058902 0x19bc55a8b1516be 0x226c16186050cda 0x12042cb85450e7a) (w 0x226c6128a5a8587 0x165c161855d0a8a 0xe163818be28587 0x3a022a2c10d0971)))) (q (q (q (w 0xe7c00745978a56 0x102c1014605949e 0x125239ec4cd085a 0x120426e84f11336) (w 0xdee1bd8d109057 0x213622d84510405 0x12d2428c15f105d 0x14ac5514855802e)) (q (w 0xf9c28a808e90af 0xf9e6fe8166811f 0x26242ec0e70231 0x5943f7425d84ba) (w 0x21862888e5e90bf 0x20ba428c8510fdd 0x380410143e787ce 0x59c426857890cb))) (q (q (w 0x397a434c89d0e02 0x20bc10188690a2a 0x21a644e854f0aaa 0x143c6b2485790ae) (w 0x224624e88571136 0x15443bf8aa31135 0x21a42958891111a 0x14ac49a882e90d3)) (q (w 0x37d42a888649123 0x215c44d87071aca 0x215c44d87eb10d2 0x215e08687e28e0f) (w 0x215a383c70707cd 0x1c2c3834857821e 0x96c10b4707813e 0x22e63828dc490d3))))))) (q (q (q (q (q (q (w 0x1b92486c93b1485 0x1dfc43249318ac2 0x15ca3bfcdf515ee 0x5d657b8e4b02ea) (w 0x196432b823510d1 0xa0c5f6486585b2 0x171402f8a3e90d3 0x136435a49378b86)) (q (w 0x302146c28d0cfa 0x135433e44d98516 0x2e605c80bb096e 0x133c0f580bf0cf9) (w 0x11d405c8495092e 0x174205cc5810d12 0x185c3e840bb8d12 0x2e600580b8817f))) (q (q (w 0x7ae64e8d490761 0x226212ec43b04b9 0x217c406443b8e0e 0x133e0248c16892f) (w 0x13563bd8e19075d 0x19942368bed0579 0x1ad63448b588ba3 0x15b439e81751505)) (q (w 0x24f20bacaad111e 0x213424b456d928e 0x2ab444785110a02 0x5d4446806b1116) (w 0x10bc215856c82eb 0x2b8c3328e32885f 0x1a6c1928d0f0576 0xdb63c2836c892f)))) (q (q (q (w 0x1dfa2b6cbd51925 0x32d22bfc88f0afe 0xf8c6c2473d80fa 0x1e163438bc28eff) (w 0x15fe556857f173d 0x203631c85590f09 0xe7205dc5cf0175 0x21361de83c3008a)) (q (w 0x217e29b84410acd 0x11ce26380b108e5 0x1252263c3ad1145 0x1f8e3f180df10c2) (w 0x20ba430c0ef1685 0x1f8e23a88610fc6 0xcc41781771cbd 0x3bc5e5489990ae))) (q (q (w 0x21ac0bd88929147 0x1f8c0878071098e 0x2264596417b88ea 0x223c23a817b113a) (w 0x10a20bdc82f02c6 0x223c09082c90112 0x397c34580ef02c6 0x20bc42b817b02ce)) (q (w 0x3ac08c44298876 0x5ec4178e5f0877 0x1a2425b417b8852 0x88611085948853) (w 0x1f8e2a685510405 0x285a44cc6fb1905 0x1aa43788aa904b6 0x93a4a0c6fb04b7))))) (q (q (q (q (w 0x39c047496f85be 0x104c1c1497b8016 0x106c64c4413806e 0xb64115824e934b) (w 0x8562d38214849f 0x2052011c02306d5 0x23a41b5c8dd0522 0x298445d49b3918e)) (q (w 0x235c22f85710a56 0x24b404988470652 0x209428889a10e06 0x26cc04988d7120e) (w 0x10c463149b380d6 0x11fc4f943af875e 0x11fe23f86b28863 0x168a359c47b1471))) (q (q (w 0x1b524e5c1a506fe 0x1ac43a49cd8a32 0x1fe40af883a93b7 0x2112501c15d13e7) (w 0x1ac47b4a098f56 0xd845174a3991ce 0x11ac2718104947f 0x109c2608a0e820b)) (q (w 0xd1437186e1047e 0x29ec20186b71752 0x293e17a89630d36 0x296e280850d0401) (w 0xd4c1a885d907a1 0xdc422b83d494fb 0x1140218a7486e3 0x1f4470b82a694eb)))) (q (q (q (w 0x197c4f54a918c2a 0x132c2018a0c9527 0x130434d89630d82 0x24cc213869b0d86) (w 0x199416744cb968e 0x18542f2859e859f 0x2ccc6bb8972941b 0x2aa62a98ce4954f)) (q (w 0xaf20bec68702f9 0xf7205bc2bb016e 0x1a9c38d8a3506be 0xd7e3158ae30ede) (w 0xbdc1a2821f0d81 0x248c2d582b8843f 0x14ec1af849f0506 0x17f44998b7d0d9a))) (q (q (w 0xf762dd838f02e6 0x3584497846f06bd 0x16ec1ee832d0dba 0xd7e0b985fd071e) (w 0x1a9c51a83fb17e1 0x127e2a6857687bb 0x1b3619282f90689 0x309a36ec50f197d)) (q (w 0x1bfc68649238a1e 0x177623d85dc9577 0x10ba2a2c47d0a89 0x2c047442f8ab2) (w 0x23e12788648017 0x1392432c5fd1861 0x5e40f744e58e12 0x7be1b0860282f3)))))) (q (q (q (q (q (w 0x1742171c17305c5 0x94404c45d1869a 0x23ea128c0a90142 0x117c1c246039a86) (w 0xc04305884e9593 0xbd41ac84851a96 0x213e1b980be8603 0x194c2e2824d1989)) (q (w 0x1c0c3578b6a95af 0x27864f08a1095b3 0x19c4520824d0b89 0x57c3f94ae58d0a) (w 0x10f6227843c960f 0xbf436882251441 0x2c861028b289637 0x2ca634e84c10d85))) (q (q (w 0x2cd622c844f180d 0x23bc5a0c06b11bd 0x2d7e5e781d69687 0x2b8c124841f10c9) (w 0x2d964998af30ace 0x2da62e983790b41 0x2dae086810f0fc1 0x1a242c085d3130d)) (q (w 0x1a1c2a98d128ba7 0x2e5e2278570930f 0x2b5a071c0e31a71 0x6940cf83c5878a) (w 0x297c2c086890b86 0x346256bc5cf0fa2 0x87c5f64b9f8bc6 0xa14141865f0562)))) (q (q (q (w 0x1ac04988e09743 0x2f0e28b83909753 0x2f1622885510ae1 0x2f0c3fe815f107d) (w 0x12cc22a83b09787 0x19a41f1856f1a5a 0x10844c043e38ce6 0xaec5d082be9303)) (q (w 0x2bca5d0c173064a 0x30220ec41f083a 0xe941a9812b021a 0x24c43940c18c0a) (w 0x351c383412b9102 0xbbc57d86c4883f 0x15cc2bb840b085e 0x15da383c5530e02))) (q (q (w 0x102c2bb442f885e 0x256c20f4af38ae6 0x19fc38088470646 0xb145ae889a9797) (w 0x259c4744bcf8586 0x2f2c4968847179e 0x2f3e5ae88469797 0x1c1e3838bcb11f1)) (q (w 0x1c1c496896711f1 0x26bc16188e9108e 0xcd44ad88f88587 0x226c4238707125a) (w 0x30724adc2c3058a 0x127c2a882ef0a2a 0x15e44ad88470aee 0x259e22c82ee893f))))) (q (q (q (q (w 0x1534177845b05d5 0x256c4238df30ae6 0x1a4c6b34bcb893e 0x1144175469384fa) (w 0x15a4205869305de 0x256c341849f1796 0xb0c162889b066a 0xb0e383892d108e)) (q (w 0x200c175c15f108d 0x157461282c2893f 0x15a603e885c8587 0x1a4e1e5840f18f1) (w 0x2af2383c9771ad5 0x6d449f485d8702 0x25de1d7816092b7 0x1f625e5c08b1c15))) (q (q (w 0x1d025edc0ed01ba 0x1f478a47419922 0x2fc626e8a5c97c7 0x2ba6430867b15d1) (w 0x1f6253ac04114e9 0x3b8a5fac07700de 0x4343ec4c078746 0x2a5c6d94c0d821e)) (q (w 0x358c2b888f90a56 0x2a5e42383230a1a 0x309623b850112e9 0x3c424d8409152d) (w 0x219c2cd4a978a1a 0x12b448d459b81e2 0x192449b89b3125a 0x15c46e38b63086e)))) (q (q (q (w 0x200c5fa8451012a 0x2d9c35d8df302be 0x309454b82ef10ce 0x25d433b866d080e) (w 0x211c1608d6311f2 0x46204ac9070b36 0x358c04a88a3165e 0x1444362409581e2)) (q (w 0x2565438907012a 0x15441cf825d1b51 0x6d412885c11236 0xafc23080890356) (w 0x2bc440815f1006 0x43c07d8163120e 0x211c1918c0d00fa 0x254474806b11f2))) (q (q (w 0x3072057c847183a 0x1b6a203c84701d2 0x1ac47c81211c7e 0x1146160809511d2) (w 0xb040768c0d023d 0x23e422880dd0db6 0x114604a88e900d6 0x1224235846d069d)) (q (w 0x108c1e04461891e 0x166e0878d6e895b 0x46235dcec91235 0xbac4018bf5080e) (w 0x1ac47c810f0022 0x3682175c09511d2 0x246c4c486890746 0x1b940d581b50c4e)))))))) (q (q (q (q (q (q (q (w 0xe8c35d440794c6 0x101c29584b50712 0x220403588f9015e 0xc9404a88e908a2) (w 0x244430b89ca880f 0xbbc08c8061195a 0x12dc6b380ed0cee 0x246c3448c7d0752)) (q (w 0x219c25a83891d92 0x1144440806b11f2 0x244235dc09511d2 0x1b6e0308cad0b9e) (w 0x32b42e285811221 0x23e434486270db6 0x12e236dc06100d6 0x1b6c1c485cd0cee))) (q (q (w 0x189c48d86890232 0x298c37281ab036a 0x1ac47c86bb0a56 0x114444082eb17b6) (w 0x235c192809511d2 0x210a175c92d080e 0x6cc29f815b17de 0x109c6298665050a)) (q (w 0xaec15f8847003a 0x3ec60684af129e 0x22fc490832505d6 0x24b403588f9051e) (w 0x25447484511102 0x43423e8b2c85d7 0x26545ed8118880f 0xbac3dd840717c6)))) (q (q (q (w 0x254474806b11f2 0x2fc424440af815e 0x20945f7880305ca 0x740ad815f068a) (w 0xa0c38d8c350646 0xaec0d98665050a 0x22fc4908323057e 0x3034423801d1102)) (q (w 0x23e4228828f01f6 0x1aee04a88e900d6 0x154c15087030dd9 0x1a1c35d8b2d0ce6) (w 0x1ac47c82eb0f76 0x2442150c09511d2 0x2fd40438cad1396 0x114408c8e7f00c2))) (q (q (w 0x19dc05788d7080e 0x3a545928389165a 0x1aec0a382a105de 0x23e417585530d0e) (w 0x1eec04a88e900d6 0x47c15285a2810f 0x122c029891106b2 0x21c0618bdb1a3e)) (q (w 0x119c59280af11ae 0xbbc74a8b2d0cee 0x1a1c35d81470542 0x1ac47c82eb0aa6) (w 0x21e3dd809511d2 0x123c68f84031431 0x1984521409586c2 0x393a057cc8b09e6))))) (q (q (q (q (w 0x11b41f08da50e7e 0x482150c66508d6 0x105c31242eb81d6 0x35cc3684237846e) (w 0x3bec3eb44178c1e 0x1f2c46283e688a3 0x1c0c4be46bb8e06 0x200e53c82ba8db7)) (q (w 0x9c21bec37d0935 0x20c76f427184ea 0x321a13ac4b5074a 0x1094446449b8bc6) (w 0xf843088eaa884b 0x11b406948678f9a 0x2ab435d888e9147 0x22442bf889a8d77))) (q (q (w 0x2782447c553113a 0x30a20ffc38903fe 0x5ec21248bf81ce 0x159c1fd86be918b) (w 0x31a42da493789de 0x19942338661057a 0x262619087188b6b 0x1ac446855307cd)) (q (w 0x27c38186bb1116 0x10d454a816687cf 0x80c3f18175096a 0x20bc04f85150a0a) (w 0x125c43241679506 0x253c15f853f048a 0x2d1c36182e905ee 0x1064417816701f6)))) (q (q (q (w 0x137428a85050406 0x1a6c192809f110a 0x222c2bf889b1506 0x59e1f3889d02f6) (w 0x15c40bac46510a1 0x15fc44d809f1122 0x10940b383e7113a 0x27a0b3c3e7113a)) (q (w 0x3b24449417582ea 0x2e820bdc3890752 0x12d407d8857003a 0x1454282820302f6) (w 0x1c242b8889b1cbe 0x57c44787ef1bfa 0x227444a8175105e 0x222c035888d07ce))) (q (q (w 0x59c462886b013e 0x269a04fc3e7113a 0x311c15f41679866 0x5d619281b51d92) (w 0x1620bdc0510395 0x27e44764059886a 0x80e38489d28397 0xf9e19481571265)) (q (w 0xa0c1228e331355 0xf9c15d82bf0cca 0x151c34d821f168e 0x109619489330a7e) (w 0x2bd224bc1ad16bd 0x93c32a457f8aaa 0x155431c844f0de6 0x2c3c2818513186e)))))) (q (q (q (q (q (w 0x1aa442c84010c2a 0x1f8e17f89bc8d77 0x3372210c4210b61 0xff452345b18a9e) (w 0x153c2aa8c3687fb 0x6d454986e08fdf 0x173c663482f864a 0xb3c5d148518b02)) (q (w 0x13b627688e8859f 0xb2242bc70913ad 0x21ae08c811b0102 0x3545be8321066d) (w 0x64c3ac87550e62 0x33f41894337804a 0x22160498b408627 0x2e12445c3ef1441))) (q (q (w 0x14341be488d8ab2 0x22460868146911f 0x27a263c10f098d 0xa1443448939292) (w 0x23e403588e890d3 0x24cc49b8da4912b 0x92a44dc69b1636 0x90c31581b9072a)) (q (w 0x279c4da41b98666 0x1bda121c6af0aae 0x9041cb424b8942 0x90613e8959057a) (w 0xe5e0dc8ed31355 0x3c4123c50d048d 0x1bde6708abc8943 0x23aa44ec4150c49)))) (q (q (q (w 0x252647d88c580d6 0x253e40b806b1029 0x25f24d9c2050c49 0x1ac470497d8a9a) (w 0x54c08249cb91e2 0x24cc166893716ca 0x28d4113869b0a72 0x13c440a415389d6)) (q (w 0xbc1f542cd89d6 0x274e5d488f0926f 0x23ba4ebce5911d9 0x11fc00c49e1910a) (w 0xdfe1bf800e88ff 0x241a4f3c65f14f5 0x145c36b42c38586 0x116e22d8af893f3))) (q (q (w 0x20b250cc0eb0c11 0xbdc3b84a4782be 0xc6074803094f3 0x1dda4f3c9e70531) (w 0x51253dcab709ba 0x141400740f381e6 0x117c3834a838a2a 0x26ce4d986528e0f)) (q (w 0x209a549c43319bd 0x175c6ed4a9582b6 0x2ab611a8624952f 0x39614480e50559) (w 0x2a1255bc52d1a61 0x10fc5184af99c6a 0xb16162809e961f 0xdf2549ca931899))))) (q (q (q (q (w 0x6f21bec00f0866 0x9438d41bd8476 0xa6411183b90212 0x28ac15e8e31052e) (w 0xb8a592c27d02e6 0x28dc14d8b2d808e 0x2d0613e83251a46 0xae25afc06b1071)) (q (w 0x2cb613e82bb165a 0x40c6204b6582c6 0x2d0469182970536 0x2fda5b3c27d02e6) (w 0x348c51b80fb0356 0xaec43482be970b 0xc9457c486982e6 0x2f6e31e8cf69743))) (q (q (w 0x2f8e0358093106d 0x27a5d0cabb1741 0x2e843408aab1116 0x2fc62eb85df10ee) (w 0x2fc417a8aab013d 0xb0a2ebc6810bae 0x222a2ebc5d7137e 0x38d42eb468185ea)) (q (w 0x1bde37b809e8baf 0x1a02159c4770565 0x1a044164aab864a 0x175a5f8c09f02c6) (w 0xd125fac83902c6 0x2aec57c4bf78476 0x2aee5fa85d71542 0x2aea57cc2e51b61)))) (q (q (q (w 0x175c2ef8bf1152e 0x278448845df9742 0x177c54385d6952f 0x177e33b8c4c8baf) (w 0x2aee438836110e5 0x175a37cc6f904b5 0x2d745f145d7937e 0x2a0c3ab8352937f)) (q (w 0x2a0e6118c768eaf 0x205a5d0c00f1bc5 0x156450b4bf185f2 0x545d04a178c7a) (w 0x11fa5fac47f1743 0x56c40b428b8516 0xbf422386c088ff 0x303617c8c20888f))) (q (q (w 0x38a3d2c7a51499 0xc6c4c440e38a22 0x2b6e3418ada9313 0x8021d9c3770765) (w 0x15e42b984550a9a 0x34bc6694455994a 0x3a0c3068798983b 0x3140658dc10e2a)) (q (w 0x26f4363865d0d3a 0x9f417f8dbf0d86 0x1b0c20d8a9e9843 0x27d254fc2ff1842) (w 0x155452d49f581d6 0x15ca611c5770af2 0x113c52d82010a9e 0x258a52dc7cb1846))))))) (q (q (q (q (q (q (w 0x35120a9c4eb02a6 0x14dc2b34c238bb2 0x37d41004c27883a 0x30c61cf8d5e9853) (w 0x28d2541ce531505 0x13ac1ee8b55185e 0x14be29b852f0d36 0x13fa095c06b0255)) (q (w 0x176456444ff86ea 0x26e428885b68a6f 0x26e407582d49373 0xf6c04f42d5905a) (w 0x26e60b1887687b7 0x351a07bc0f7013d 0x380c10047018e02 0x15440f34ac995ee))) (q (q (w 0x215e22c885683cf 0x30be30a8d2f0fa1 0x227e31d889f0ddd 0x1aa43778db9169d) (w 0x3a6074809e969f 0x7aa619c2f514fd 0x27a0f5c3ed0aae 0x3bc44742898512)) (q (w 0x220c3818a5a911f 0x248404988e294b7 0x31060838e10987f 0x311e13282f905dd) (w 0x27a629c10f1815 0x66404f430b8616 0xaae155809e8333 0x27a154c2a9013d)))) (q (q (q (w 0xab404f40f181e2 0xabe157809e855b 0x27a06ec0dd013d 0xa9404f40ed81da) (w 0xb06160809e854b 0x27a0cec19d013d 0xa1c04f429f853e 0xc16182809e850f)) (q (w 0x27a183c307013d 0x68c04f419f833e 0x6960d2809e8347 0x69a164c28f0591) (w 0xa8c04f41a7851e 0xc3e187809e8547 0x27a186c30d013d 0x279404f497592ea))) (q (q (w 0x2c5658a809e93cb 0x27a58ecb1d013d 0x287404f4b099612 0x2c5e58b809e943b) (w 0x27a58ccb19013d 0x2dbc04f4b999732 0x313e627809e96df 0x27a51eca3d013d)) (q (w 0x34d404f433b8676 0x31a6685809e98c7 0x27a63acdd3013d 0x356404f4c779b96) (w 0x320e6c1809e98f3 0x27a639cc73013d 0x1a4404f4c859ac6 0x31c6638809e8d23))))) (q (q (q (q (w 0x27a62dcc5b013d 0x374404f4c879c26 0x323e71f809e9913 0x27a637cc6f013d) (w 0x3e404f495592aa 0x324e6c6809e81f3 0x27a64bcd57013d 0x245c04f49039206)) (q (w 0xf661ec809e922f 0x27a0d7c1af013d 0x1ccc04f499d933a 0x1d3e3a7809e8e67) (w 0x27a1fcc3f9013d 0x53404f49b19362 0x1d363a6809e829b 0x27a4efc28f13bd))) (q (q (w 0xa3c4a2491f923e 0x2e365c6809e928b 0xb5a64cce3b013d 0x376c04f42d7851e) (w 0x1906320809e996b 0x27a01cc28f0071 0x309404f4cbb998e 0x59e1478166984b)) (q (w 0x27a56bcad7013d 0x319c04f4087810e 0x32fe6e6809e98cf 0x27a574cae9013d) (w 0x18fc04f46478c8e 0x21ae147886a8c7f 0x27a072c0e5013d 0x214404f44a18942)))) (q (q (q (w 0xc6018809e90a3 0x27a27fc28f09fd 0xa3c5a7409f8e02 0xda44ec8e0c851f) (w 0x1c062c08b6886d3 0x24cc13fc42704fd 0x1dba5a7c69b0dc2 0x1cec085832b0662)) (q (w 0xa72195c0070e36 0x1692198c0d10f6a 0x102630b86590812 0x159a32cc4f11841) (w 0x180432c8531153e 0xbfc0b984f10d86 0x19665af883685ff 0x1ac635882870cf9))) (q (q (w 0xab239dc2e50559 0x4ba182c287060a 0x154c66d412f89a2 0x2bf43d9857889a3) (w 0x16823d9cca501fe 0xba453c47b59632 0x2fb45d9871a94f3 0x2da623a8b9c953f)) (q (w 0x524c6c4751319 0x43c1d284bb1646 0x37c006849306a2 0x26364c684751d36) (w 0xddc591c00d06a1 0x11d44c6849486ef 0x2e7645289bc931b 0x12ea5d9c69b1d71)))))) (q (q (q (q (q (w 0x14342808019021a 0x394449b4c21931a 0xfaa248c491079a 0xe7c23a849112d2) (w 0x26342a883ab001a 0x1b0a248c45f1842 0x2a045d2869b188e 0xfcc00782ef06a6)) (q (w 0x14446108491002a 0x137428785010a1a 0x8721f9c475131a 0x258c5a3893309ce) (w 0x87427c8962843b 0x2e0c442421d85f2 0x236c5a980d7118e 0x21cc3848c75058a))) (q (q (w 0x341454744919016 0x21cc0da8b83118e 0x3252273c8e71016 0x1b72286c9df0bc6) (w 0x234c475896d176e 0x139c30588db0d06 0x21cc28688df0c96 0x239c24888e71016)) (q (w 0x1abc2ab86ec8923 0x1c2c63a44e78d0e 0x1bb633782aa8a1b 0xcaa217c553085d) (w 0x11b415e82b90ada 0x3cc0a748858cca 0x6cc08182bc81e7 0x2bdc43f8578926f)))) (q (q (q (w 0x25a660181ee90ff 0x25a2431c06510c5 0x17942ce496986c2 0x4621b9c3730c2e) (w 0xf924c6c073021e 0xa824efc0e701b6 0x2a06244848f07fe 0x2a3e16286ed083d)) (q (w 0x20e25a9ca9b1071 0x23e25d2c7f702be 0xbcc17a881713f2 0x182c4e889f985ca) (w 0x23c443a870b0c96 0x23dc40588ef0bae 0x19bc385841e8c97 0x300c01889fc9807))) (q (q (w 0x23dc32582c51016 0x23c40da8b528063 0x21d406b82c50bae 0x23dc40588f70062) (w 0x192e50088ec8063 0x19b43a940318062 0x11e4626480b951e 0x28844c48522951f)) (q (w 0x1942291c0d116ca 0x36c2127ca6d049e 0x13ac61982f50602 0x194637f841e8603) (w 0x29b643a827b1c21 0x2d9618780e90551 0x92612282491455 0x30c07587e3102d))))) (q (q (q (q (w 0x3c4304864a8fc7 0x18260ad881710b2 0xaec3fb80fb0e4d 0x182441c472782be) (w 0x1f7419187268c13 0xaa40d2827b0512 0x3a423f4727855e 0xaa2393c2e50e4e)) (q (w 0x3a40904c038512 0x1c9e39388389843 0x56c08b80e9102d 0x325641c86910d1e) (w 0x16c0f9826113c5 0x1a3c41c8c950222 0x1a3e393819f0d22 0x9840b18dc711d9))) (q (q (w 0xc8c0af83450fee 0x2402a804f13de 0x205c0638ad0809f 0xc2c2e88bed11f2) (w 0x23ec4bb8219061a 0x23cc18c831b064a 0xa1c43a88a710b2 0xaf40d58a6d11e2)) (q (w 0x23c438082bb04f6 0x236c3ee801d14da 0x1bb463382af01f6 0x18fc155827b1632) (w 0x1824393868f009e 0x13c31f82ab0512 0x109447d40558e4e 0x205c18787ad11f2)))) (q (q (q (w 0x236c45388f302b6 0x1f7414482a913de 0x13c31f8055034a 0x23c40d586090e4e) (w 0xafc3478875036a 0x6944f7832301f6 0x27f2027c11b00aa 0x42a027c04f01d2)) (q (w 0x27ac15f8049050a 0x219439c81b503e2 0x33fa02ac3250ed6 0x144448340c781d6) (w 0xf52186c2f5114a 0x34f4006873d0bca 0x11345d045d186ea 0x11dc2e886098816))) (q (q (w 0x179427f463f9a7a 0x10ac5d044ff8c7e 0x17b44c283d1081a 0x1cf423b867706ea) (w 0x13fc2e88d3d001a 0x10343048c62881b 0x103669e84770ba2 0xf541e5807306a5)) (q (w 0x117c0638a0280e7 0x34f412c807308c6 0xdd42f2840d001a 0x31e28789d680e7) (w 0xdd623c84771741 0x9f458d8f05072d 0x1384277869b02e6 0x19ac61d4397946a))))))))) (q (q (q (q (q (q (q (q (w 0xf5664d85a48797 0x289a206c60b1469 0x117c1fb44e18b5e 0x4ae1e7812a89ff) (w 0x21d21e7c70319f1 0x4ae52d82d50256 0xab216ac0450e3d 0x4ac5c445d18346)) (q (w 0x17b60878d028257 0x33c2304c67f0df1 0x37d4564463f85ce 0x2a2c43b868f8e12) (w 0x2a8c035888110ea 0x802348c12b10e6 0x1a1c77e81eb178a 0x5663f681590aa6))) (q (q (w 0x1be64d587fb14a9 0x169c2a98a4702b1 0x1a444418a8b10ee 0x4ac035887282b3) (w 0x564393c8750d23 0x1ce6384857482b3 0x80c0b382531719 0x173c09d87091782)) (q (w 0x2304100413b8b02 0x173c3198ad90e06 0x21cc03588750176 0x4ec61441678256) (w 0x2ec55188810e12 0x21cc425806b10ea 0x2e240ac887b0256 0x220c0b38b888277)))) (q (q (q (w 0x4ee0ac887b0276 0x2d1a0acc21b1441 0x22043198883132e 0x304c44142538c4e) (w 0x2b5a4bbca350d7e 0x95418089770c16 0x14ac12985c5198a 0x13ac34485810276)) (q (w 0x94e09588731102 0x220a4bbca590275 0x4ec1298a591aea 0xcd45078b4684a7) (w 0x71411c882d0a8e 0x80451a84bf09e6 0x59c30b88811106 0x21b443e860b0c2a))) (q (q (w 0x4ac43985a70276 0xea4754825310ee 0x1a242c085c50b86 0x167c01e83c482cf) (w 0x170c09581670b3a 0x15ca01ec6890b02 0x4ec29585710c86 0xf601e825310ee)) (q (w 0xf20b3c10f022d 0x1094416403d8b9e 0x2b6c2ee83b084a7 0x1a6420043b18d06) (w 0xc9c5a386e11102 0x2e2401e887b0c56 0x12fe0678a0a878b 0x33c54c866501c1))))) (q (q (q (q (w 0x15bc1f18dee81c3 0x25c435586730966 0x25dc43b87090802 0xed409d852b0c2a) (w 0xe4c78443e3807a 0x30ac1ee846d0786 0x8c4308848f090e 0x2b8c6874231946a)) (q (w 0x1f3411884f30982 0xba417b8a790ed6 0x31ac10f42318d36 0x109c77c43dd8d36) (w 0xf74200cc2d0ffe 0x1b44594896309e6 0xf141f188810462 0x4ac439886d10fa))) (q (q (w 0xf443d813b0b0a 0x14fc2a383e0807b 0x3bf40af87ec8463 0x20b4295853910ee) (w 0xf601e88710276 0x1d9c32d878b0225 0x37da09dcc1b0dc2 0x21dc01e88830e06)) (q (w 0x4ac43989db1516 0x175c1f683b0807b 0x21b443e82528763 0x145c440812b10e6) (w 0x10ba129c5b7007a 0x21d412988830e06 0x145428282010d22 0x256201ec03d0b6e)))) (q (q (q (w 0x148a129ca2b008e 0xbd4619827d1b7e 0xf7632f8dbe878b 0x148201ec03d1711) (w 0xf8e2928413081e 0xab21f6c5e91969 0x17a43b1440f9492 0x220c39d8962885f)) (q (w 0x1a3460087030592 0x1e6c03e8a05079a 0x1a4c0868e291992 0x12ec2a883ab194a) (w 0x220410086050896 0x137428b85150a0a 0xf3601e812b1096 0x8042a6815f0a95))) (q (q (w 0x434416879b0016 0x33241e6894b076a 0xca420b8bb28017 0xfd419787091102) (w 0x14ac2a6882d0402 0x252c43683c70ae2 0xf443c857d08aa 0x3c44440432f90f6)) (q (w 0x20b429583351266 0x101c441832f096a 0x15a408c879b1a9e 0x2e1e68cc90016) (w 0x14ac38489351101 0x265425a882d1106 0x115400583a5021e 0x2e41689b9079a)))))) (q (q (q (q (q (w 0xc22197c0831b55 0x115c30d89c7113e 0x1f3c3188112878f 0x3441b441138f16) (w 0x196c65886d486d3 0x89c11043cd8d32 0x89e25881ee8443 0x183420bc68f1101)) (q (w 0x2a2c43b803d10f2 0x1e4c6d78d1e88ab 0x163c022884d0cc2 0x30441de83c31b16) (w 0x1274439886d08aa 0x4ac0058abb10e2 0xf5e1eb803d10f2 0x145c6438df30401))) (q (q (w 0x21cc5e988810e12 0x21dc01e88790256 0x8061eb83f51516 0x122c17a846b1771) (w 0x29445dc43d796e2 0x2ee222ac46b0906 0x121c5ff8667098a 0xf5c14a829308aa)) (q (w 0x291c22443d7844a 0x1e8c64f80210786 0x3b741f0876d0eb6 0xf5c07489171102) (w 0x2f941ef813d02fe 0x21cc436887d0afa 0x21e40958abb10e2 0x2c5458877007a)))) (q (q (q (w 0xe7465644558402 0x1e2c64f80010042 0x11ac1f0876d0eb6 0x32b2258c66119aa) (w 0xaf220dc3c30836 0x1d4438780410086 0x12c420d80210322 0x11b466a858f044a)) (q (w 0x21b443e86650cc2 0x2aec438849d10e6 0x80401e88790256 0x34a258c00b08aa) (w 0x327c3ac87311dca 0x2aec24381330b1e 0x5fc48b8881004a 0x347c0618a8b10ee))) (q (q (w 0x4ac439803d10f2 0x34a262c00b10e2 0x1c6439883210e8e 0x3c640c887510eb2) (w 0x198c32d85891716 0x94099887d098a 0x21dc0bf89171102 0x12c468f80c31516)) (q (w 0x4ac439803d10f2 0x34a0c8c00b10e2 0x1cb43c6839d000a 0xc3c36b44c59e72) (w 0x41ce45218e12 0x112404e8cad098a 0x1db43c687a3109a 0x3922000cedd1e72))))) (q (q (q (q (w 0x251c37985cd0622 0x220c2a987030c66 0x27634483891302 0x10743f68aa91105) (w 0x404e83bd0886 0x15ec30585211102 0x13740c885930b2a 0x21f42588d1f090e)) (q (w 0x1274099887310da 0x21e40958abb10e2 0x8045458877007a 0x276005845510f6) (w 0x162435c829317f5 0x29344378b7114a6 0x4ac55d887305ea 0x274005803d10f2))) (q (q (w 0x2e5458877082e 0x1c9a01ec54f0add 0x2fd2005c5b70016 0x160c3588a450a26) (w 0xf643198b5704b6 0x154c3438bb7041a 0x4ae2a688b0813b 0xe0a048c09111a1)) (q (w 0x2a7c3b74133834a 0x1524584419182e6 0x1962100c36116de 0x338a149c8eb13d2) (w 0xb040d7894f0402 0x19cc4ba41af9686 0x1c240d7850f0da6 0x6bc18789fc835f)))) (q (q (q (w 0x8040ad8be28403 0xc44049894e8623 0x6be0d7830f0402 0x5dc0618d25102d) (w 0xd641b088db1952 0x340433989c08403 0x205c17288db01d6 0x23cc6928299012a)) (q (w 0x1c244ab43118c16 0x2f7c44443838a1e 0x1c94596834502be 0x1f343b587130636) (w 0x236c6d783650192 0xc4406182950706 0xf7c09e860b031e 0x32442b6820117ca))) (q (q (w 0x73435b81730afa 0x27840d7827d0446 0x12c656431191e6 0xc845fb40438086) (w 0x12e0b980431cc2 0xe740af80691959 0xc843928a3b165a 0x1c4c11387930f62)) (q (w 0x10c0258daf1cc2 0x273c1b480c916a6 0x80435b855d02e6 0x71c36a404384fa) (w 0x1a617282950097 0x3982169c25305a5 0x143c653438384a6 0xc9411d8382873b))))))) (q (q (q (q (q (q (w 0x30dc25188fb0c06 0x274c0b9839d0822 0x1d74190839a8707 0x1405680b712b2) (w 0x63c1c140b784fa 0x2d4c0348a21016e 0x32a459e867308ee 0x30c02188db0a1e)) (q (w 0x8044798223039a 0x1c244fc404384fa 0x347c330858f0c16 0x10c14c87eb11b6) (w 0x27840d7827d0402 0x11c458840438622 0x1a60b98741056e 0x8063ba816504d9))) (q (q (w 0xd145be81e10ebe 0x16ec1c780691006 0x19620f0c1731922 0x9f402180931176) (w 0x27a45f14043835e 0x1b7425188eb035f 0x3a40a6431180d6 0x339c2958de0829b)) (q (w 0x5344a781650fea 0x2e0c4e98a070622 0x1ac021800b13c2 0x2fac0c84311937e) (w 0x125c06482e717ce 0x2744113836910a6 0x9f47348ac70446 0x89e1b088f30016)))) (q (q (q (w 0x236c113814d13f9 0x10c4f086b70622 0x281c4ac40438fd6 0x274c6f28658829b) (w 0x128c36e8de8844f 0x24c14986a90b62 0x9f42c3429380d6 0xa4c113431182e6)) (q (w 0x89e38480430126 0xa4e19987611455 0xb52017c02f1579 0xb561e183bd003e) (w 0xef400f804517dd 0x13ac52540458786 0xe6e1928a4e8707 0x20921cec7111455))) (q (q (w 0x53a166c2cd09da 0xdfc65743e387c6 0x3ec646437f801e 0xc8c4ac441784fa) (w 0x110e23d8b3a883b 0x161a224c68b0061 0x299c371445584a6 0x1aec47d8cab0d32)) (q (w 0x145c4fe44778e12 0x1ce42958477092f 0x9c45d2447788b2 0x1ab423b8c3709ca) (w 0x1c2442c8cab0d56 0x232223bc4970c2a 0x27f224bc4770086 0x2a24bc4970522))))) (q (q (q (q (w 0x19e415441fd83fa 0x67e0cf800a8947 0xaaa258c67b0551 0x29f2262c0dd0512) (w 0x309c150431f863e 0x300a0a9c17302a6 0x43c45e42a181ba 0x12c425c44e5821a)) (q (w 0x14e087811d00a6 0xaa2258c5331265 0x1c400542a98cea 0x175c0868cb680e3) (w 0x14864e888fc89db 0xc7a0fcc1f90015 0x363a18fc49d1a9e 0x8ec7304523820e))) (q (q (w 0x120e2418bfe8477 0xd720dec1bd1455 0x109c432435d8356 0x197c5308d0f0a4b) (w 0x152e012895c8a93 0x163e4ac856f84a6 0xc2c04580bd01e5 0x2f7456140bd8412)) (q (w 0x16566d589f281e7 0x16c63fb806b0fe9 0x80a2dbce390fc1 0x2c7a101c45f0bca) (w 0x1aa44c745dd8e12 0x180e1a1888a8bd3 0x1186596825308c1 0x2b4c11480830425)))) (q (q (q (w 0xfc41f5835306a2 0x118c234421387ca 0x84c0b587e08453 0xd4c1a882290fca) (w 0xd4638184d08427 0x362a234c7031a6d 0x30c6924095812a 0x34ac55e801b04fa)) (q (w 0x1f72308c7d91646 0x2c543ec86110126 0x184600683551646 0x2a109c00d0425) (w 0x84c4af45f38be6 0x341f883e507d6 0xfc42af8d908c87 0x184400683eb07ca))) (q (q (w 0x1f7a2afce390fc2 0x1a243e1860b1b16 0x12e45bb8cab1bf6 0x348c00d80fb0a2e) (w 0x1c242af87db139e 0xd541a98e390fc2 0xfc43088d910fa6 0x341f583e50fb2)) (q (w 0x1c1463a455f8c86 0x19660358c3e8c87 0xdf2346c5530fdd 0x1a1450b40f581ea) (w 0x7ae34381ea86fb 0x1ffa264c4c90ead 0xbd464c468f8bf6 0x1a4e3158ae08d23)))))) (q (q (q (q (q (w 0x283a1a6c34d08e5 0x17ec61644738bfa 0x1ab617a89e68d57 0x93a2c5c69b0b15) (w 0x1bf404e424f8df6 0x5c60c28170813b 0xcaa147c6fb051d 0xb1c005432b82e6)) (q (w 0x2a358c697058f 0x9cc00545f18be2 0x6660cc800a84e7 0x2a2f5c5eb0015) (w 0x179c00545f58bea 0x17562ea800a8bcf 0x2a2edc5db0015 0x9dc00545e18bc2))) (q (q (w 0x9be137800a84ef 0x2a0f1c1e30015 0x21400540818102 0x1ee03d800a810b) (w 0x2a03ac0750015 0x6fc005419d833a 0x7060e0800a837f 0x2a0e1c1c30015)) (q (w 0x684005419b8336 0x1fe03f800a8343 0x2a0f6c1ed0015 0x7d400542c18582) (w 0x7ce0f9800a83eb 0x2a0fdc1fb0015 0x7340e4400b83ee 0x7160e681c48393)))) (q (q (q (w 0x69a0d4c1cd0351 0x73416441a7839a 0x14ac26e890c839b 0x57c3f28dfd0722) (w 0x2743ed88330646 0xfac1f88d910e12 0x1f4c3e1800d07ca 0x84c3e2855f0c22)) (q (w 0x3bc204ec5b70fb2 0xafc15c80fd0506 0xa0c02a41f78646 0x18c0fb88328427) (w 0x6d40eb81d900ca 0x260c3e283470f72 0x1f7c2f385a302fe 0x2c8c30a859d0fa2))) (q (q (w 0x27604e87d906ae 0x3ec3468ebd0fb5 0xd541a984b91c56 0x165a164c49d07ca) (w 0x157e75e893501f6 0x1f6c34382c90b65 0xf9404e88330abe 0x1f7c0da83eb07e2)) (q (w 0xb262f285e70b9e 0x12ca2afc19f0b41 0x165e24e86870d1a 0x311c1ed84250fa5) (w 0x1f842cb87db0da2 0x1adc1a387b91c72 0xf941aa8353013a 0x182c41983eb07e2))))) (q (q (q (q (w 0xb241ab8b230b3a 0x168411981a68b47 0x2c8c1ab85a30b3a 0x14ac1a441a78592) (w 0x157c1a983251266 0x2741ab8b230592 0x105c25c4233834e 0xd5c591855f0d0e)) (q (w 0xd541648833034e 0xb1c34a434986a6 0x156a2d1c683082f 0xfac1f88e2b0692) (w 0xe5c3ef43498aba 0xd2434386890fb6 0x2743dc859d0c16 0xb241ab8b230abe))) (q (q (w 0x8cc2cb87da8593 0x1f841f2835506a6 0xf420d3c1a70592 0x1f142f98233810a) (w 0x11a2164c3531646 0x109463787db09ba 0x2741a387b90582 0xd5609e83d68693)) (q (w 0x29ea1cbc6851941 0x13c43af43d785ea 0x16e2278c0b114a2 0x2c8c71c87e102ee) (w 0x165e12a81c48ab7 0x157a2d9c16b0fc9 0x31bc164455f8bce 0x3404e855b0fa6)))) (q (q (q (w 0xd5c2af87c30582 0x18409645b79646 0x20cc1b081210692 0x6c6c880e90592) (w 0x16dc27584f70fc2 0x2c8c160855f0f86 0x2742ad87d306ae 0x341f583f107ca)) (q (w 0x2ef421287da8037 0xd1c419815f1c86 0xf9404e87d30f72 0x1f7400683eb07e2) (w 0x112164c55b1ad2 0x2c417c80d3199e 0x33645218db10312 0x13ac1b081ef1dda))) (q (q (w 0x8a42d940b197a6 0xb243f080b10f8a 0x1f4c59187b9068e 0x341a9809d0ab6) (w 0x1ac3ee401b8036 0x3400d87c3034e 0x69a00dc55b0fa6 0x1f4c03587dd001a)) (q (w 0x1f820d3c7c30ab6 0x2740d382c90f6e 0x6e00d855b0fa6 0x16b204ec33512b1) (w 0x19420d3c2c70be2 0xd4c2e142298cfe 0x1f6c1ab8633001a 0x26ba164c6850bb6)))))))) (q (q (q (q (q (q (q (w 0x9142a443358e16 0xd1e15d82bf0506 0xd1a164c2c90fb5 0x1a6c1928d0f1716) (w 0x127411389d6868f 0x22413b8b308693 0xd5e22f8c4886a7 0x170c2e681c50bb5)) (q (w 0xf9667786330ce2 0xfc6139826f042d 0x42c3a880030325 0xb9c178871d0e32) (w 0x6ec14c829b0f1e 0x9f415c8b2d0576 0xa6e2758d4a8327 0xf4a1d9c0090765))) (q (q (w 0x4aa212c0850be6 0x3c00d412b8aa2 0x292007c019002a 0x231a00cc0a9009a) (w 0x1c421d404d8126 0x1a2c4ac81cd01f6 0x27607d809c8877 0x39ba2a4c4331061)) (q (w 0x1424121455b8566 0x90e5b48549193a 0x165226cc12909b1 0x10d45b5855f8b82) (w 0x11d449e8d030856 0x156c46e88ed0d0e 0x11d455a88dd01d6 0x156e46e88ed01d6)))) (q (q (q (w 0x6a2d6c1b51589 0x1b5a03ac07f00ea 0x2f845d8407f8816 0x5bc5c886270cc6) (w 0x19fc20b416f836a 0x171a2dbc5eb0b67 0x4821d3c3a70386 0x170e00d85b980f6)) (q (w 0x29da2d9c5f10b65 0x6862ea85810342 0x165204ec09d1075 0x349440c45c784ee) (w 0x18461c08b1c8bd7 0x46408f81cd01d9 0x1ae607e8aca8ca3 0x1a5a0f2c1e502e9))) (q (q (w 0xb1420f80f11016 0x1c142f886b0883f 0x3b40ce82ae8d2f 0xbe019802e8d77) (w 0x313c144819f0555 0x26f407846d38582 0x2d1462646dd8186 0x19b433786910dba)) (q (w 0x17c434b8695120e 0x1a462c28481058e 0x16dc36ecc151211 0x23722dbc69111fa) (w 0x232c1c785b712ca 0x7e22dbc5d711fe 0x7f2348c1fd0faa 0x2b9c348427384e6))))) (q (q (q (q (w 0x1a5433f86dc8e0b 0xeec2db85f5058e 0x17aa2dbc5d711fe 0x132a2f5c0c301d6) (w 0x1ac46e46dd864a 0xae413d82ac8e23 0x1c7615782c1035a 0x5fc0cc826303d1)) (q (w 0xb04320871083d3 0x20ec1438a69035a 0xc8438e81e9042e 0x45a0f4c23910b6) (w 0x1fe407d82c10102 0xd140b28bcd04c6 0x1c460788710822f 0x279440c8321022d))) (q (q (w 0x216c38881e905ca 0x6f42c341178472 0x94c1a28b7d1922 0xbd4190827d1116) (w 0x241c48088ab022e 0x268a08bc49d13ae 0x5c2014c029004e 0x6f64d189bd05da)) (q (w 0x31320f4c2ed19e1 0x161e00d84790f5a 0xefc3c381370069 0x16ec1c7871f0782) (w 0x6c055858711fe 0x1c4042807b1196 0x2424455800b00c2 0x9f42f582f5182a)))) (q (q (q (w 0x940bf806b11ba 0x241c1608cb31dd6 0x78201ac49d13ae 0x23f447f8b250446) (w 0x17cc2f385db1196 0x32cc7758025006a 0x240416082f504fa 0x1ac24e89d7120e)) (q (w 0x7b4262801a806b 0x1a209bc07100f6 0x379441d40698562 0x17cc2ed88cb11fe) (w 0x6c65986d283c3 0x21403d817f1b36 0x7840fd81f500e2 0x241c03588dd006a))) (q (q (w 0x171c1ae849d13ae 0x364003872e806b 0x38c460282cf000f 0x22ac3d681ab03c3) (w 0x232c01a8c151212 0x1f0403588dd00e6 0x23fc0da81e083db 0x22ac03988cb03da)) (q (w 0x1f0403588dd006a 0x38c4602813083c3 0x3bdc0da8b79188a 0xd408b8c151156) (w 0xee2098c1e111fa 0x42453a82bf1de6 0x36439487310e1e 0xf2c58040d99c62)))))) (q (q (q (q (q (w 0x2df429584a90632 0x1c6b084710202 0x1a1406c81ab0366 0x17641df88ca800f) (w 0x15ec2e685c50712 0x9c00f81ab0b26 0x1c00fc189180a 0x4c447f86850c66)) (q (w 0x1f0403581e111fa 0x305448489011156 0xd6458a4007806a 0xc6c5f681890b26) (w 0x11c415e82bb1716 0x199432e84670cc2 0x275c48389011156 0x36603588dd093a))) (q (q (w 0x198c1dc87450e35 0xb3c71882bd057e 0x17345c588cb0356 0x22ac3388699072e) (w 0x275c48380351202 0x24243198685093a 0x1d144654131982a 0x6ac5c58bed1e5e)) (q (w 0xafc4a686630506 0x302418c8b7d0576 0x129c1c4852b0262 0x240445580d90952) (w 0x241c01a8c151212 0x3a8206cc49d13ae 0x4c61338c350772 0xeec47f8abf01b1)))) (q (q (q (w 0x26c25240d9806a 0x13e43cc836f0716 0x1b1c32e869d02da 0x65c5bd82f70d82) (w 0x4c476381d700ce 0x1c543c387490ea2 0x22ac38f870f0e36 0x1cc46582cf1202)) (q (w 0x38c403588dd11fa 0x12744eb890714d2 0xe3c3bd88fe8137 0x2eec2d0416d8712) (w 0x1eb42c085cf0356 0x6d450f809a832f 0xefc1ac819711fe 0x1cc465816d006a))) (q (q (w 0x36447e806b11ba 0x23fa0b6cc151212 0x65e0d581b50f5a 0x232c0b680650136) (w 0x237406c88fd00e6 0xd460a890900d6 0x61c201868e8137 0x3cdc3568a7f03d2)) (q (w 0x1c04d82f5053a 0x275c4838117006a 0x18ac5a34007893a 0x93c03f4035864e) (w 0x155c737861b0c9e 0x1a1442d8cef0c66 0x39ba03fc37d0d52 0x102c44f409b8aae))))) (q (q (q (q (w 0x186c2f486cf143a 0x31442c140d98d52 0x2d5c3598b8105b2 0x39bc2ab8cef07b2) (w 0x2034354885b01b2 0x45e48389d70d0e 0x33bc18c8eb511fd 0x1aa44eb85571702)) (q (w 0x61c07088fc82db 0x226446e80cf1da2 0x275c406816d1cde 0x2b54172852083c3) (w 0x39bc0f08819138e 0x2034354811702da 0x1fa08bc90713ae 0x142c12d407f8bb6))) (q (q (w 0x232a0b6c6870aae 0x1f2422b86131b16 0xc244de889f06ca 0x186c4e388dd05ca) (w 0x5b473783f51132 0x206413e856d0446 0x2034354885b1156 0x1fc47f857d0d0e)) (q (w 0x1fe48389d7022e 0x2264491809b04b5 0x26e343880d10b6 0x1fe47e8ac100fd) (w 0x93c40c863b0611 0x185410380e10bce 0x45c343885b00fe 0x241c4eb809b11ba)))) (q (q (q (w 0x26e103858280ff 0x362c1ef813d19a1 0x18cc1d340e18afa 0x6640fe41e18be6) (w 0x1460df8051042e 0x3320dfc5350a45 0x28a20f6c5db0382 0x140c007429d836a)) (q (w 0x2f046fc42b18a26 0x19c41f8859d1a3a 0x344d38cab05ba 0x3b02167c5e70c2a) (w 0x2d82033c06704d6 0x95c04b42dd8aa2 0x10f46fe83ab1b52 0x96a04bc5510752))) (q (q (w 0x34343837d0562 0x185456b43278aa6 0x11a45b1896686bb 0x67c2d2436f83d6) (w 0x264400d437d8bce 0x1144553438b9166 0xbba1d3cb3312e6 0x33c57a88251c96)) (q (w 0x173c46042ef91d2 0xe141168ae48777 0x1440fa43858c66 0xf6280803c80a3) (w 0x39221e0c44f001d 0x1a141f285cd00b6 0x33bc3388633128e 0x187c32a43e58aa6))))))) (q (q (q (q (q (w 0xf941d4800f08b2 0x11463e5800e87cb 0x114222bcaf7001d 0x297a17dcaf705f6) (w 0x3a228c19b0c32 0x66c2cf44678a9e 0x1ec00d419b8c46 0x23b2238c07108d3)) (q (w 0x4f404a44a5800e 0x64c2be836106d2 0x2cb413e8c91012b 0x32424282d4894f) (w 0x1edc27583c485ab 0x13e624e8a87078b 0x26a281c16b08a5 0xf645ab867d060e))) (q (q (w 0x364007855708f6 0x34354880d0df6 0x2040fe409b8d0e 0x3554007447b84ee) (w 0x144e13b80810a17 0x93c31d830917b9 0x1a1c2f38615040e 0x5b413b850a849f)) (q (w 0xf0c40e87fd00c2 0x1adc274856501c2 0x3861b0880d0df6 0xee438d856d107d) (w 0x7bc59680c90b12 0x2dfc0708cd9147e 0x20f41b083690446 0x58c0b4816b02e6)))) (q (q (q (w 0x244035824f04fa 0x1ac0068839049e 0x5b4289409182c6 0x232440987f3101a) (w 0x20e2070c6fb001a 0x1ac07080910136 0x2460b1816902d6 0x3cc403583c5108d)) (q (w 0x2be2070c09102c6 0x67c3da82af06b2 0x93e160883d0bce 0x206c305835906f9) (w 0x30c0748383091e 0x20d2127c4eb049e 0x21c160824f1926 0x5a40b1809101c2))) (q (q (w 0x38606c800e8123 0x123c17280c307c5 0x13ac1ac84131b62 0xc262618926849f) (w 0x9bc028846903f9 0x179c0748733060a 0x1460cf82c1098a 0x1fa048c0911549)) (q (w 0xc421bec9070df6 0xc4654d83230376 0x32417a85851076 0xd546c543e39dd6) (w 0x23f41b08bd30afa 0x22ac1be8cb307c6 0x216c0288ac286ab 0xa0c0af8e4e87c7))))) (q (q (q (q (w 0xd143b8800304da 0x1de41dc8239193e 0x1e5c399875b0e7e 0x183c0bf86bd07c2) (w 0x33546378819027a 0x2f4c776857d1b16 0xf8c47e864706c2 0xd54160809b010e)) (q (w 0x23b442d89011156 0x237446588ff00d6 0x2f0c40e40038122 0x26e160804e8123) (w 0x4640a6c0fb0299 0x101c23889bd0186 0x96c5db82b084db 0x1c0c0f582ef04b7))) (q (q (w 0xbbe3438553001a 0x26f21aac61b001d 0x2252177c00305de 0xc03582ef092e) (w 0x187415886d685df 0x2752261c703101a 0x18ec007821705be 0x83440685dd0986)) (q (w 0x1454007420d916e 0x1c0c0f5836f15ea 0xb9410688a50aa6 0x836001800d05de) (w 0x2254177c4770085 0xc035820d1192 0x2bd4579800e841b 0x154c38181eb06df)))) (q (q (q (w 0xe32261c00308ef 0x94c596821b06ca 0x86e65982f5068a 0x9f44de8c91172a) (w 0x272c03588a705ea 0x203a106c20d0986 0x67c204800f089e 0x4b2204c7030bce)) (q (w 0x319c64f889f0042 0x3a43aa87330dda 0x182c4a78f3902fe 0x191c63783df027a) (w 0x22541b0857d1b16 0xb0404d849711de 0x229c47988590e06 0x130c4e588c900d6))) (w 0xe001806b041a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6277751589830696208328827548177228159375186510888886205644821),(1,9408875422067821551656),(3,15033172055),(5,8560081975006121230376),(6,163),(7,14631420108),(9,50583239294995),(10,119860593524871),(11,1035942826683719814),(12,936845489248239751),(13,9798992004),(15,4990062091780741444308074192084997),(17,11953868503918762827785),(20,4630945797),(21,139649050722388),(22,936845489248256133),(23,118211795296389),(24,14362280022),(26,69827377815599),(28,76170443977819527712964661),(29,70126147164364328548991125),(30,9445881507354026614992),(33,1139536065151549513),(34,24181209923200708931395602),(37,76473782453557428969046052),(38,1139520662726672456),(39,1031441974760751156),(40,1031413385646211112),(41,74356870853029284300251188),(42,21103746043020827929340637601511841822),(43,13825794191),(44,126457260597391),(51,56629748113425),(52,262474421378417961215692431364),(53,712789),(54,563000536660934676),(56,9195020328),(57,15369674953),(58,110510717607976),(60,7674750854955835465861),(61,9195003944),(63,9445881506797894500405),(64,9731907624),(66,13490004008),(67,16912449588),(71,9445777915214869012642),(72,1139537164662259740),(73,16980287575),(74,1182079706148219593410482045922192738490679302),(75,9445804949459298869455),(77,1031441968183803944),(78,1008889338182500405),(79,1148554810687758388),(81,3099323249499784232966),(87,563005484463398985),(88,2535563674273743300077476269948969),(89,307041169819187842248950194204),(91,32040297594293682069217299),(92,69823915677937124003561619),(93,127008962699471),(94,6383280597668063223860),(95,127008962617540),(96,35727262197876672828555502083728638084),(99,1139532216122646624),(102,9076843046387410395302),(107,136904567431352),(108,77380661434359818466115636),(110,10000425012),(112,633902378470275640024198561844),(113,123709353599123),(114,959370085729984564),(116,10537312308),(118,10000310324),(120,14295408692),(121,1835164),(122,981901830580838533),(123,117108525670452),(124,7859209280796557885492),(127,9150598491985956544632),(130,563001636575420442),(137,970583075763526675571801653294),(139,9445881506797894500393),(146,9371648620262064889941),(147,77078171598925696362324088),(149,9150598493086072537208),(151,121508518396059),(152,1819512526862622758),(153,69218825511269061469970484),(154,69823015288879),(155,1049439877441421352),(156,16643981409),(157,21103725760616362507641567295012454444),(160,6241558557),(161,69825901289513),(163,1108009218089869462),(166,116558366670901),(168,4501275802401721540631),(169,21104029996758604115365469389788381228),(170,2211045119104011747347490360803356),(172,32988906004525),(174,10470162529),(176,631419243840446821342454792354),(179,968375084887638151),(182,77380661434344975730229405),(183,77078245372386786352349225),(184,262469584605138265085242023954),(185,67),(186,999917323299905577),(187,123709353918621),(188,70126220901799928511668391),(189,126455515504777),(190,1148541614467752086),(193,463926289976598566),(200,2150116174764008209491517925113860),(201,17614360279953314336452624470344269854),(202,139646433157173),(203,9408870925058284265511),(204,95118829191208),(205,9335097462319832473640),(206,90718635196456),(207,125905154768936),(208,1040457422299242536),(209,125905692565556),(210,125905155432500),(211,16711950376),(212,1026915284114505769),(215,16979583063),(216,123155772080159),(220,69825900986415),(222,309517049565537041295142453266),(223,53332152729631),(224,127005338427432),(225,127004801294376),(226,95668719894569),(227,130298906443812),(228,126455045472297),(229,123159664885846),(230,136351857418281),(239,67627347927078),(240,1148544912062472232),(241,101716705206312),(242,7932671965476793163814),(243,1121520017039089871),(244,68723436593172),(245,1148544363515273416),(246,1108012517094187048),(247,454914145604149284),(248,56629546958889),(249,6789194543930004275240),(250,8560118009300832780328),(251,262463237412489847361056587780),(252,8560118003803140194344),(253,8560118009300832550952),(254,8560118009300698333224),(255,5192920850440737649993286297641061),(256,14610042008051426590749),(257,1139541562978214089),(259,140204712960188),(261,9408974452874400833575),(263,2080959),(264,6510272543),(265,21103746043020827929309112404120248350),(266,2555838656236901012812690897838146),(267,102266259734690),(269,2535514151835324804681605725880341),(270,21104029996760417651668833476456726557),(271,68727664525357),(272,55529901105197),(273,55528894382125),(275,1139534415144869961),(276,17114800180),(278,1153052362061512877),(280,123315119551120690450546719),(281,1044945627757707304),(283,138554371768461),(285,252559717098202302111119622148),(288,2150190453584585937943940529537028),(289,77077101642727926034350237),(291,1013427027905683604),(292,7449518127),(293,631423777755140872551546732710),(295,5111721881338268821698138855972949),(296,7674773355910401163398),(297,4161183751),(300,117112082866309),(301,77380661434359819808784546),(302,16040190086),(306,981897982155915292),(308,16644833400),(310,631417430045952024089255649320),(311,11879702568),(312,102266460979345),(313,8560118007651430891560),(314,67103315993876210384027793),(315,11879456808),(316,68726725247027),(319,2251609938311388875172779078991902),(320,10469777438),(323,12550823988),(324,12013690932),(325,9076816011044274528403),(326,76776087812551869449257115),(327,631425893670504620832161234997),(328,139103322054813),(329,69827176079407),(333,563009333559468085),(334,60480052248617),(335,101716839407668),(336,103366442246196),(337,103916265316404),(338,101715899752500),(339,139103724937380),(340,1130506872912248884),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(344,139103322218702),(345,120410818715796),(346,16644276344),(352,12415565864),(353,138555176222816),(354,16711622708),(355,16711622696),(356,8523053361275547402280),(358,1135023664799686749),(359,633901773121827542679292543016),(360,136349911810145),(361,2150187976495581547569862544785447),(362,1012663062797053925633212981269),(363,1117003218574016565),(366,1153045214430683343),(368,140752589652113),(369,25995041347459373848502278),(373,117110337675400),(375,1139534415144861769),(381,140752589611221),(383,4612122915423555747869),(384,8560320643241886785589),(385,4058770141607484596265),(386,842263300809064500),(387,139100906020916),(388,53882311630898),(389,103915459944500),(390,9298154425771694202933),(391,139100905775156),(392,31133529474136560543981586),(393,28412966872742469436612612),(394,9371905371622259269685),(398,10133946421),(399,8523364146483743998084),(403,9445881522747994808535),(405,262469282558110257122470051844),(407,13490004065),(408,46733271146501),(410,136904298913976),(411,2150183032292169968796332535808021),(412,140204444491960),(413,110513267712052),(419,572025878998720534),(420,139094664077385),(421,15053115172981817532478),(422,262472003489934794403223273493),(423,262470492295739760873408970758),(424,140202833797321),(425,8301741978034516303912),(426,139104127500494),(427,8560329705424642711688),(430,76473339781261803480842292),(431,38388006958739093010849836),(434,14647097636781151133702),(436,55531041890309),(437,9335007374925397393436),(438,14942313101453748117508),(439,140752589668570),(440,1044952225297277064),(441,125909249663177),(442,117112150016204),(443,959377234770149510),(445,1031448024021835924),(446,1148541058604073013),(447,8560320694376492990597),(449,563009333559468052),(450,633902378396425620482678194338),(451,1026937276964839556),(453,1031448024156020882),(454,14610042008051426590751),(456,139103322210449),(458,6912614447),(459,1148544913740734662),(460,12027664488512367419398),(461,572025878998433845),(462,138546787033126),(467,311992930234619802579892650028),(469,122060220784775),(471,631424986976031819071848169606),(472,1121520016971981000),(473,70126184003809830262341765),(475,136349911810079),(476,222108462866476),(477,9445804949459567386829),(480,123709689569484),(482,37782843009597236694130728),(483,5192928284428645743131066723745949),(484,1153061709118496958),(485,1148548762098712766),(486,9335043396577402855492),(487,140202833731774),(490,70126147029229946415054908),(491,959335446885081129),(492,9445881522747390451764),(493,1013428127953821748),(494,563017579560869933),(495,56631627382820),(496,15053020595190753755202),(497,1031447466413031464),(498,42540468468895521576820424262248939693),(499,69827377225751),(500,136347495620631),(501,932334193106534532),(502,1121522215726686260),(503,279256165802909733),(504,102266460979240),(505,123709488275657),(507,1013431976244936861),(508,1139511871801630772),(510,68727664648261),(512,21103705478205852493701871097472204844),(514,74357498236005664280445063),(515,140202833797267),(516,77077470622648143599534120),(518,130300651741276),(519,56826081301418733940015156),(521,116561655931021),(523,136905708339240),(525,3726625152293264719880),(526,3557023766),(527,1153058408100331572),(528,495452590437032015),(530,114362699792424),(532,1040453574143393942),(535,1148554809546907849),(536,9076816019291618295955),(537,995412629462950021),(541,64382125896925642739925045),(542,8781663611061588770958),(543,1040455223410835663),(545,9076816018191838232699),(547,563017027187785773),(548,16711860310),(552,127008962355240),(553,3800421136337113251856),(554,247607957420766206619248033810),(555,1153045214296465612),(557,1153045213423575185),(560,2150163224949346994436955225628702),(563,1148541615004565708),(564,80273543839784),(568,9799016488),(569,33551455035463848864268334),(571,1148544363917926600),(573,1044936279626752040),(575,117658213859359),(577,309517956776590751757066608661),(584,9335065927769477931092),(587,139103322161238),(588,77379554481079015668506758),(589,17114800357),(591,16912613500),(592,1013427027905683508),(593,1022420481855356980),(594,15034138720),(595,17614360245290690562285215346443141126),(598,499943544405434376),(599,8523726870),(600,572025878663061566),(602,122060220711062),(605,1013428127551529110),(607,414377898989232157),(609,9408875423717895241768),(610,101166076813364),(611,127008023134343),(612,8302030241950000717958),(613,38388006936220543708807228),(615,2619671861042086060036),(616,1153061707440644297),(617,76775866352537745550262422),(618,9408879935014238273736),(619,140752589643931),(620,7748474770410060284051),(621,9408852908469007302810),(624,38387490413872933589631015),(626,1117010915222388856),(627,1153061708313092311),(630,136903627702419),(632,309514329371897559621302272004),(636,76170259213108225633591336),(637,2150173130585465956269840052797468),(638,110016861721360227189096492),(639,1013431976244879517),(641,3800466176182147686440),(646,136904298913844),(658,4095636603756207259692),(659,76170591758968490734878868),(660,15435874333),(663,21104029996759510994238153494740123714),(667,1148544913673625776),(674,135254360244371),(676,959379983817744517),(677,3099219652964123844614),(685,9408848370226508251220),(687,1008920676277534853),(692,110511455912069),(694,56631425908743),(695,25389729846883475748216853),(703,140754602959055),(705,15436906723),(709,69827377463343),(711,3099332256699643035669),(712,563005484933021741),(714,1835152),(715,105014568730665),(716,139104932782281),(717,118210990375047),(721,136904768675880),(726,1008862947822706729),(728,117661972430864),(729,17114800168),(730,9076798001586788524070),(731,136904230830167),(732,101165002956840),(733,6912925703),(734,212945636320730510279267368964),(735,15033172031),(736,936835043887792261),(737,828743705095618600),(739,15033835560),(741,140204444524728),(744,8449455560357066211380),(745,1040457422434017446),(746,128108608659496),(747,2040039),(749,15638257704),(750,139103322087612),(751,8412737731838379982980),(752,128108608430120),(755,15638241320),(756,1153061709319610556),(758,1108003719927685255),(760,16712015912),(761,15638011944),(762,136904835670056),(763,67625804152854),(764,414377899861377029),(767,7181492262),(769,34088417632297),(770,8043748802220925706402),(771,572017632124248084),(772,9408979025201693687970),(776,1031442526463107124),(786,1135037413527748780),(790,138546988941399),(791,15436316774),(792,1648386740299874350),(799,3959857172),(800,959370087072415796),(801,139104932782132),(803,55615199843201665932361757),(805,15034138710),(808,1116975180087861289),(812,8322375767),(832,68723637919785),(838,1148541615004549206),(839,4021840609816753848364),(840,70126183868674899044253736),(841,69825901404207),(843,16980582440),(850,16912310364),(851,51132458672198),(853,32946918338680239438708780),(856,140754200363048),(857,9335160511064878801074),(858,1040453574143418566),(860,2150098844510337046312230280282116),(861,846777893941313576),(866,16912711804),(868,15302099044),(870,69827377365021),(872,69827377856572),(873,7859213776699468972072),(877,1148541614937571529),(878,4686036002956609339452),(883,4685968447312394502206),(886,1112490274037334068),(889,1153061708313116862),(890,15301640289),(891,64987621964039613358063668),(892,20771337580030681127386425495774412844),(896,1040457421494190213),(898,70126183868676550190759976),(899,9445777924561389019272),(905,1769950938648330244),(906,1787965337157812228),(907,10133946406),(908,1751958533056086060),(909,1823994134176776196),(911,1842008532686258180),(912,414377899123326996),(917,563003285440184340),(918,3252501),(921,6789185535631103860788),(922,3186967),(926,950370033166598281),(927,3350807),(929,126454307012705),(933,56628405936150),(934,1139511871331786804),(935,611612505554079163135789662260),(937,8597142120531425009812),(946,9408956494009484279928),(947,1769972931565568044),(948,1153061709118496863),(949,1783483730447679532),(950,14499618272979467206722),(951,1819512527466643500),(952,1842030525603495980),(953,1176501089039917271056484411686916),(955,4612140932571314167849),(957,140203236565190),(958,98531217785703672605704233),(959,139653010940109),(960,139649990246487),(961,136347495620661),(962,1148557009174118615),(964,9445881505696973373481),(967,1819512527668027438),(968,3318087),(970,2515281263158786803703400460992540),(971,14942340130748496445506),(974,224307217989731),(975,140204712976574),(976,9372080965826292457557),(978,37782916814587378608283698),(979,8560329651540653170750),(980,119860794826885),(981,136349106503711),(982,140203236565158),(983,3318109),(985,77380403053824954267312248),(987,563005485268770869),(989,16913268860),(990,11879309372),(991,32039854985043497655459884),(997,140752589594829),(1000,129757876101316),(1009,7896165812190323589173),(1013,16980386005),(1016,60480052076566),(1021,2535563671855448907461402672087084),(1028,1013430326977511572),(1030,140204712845519),(1032,69218862368708617372147772),(1040,15435874401),(1044,1071983720276877513),(1045,7859258800048003850292),(1047,69826371182633),(1057,20605184107795874617124120365495451668),(1063,127008962617545),(1064,127008962355252),(1066,69521425950598736859283590),(1067,139103322226893),(1070,1031442526463230085),(1071,572010485164662857),(1072,117112082342021),(1073,454903697760395269),(1074,4095636594410358423596),(1075,8275532635339926829490472726577196),(1076,3910988990995329368068),(1077,1116975180893265973),(1087,77380587624853981290430584),(1090,17614360275001554179405686109613899780),(1091,609138438975003871660595593416),(1093,34088887427113),(1094,9408956492909435781240),(1095,123709353992325),(1096,1108009218089869459),(1097,9408969982263881269300),(1098,138552828133500),(1099,37936372719621),(1100,140204712829133),(1101,2576175536713696800435846708215861),(1102,1135037413527888044),(1104,127008694149255),(1105,83419017873729301931794436),(1108,2150098844208105591415719610859524),(1110,2150098844208105591415721020260358),(1114,2150187976193350061137708989063174),(1115,1148557008301646014),(1116,139104933036233),(1117,5838880799),(1119,86321730297989),(1122,139652204838999),(1129,69825901010985),(1138,127007486189734),(1146,454910295165779973),(1153,1139548159778988084),(1167,8560320698774203703348),(1175,463922444504809545),(1176,572017632325902398),(1177,69827377741886),(1178,69827377741855),(1179,27490542411783),(1180,563009333223923780),(1181,69825297276990),(1182,1148536116574019782),(1183,56629546762262),(1184,9408979023552426246306),(1185,69827377766431),(1186,1144053400016183349),(1188,139652339761278),(1190,8254898198),(1191,117661972529180),(1192,51682885394454),(1193,1121512867863625780),(1194,1153060607123234868),(1196,4161183766),(1197,56629546786838),(1200,1148539965200285846),(1201,69827377725500),(1204,4612140928723895951396),(1205,463922444773285961),(1206,1148557009912430812),(1207,860284847150874779),(1212,17046528094),(1213,123708816728197),(1214,9445746396616426447049),(1215,1076487319165960318),(1216,69827377619015),(1219,1148541614467727495),(1220,213862125658156),(1221,9372085517262259208289),(1222,118210990080135),(1225,8523825246),(1228,3800470679781909323849),(1229,81919253839900),(1230,1112492474402766900),(1231,25994340321632332130861060),(1232,140752589652169),(1234,56630687965263),(1236,1143996227424780340),(1237,262470492037476332793191841836),(1238,1108012517094449353),(1240,1139527816062410804),(1241,623993719446414914264226988207),(1242,7933005284632488460420),(1243,136904768676024),(1245,572013784035156041),(1246,4026966036),(1249,572025878662783005),(1250,70126110207819738898301060),(1251,1153060606586618013),(1252,959379434061930643),(1253,126458200227942),(1254,9335178530960543686844),(1255,5704687645),(1256,55529364168745),(1257,139103657705574),(1259,139103255052384),(1260,46733808001044),(1262,9933226007),(1263,923326994590113926),(1264,139103523487844),(1266,851275997957562420),(1268,8523538463),(1269,8523235366),(1270,118207634505758),(1271,83021986971678),(1272,1040445326731427912),(1274,117111747322013),(1275,69827377725493),(1277,14362001437),(1278,14362574934),(1279,110510986133649),(1280,14362091606),(1282,110513267908741),(1284,16644178040),(1286,1139536614974365860),(1288,77380550686333686760734924),(1289,628943061603883818725048492073),(1290,572013784035156009),(1292,1013427026496077981),(1293,477438192128532521),(1294,1139514621251829812),(1296,4026966052),(1297,126450683011125),(1298,68726255132717),(1299,572010484829143110),(1301,4161183782),(1302,463926291520200745),(1303,486444291267928132),(1304,68916815457832183499653268),(1305,495452590168531017),(1306,69827377856604),(1307,8523259942),(1308,136353804877944),(1309,12839492374438441771036),(1310,64382089098034530724585524),(1312,1148555905367113890),(1313,454914145604223049),(1314,9076816018191838306482),(1318,563009333827764284),(1319,4686036000755170132021),(1320,68725651431484),(1321,563000536661000252),(1323,1564845),(1326,990895282651799685),(1327,129757876101284),(1329,69825297104934),(1330,125354795368545),(1331,117656267702335),(1333,70126147164355522254413862),(1335,17046683745),(1336,3557081110),(1337,954832946501247060),(1340,1842040974185308206),(1344,172881555277442533867509609379640297898004),(1345,70126220946838673094656133),(1346,17047486590),(1347,16912449633),(1348,936828446616682629),(1350,13422567496),(1351,8412674674293281546372),(1352,9335092958719869878472),(1353,68916630976878448095764628),(1354,139648446742559),(1355,125358687879268),(1356,46732801359901),(1357,3557081119),(1358,9298190455675271602273),(1360,69827377766487),(1361,8523849822),(1362,14227873876),(1365,69827377405993),(1366,1135037413527748797),(1367,116558702321748),(1368,139648446742625),(1369,1153045214564843613),(1370,117112082899092),(1371,53332421566486),(1372,9371959420870940672028),(1374,118211795779732),(1377,15033663584),(1378,123151745196070),(1379,3726625148993387438100),(1381,262463237855265752722788368388),(1382,1153052362061488304),(1383,140204713124072),(1387,71939794170730649237487668),(1388,140203236532443),(1390,454910296507842580),(1391,76473265944715673285705885),(1393,314470321470415540720478142508),(1394,631425288912419899384035377314),(1395,12349399175),(1396,959367884894674996),(1397,69827377684511),(1398,1153060607928934601),(1399,77380587633794102684196905),(1400,140752589553759),(1401,140752589668557),(1403,140752589611215),(1405,1153045214564933789),(1406,1153045214363574429),(1407,1121524414547656776),(1409,110510112751632),(1410,905305998405910544),(1411,109960827043871),(1413,69822545518633),(1414,140754200363223),(1415,4685801187111571103467229456957588),(1417,9076843046387410083975),(1418,117112082825268),(1419,1022420481855488052),(1420,1022418281489924148),(1421,69827377405997),(1422,118211795779636),(1424,138551150108828),(1425,108311694327940),(1427,495452589698654246),(1429,563009332753956893),(1430,3173222820734786846741),(1431,14362534021),(1433,56631627399206),(1434,1026944424730042468),(1435,1139540462862303355),(1436,1040455222471213192),(1439,17046929534),(1440,4685860351022981218334),(1443,69827377872958),(1444,1040455222470705287),(1445,77380661402821425928437922),(1446,1135033560404377661),(1447,21104029996758301810123584488713207838),(1448,572025877991768095),(1450,563017030140862524),(1452,1108007568553976006),(1453,9371972920119111884869),(1454,5838905375),(1455,14361993246),(1457,140202833838287),(1458,1139511872741154868),(1459,314468809685929193284022075410),(1460,1148536116775346377),(1461,1008924524165496928),(1462,8523595835),(1463,56826302378620841930293300),(1465,68725584339004),(1466,69825498669118),(1468,60480052568105),(1470,5838979091),(1473,463926292795433001),(1474,70126220933327874010636341),(1475,1040491),(1477,68727664844845),(1479,1130521714037350462),(1481,56631627399209),(1482,14362001471),(1483,123709958095055),(1484,1139527817807241268),(1485,9150413809213103980664),(1486,138548934516756),(1487,136904567431383),(1489,47832111587335),(1490,14362476630),(1491,562979093835259945),(1492,139103656788055),(1493,8389484636),(1494,8389361723),(1495,69823015288863),(1496,9408965508355497582782),(1497,2576175535806227546357594954498079),(1498,9150242665829321703544),(1499,1148557009711014095),(1502,140202833797265),(1503,1040453574143418569),(1504,1139538264174731440),(1505,1139537164662710374),(1507,216195324652363781),(1508,1148557008100319422),(1509,905318643394551944),(1511,138546787311669),(1512,68725651152941),(1513,68726255427661),(1514,56631425687559),(1515,118780872928278789386240038),(1516,94294533977179900340212753463208008966717754380173316),(1517,9445881510652964102334),(1518,1278049),(1521,16979255326),(1522,59380540940356),(1524,1157563659410940060),(1526,262463237744544753136515039236),(1527,1918587496001439842308),(1528,963856090553565245),(1529,1148544913740849353),(1532,563005483322286121),(1534,4501496501875354517541),(1538,22542538678277),(1539,8560329699926614810769),(1540,1148555359436914878),(1541,1040449725718405270),(1542,69827377405981),(1543,26391030702085),(1544,55531042119757),(1546,123153825923159),(1547,1918587497101152796676),(1548,1044949476249747591),(1550,8449599697538193727694),(1551,2535563671855190644012429787316228),(1552,101165606961204),(1553,1071983719337238694),(1554,123709756710964),(1557,68725181653069),(1559,9335092958719668560078),(1560,968387732828618887),(1564,9408879931166014644374),(1566,77078171553884201188122744),(1568,463918593730748447),(1569,1139540462862303419),(1570,56631627472937),(1573,1117012568382709880),(1574,8412674679794329354372),(1575,1026937826451808308),(1576,1153060608197230779),(1577,1040449725718405255),(1578,139647641436191),(1579,76472970819349935096955080),(1580,122408425186410819356295234),(1581,1139536614906896436),(1582,15301640255),(1583,140204444549335),(1584,70126220825214540153864254),(1586,10134478901),(1588,118207835955252),(1590,851249055224471620),(1592,66498779337645338905329716),(1593,968391031362986036),(1594,140754200223796),(1595,1139534415213010996),(1596,1148557008569606196),(1597,56628070391844),(1598,8523395679379461947524),(1599,9408974512256620175567),(1600,8117490733720443977873),(1601,959367887646392372),(1602,120960709206068),(1604,1121523864859607092),(1605,563005485335814217),(1607,118209849221172),(1608,6912622639),(1609,55615199843208263807606836),(1611,76776124305164667068350516),(1614,140202431144134),(1617,139102516387987),(1622,454910296508121096),(1625,8389042212),(1626,136904768675892),(1628,141304223744096),(1629,1044961022799355956),(1630,12349243527),(1631,950360687451996212),(1633,8228180198764080906376),(1637,9335169515514951745656),(1638,10219973647878851231810),(1641,120960709206212),(1644,454914145604149268),(1645,140752589668553),(1652,633901772974222060485586952245),(1653,9408884439714182586569),(1654,1000287592003346619396503273478),(1655,1153061709118496990),(1657,3557138452),(1658,10773132750418941878293),(1661,14228357204),(1666,17114800329),(1667,116558702215199),(1668,1148544913002610895),(1671,8523825262),(1673,1108007568553951367),(1674,122608030015634),(1675,10067542025),(1677,1108003719927611527),(1678,1139538264443338916),(1679,454910297112125460),(1680,8523235350),(1681,8523259926),(1682,29140413816852),(1684,139102516822173),(1685,139102651064477),(1687,1031444175731146949),(1693,123709488226439),(1696,9932300297),(1697,8523317296),(1700,1108007568822427783),(1701,68726725247029),(1702,68723033915428),(1703,127008023060627),(1704,14647102120587555913734),(1705,120960709206173),(1706,923334691171475592),(1709,9150634525732254580777),(1710,8560329696078257004680),(1712,6308945939),(1717,1044958822098567304),(1720,12348219413),(1722,140204712960220),(1728,1148557009039925468),(1731,123709823778911),(1732,70126110207819738898407560),(1736,981902380739707084),(1738,2150190453584290749503065928286212),(1739,69827377766453),(1742,9408911461862038323398),(1743,589329584920792348176835461254),(1745,1148545463832068262),(1747,116556756082772),(1748,8781690632659889864870),(1749,1179745),(1750,463922444504735785),(1752,563003285440069692),(1753,51682885484566),(1755,563017029805056045),(1757,9335088447423123341340),(1758,563000534983090213),(1759,563000534513369133),(1762,140754200477897),(1763,1013406682913554568),(1764,1139547610023649464),(1770,1067474072261730452),(1771,9261373532570748764310),(1772,631423777755100336306609701014),(1774,55528894308372),(1775,572025879535558743),(1778,56630687899679),(1779,311994441502525245713119985710),(1786,1153060607929049303),(1790,140752589668497),(1791,1139534415213011092),(1792,140752589652173),(1794,1013427028240867476),(1795,123314344747336099095494722),(1796,9408884439714182652111),(1799,828743700128710672),(1804,140203236565127),(1809,1010196854899879905402200621122),(1810,20771337597365468786936038550950920238),(1811,1144032512986611838),(1815,8302025739445052874814),(1816,5838782483),(1817,563017029335531597),(1822,14315123789751604518916),(1824,139652338819167),(1826,15034122324),(1827,1148554808405721172),(1829,1153045214564819101),(1830,68727664771117),(1831,10256777048638680711186),(1832,122060220211335),(1835,68723637919792),(1837,139104932921559),(1838,1116979029250982008),(1840,252559716987521837668862312452),(1841,563005482315694121),(1842,68726255165481),(1846,17614218278324869805420976600061706248),(1848,9445872507302469804233),(1851,140204444295352),(1853,69825901010991),(1854,454892702778335252),(1855,122060220301447),(1870,68723436593188),(1873,9999654948),(1876,9076870068535266394247),(1881,12349235336),(1882,56629010014249),(1886,69821538754582),(1888,56628070391816),(1892,69825901150249),(1895,8389484597),(1897,572024229798355023),(1898,212949263467218831024366600196),(1900,1842030525804879918),(1904,2150175606465360032561456914800686),(1905,1044949476249747601),(1909,8389042196),(1910,563005484866117705),(1914,454917444138770437),(1915,463926292795170823),(1932,8389492795),(1938,9740317759665520820228),(1943,1148544912062988454),(1944,16912310325),(1947,29140078370836),(1950,1139536613296603300),(1951,2951807851952473432101),(1956,46732801286149),(1960,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751606 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1c2a9870304b5 0x236c6f28836825b 0xc46388e10986 0x40c0dd893e8007) (w 0x189c5d8413d8726 0x83633984b28377 0x20340b683c7001d 0x5b634386a90df6)) (q (w 0x340b68f3109f1 0x86a12dc00317ba 0xdf46488eeb0b7e 0x5cc24e825b11fe) (w 0x3ec120421b84fa 0xc1a8821a8483 0x26f406182d68437 0x20520a6c14d0d16))) (q (q (w 0xbd417988e902da 0x86c001814d001a 0x5b60358a00829b 0x53410dc06b11da) (w 0xdf60ad894e84b7 0x117c04287070849 0x96c00187030be6 0xf1e5ae883684b7)) (q (w 0x352a261c5611b7d 0xf1c46d44f98c1a 0x5360a6825b078f 0x9f419b84c30625) (w 0x96e7758cb3004a 0x6a19bc3d90d65 0x43c0868691033a 0x66413944c38582)))) (q (q (q (w 0xb04261811e8333 0x53400185f3010a 0x19e420742738436 0x103e2d2859f06b2) (w 0xd4400144c38c16 0x2fc4595435184e6 0x7fc1e9450b929e 0x117c38184971ad6)) (q (w 0x21404d88ef0be6 0x9cc1a888f100d6 0x7fe0a6800300d6 0x9ce2758a510e55) (w 0xd46529835907a9 0x3402843d585f2 0x144e13781fc80a3 0x148604282c11841))) (q (q (w 0x7e2001c14d0006 0xc683414d8e0a 0x1a42001c1ff106e 0x3a02fc1f900be) (w 0xb9426141ff8aae 0x17241d6825c8987 0xc9a02bc0570b8a 0x120c52943278dfa)) (q (w 0x47a291ca4d0907 0xde418f447188e2 0xe8c2f080850466 0x35d20e1c5d30386) (w 0xc0456242339522 0x1eb40d585db073a 0x2b32119c0030466 0x1bec273800f0b8e))))) (q (q (q (q (w 0x176c31987bb101a 0xd8429143018006 0x3b3c1e288cb11fa 0xbd413e8cb31dd6) (w 0x8ce24e82330602 0x5e418f8c9d0f51 0x308c0f085db010a 0x2fcc33b83a30c66)) (q (w 0x86c00182330603 0x8ce22c800e8437 0x33bc33883851c12 0xf1656c87030aa6) (w 0x1dec1a884dd0931 0x1e921a8c7031c32 0xd4447783610906 0xbd46598eeb02fe))) (q (q (w 0x1ac46482ef112a 0xd4613e800d078a 0xd4429b82771749 0x176c10d83c500d6) (w 0x24e210dc00d0006 0x167c2d0860b06b2 0x3a1a8c581033e 0x203437d80d909ce)) (q (w 0x85c14382aa8907 0x21440cf81ed0076 0x12662ed800d0b02 0x21a1a8c5d506a1) (w 0x139e34286330906 0xb0437a8c931519 0x139c18084eb06a2 0xd46001821b001a)))) (q (q (q (w 0x128a1f1c21b07c5 0x368c6ce81c113ca 0x7ea251c5db0c66 0x7062ed826f0382) (w 0x674164812918d1 0x6640e08733042e 0xe241d68cad00c2 0x191c40c80e90946)) (q (w 0x241c2ed86d90582 0x23f434286330906 0xc10d88cb07c6 0xc1808351001a) (w 0x85c14582c883f7 0x213c38081ed19d6 0x1b642c08851033e 0x7860f085db0d0a))) (q (q (w 0x7ec25281fb02d9 0x1c0c5db80e082db 0x7840f1849881c3 0x1a1400687ad0812) (w 0x52c28541e195b2 0x1164327860b00d6 0x8dc16f82d90e06 0x193c1f8889d0792)) (q (w 0x1164566822d070a 0x22540f08c7f001e 0x2b6438183c501c2 0x1a1400686330bb6) (w 0x52e0b6821b0006 0x2624394416d9c8a 0x2dc01280d50b1e 0xc9c1e340d5831a)))))) (q (q (q (q (q (w 0x6360a5816d0006 0x5b40a582f504d9 0x52c0c688e9078e 0x176c1e28e44831b) (w 0x78e0a5800d0006 0xaec1c2876912a1 0x3644083832308b2 0x7840708c7f106e)) (q (w 0x1a140b68ad90e06 0x6340f188db0bb6 0x3860a5800d0006 0x1bc20a5c5ad11fd) (w 0xc6407d83891bae 0x1a1c75a874b0f12 0x19cc1c4816e82db 0x5be34384b7096a))) (q (q (w 0x5ba0c6c0c90025 0xd9445441e181f6 0xa5c2428f3e83c7 0xbb434f8b5483f7) (w 0x256435c888a8437 0x24dc54d8323035a 0x18846c0422d84fa 0x1fc418c81ba846f)) (q (w 0x1caa0ddc1b5057e 0xa2468a426d982e 0x10fc007426f850e 0x5ba164c6730d5e) (w 0x56c40e81b50e2e 0xc2c2e8416f8646 0xee58b803a85b3 0x6ea176c2871489)))) (q (q (q (w 0xe2410641bb83c2 0x6ee34387890376 0x199a0f0cc0f0bf1 0x15da106c28508da) (w 0x1bf4576845f0d1a 0xc2e5e381da8603 0xc9e2ca89ff1069 0x78a1a8c2f70b21)) (q (w 0x75c0c0876b067e 0x1d2c0da80410bfe 0xc8418d81731d82 0x1e7c42341819e92) (w 0xc640708181107e 0x3640ff41818646 0x1a1c37d8bc9101a 0x340c0808703c7))) (q (q (w 0xffc34741818632 0x1edc14d8db1174e 0x38f20ffc2f504fa 0xbdc6de429b9312) (w 0x6d40eb80210536 0x13f46d8429b9d82 0x1f1c19f83c589d6 0x1adc27586a51312)) (q (w 0x20fc3d6883c878f 0x1b1c11281d70356 0xc8c14d83c705ee 0x7fc35b84eb0d4a) (w 0x38418d83210302 0x60c77a8bd88537 0x2de4622857d1666 0x1479243c7836a))))) (q (q (q (q (w 0x5a42c680d303ba 0x1b46d886c7181e 0xcfc394872309d6 0x13ac35280b11312) (w 0xa6c1a881730d6e 0xc840c081ff09d6 0x2d7a002c0e10636 0x123a002c0050646)) (q (w 0xaf2036c897181e 0x36c20c0c285015a 0x78a013c273004e 0x241c47686fb00fe) (w 0x16fa03fc00d00d6 0x228c2474005800a 0x21a0eec3611486 0x5b62a9891b02da))) (q (q (w 0xfd43478ab30d7d 0x2de441f429b88b2 0x1abc007816d0536 0x1bc431386330d32) (w 0x1a1c45b85530de6 0x20e407083cf0e06 0xc64191831b0642 0x2d2a0b6c00500d6)) (q (w 0x2e5438186870aa6 0x14035816d0432 0x82a002c00d0632 0x9f45158b2d1cfa) (w 0x5b6070806b010e 0x1e7c0f18eb5107d 0x3403f816302da 0x9b203fc0e1000a)))) (q (q (q (w 0x3b040da80410b6a 0x20d2105c4eb00da 0x2b5c10cc83d0162 0x30e434c86bf0c16) (w 0x82c41f86331812 0x1a94036886901f6 0x5cc343816309d6 0x1fc17c82f50d6e)) (q (w 0x9b600280e1068a 0x189c1c480fb1bb1 0x6d414e81f1057e 0x65c47e429b8d0e) (w 0xab20cbc1d712d2 0x65c1a8c17f01d2 0xf2c33a8bf31196 0xa6c47f86331812))) (q (q (w 0xbd4172826d1032 0x3841a2807f05f2 0x6047274197800a 0x1cfc1c18279035a) (w 0x11041f086ab1356 0x48c19381050162 0x234434814501f6 0x2104036856701d2)) (q (w 0x1ac0b184eb17ba 0xba417a82e502e6 0x4161fa8595068a 0x3f460b8bed0e41) (w 0x137403688690206 0x206441d80e91902 0x165400781051202 0x65c29585590aae))))))) (q (q (q (q (q (q (w 0x1fc17a82f905d2 0x384002834505ca 0x6345f6407f82e6 0x1a940b98a2b0436) (w 0x20fa091c6b709d6 0x1e146778627053a 0x65e37d86a901c2 0x155c5ee89c7001d)) (q (w 0x65e37d880d032e 0x9b63d68e190b2d 0x82c41f8c390432 0xbd40b481730d0e) (w 0x65c0b684eb0d4a 0x3841a282e502c6 0x3a105c0fb000a 0x14ac2ac8557020a))) (q (q (w 0x1a9403688690416 0x58c0cb816d09d6 0x3841a282e500fe 0x1bec4834105800a) (w 0x5fc1564117822e 0xae40b6c1d704f6 0x3f4434420b836a 0x232c11c88630322)) (q (w 0x2dac16f8275042e 0x24041728a5d0292 0x2fbc66c88ca8323 0x3ec07e810304ea) (w 0x64426e806d10d2 0x82c47f826d11fa 0x342ca8a5701d2 0xbd448082e500fe)))) (q (q (q (w 0x45c17c881905d2 0x41400280e1068a 0x19520c8c1051076 0x32040a2841512de) (w 0x3c074845d011a 0x155c375859514ae 0x20640c886e90ab2 0x41408b82f505f2)) (q (w 0x14006834505ca 0x1ac32580e100fe 0x192c0b1819680ff 0xbdc1788117010e) (w 0x14070834505ca 0x2e9a03fc07f00d6 0x134423b410584fa 0x2bcc16441458e06))) (q (q (w 0x154c3818cef0aa6 0x272a0a2c07f028a 0x3843138633053a 0x75c13d83508323) (w 0x33320cbc1b50572 0x232403681dd1dda 0x2d8c5e989ad09ba 0x364447786710832)) (q (w 0x1a1456c826d19de 0x392c37981971396 0x395c47981730e06 0x125c44a8bf105f2) (w 0x644035834505ca 0x1403f80e1028a 0x16c40748c8080db 0x1a3441c851502be))))) (q (q (q (q (w 0x22545f88e5700da 0xd140a282e5092e 0x16035800500fe 0x1b613c8e330d1d) (w 0xf1203fc4070715 0x2eb438c87c70686 0x1bac19b414589d6 0x78c06c8483001e)) (q (w 0x64604386fb101a 0x38400283411d69 0x2454116883e832f 0x3840b98f49032e) (w 0x120c31d8a1c832f 0x21c0eec687040e 0x20f20cbc00d032e 0x5cc116883f1436))) (q (q (w 0x2452105c0e11e92 0x17ec2fe890b0606 0x64407080050416 0x3434381970b06) (w 0x1d2c6b889bc8323 0x65e172868b039a 0x81c0cb8c790395 0x2f5a0cbc06b01c2)) (q (w 0x18c477a87cf110a 0x23bc6228b790afa 0x23cc44a81b5032e 0x98c133819111e2) (w 0x3840b980050db2 0x8f40ff419180d6 0x2f447a4821b0246 0xf1c410412389d6)))) (q (q (q (w 0x98c0a28bd30162 0x2f4435b86a502e6 0x384002812309d6 0xa0c03640b18db2) (w 0xa0c3fd865f0cca 0xa740f882b90846 0x6d448081730b7e 0x1e5a036c267072a)) (q (w 0x2f4c62283c71dda 0x6d41ca813100da 0x644058890111fe 0x3840b980050db2) (w 0x2f44131814480db 0x1e7c54340b189d6 0x51603680e104da 0x1e7c24183190c05))) (q (q (w 0x2cb20c8c6330d0a 0x27446ee822d067a 0x244404381731e92 0x340a281911242) (w 0x384035806d000a 0x38408b806b1402 0x34c0568868822f 0x5a41a18273004e)) (q (w 0x2eb43b5872d0682 0x2f4435b86a504c6 0x384091802789d6 0x106a056c117000a) (w 0x7bc7768e2503aa 0x34e5e9826306c2 0x32cc17a85bf07dd 0x2b407081170247)))))) (q (q (q (q (q (w 0x1abc2ab8c08828b 0x9b456b8617001e 0x1e5a0c8c6330176 0x73c0ea81310836) (w 0xcac15e419786c2 0x74c03181810572 0x198c00f80010836 0xd840cb859315ba)) (q (w 0x2404455806b0b4e 0x13dc2718bd304ce 0x17642318c068003 0x40cbc8cb003f) (w 0x9ac3fc86330d0a 0x5140c888fd000a 0x1b408b806b11da 0x65a000c0ad01c2))) (q (q (w 0x64447e800101a6 0x23b413587f9028a 0x45c05688ab1202 0x1b400280e100d6) (w 0x1b6006812c8003 0x1c0c3198ad907c9 0x6ec3fe40ad840a 0x154c0708703177a)) (q (w 0x384000800504d6 0x195420a857481a7 0x17341d4800f08b2 0x1bcc3388a4104aa) (w 0x18cc56c8cef015a 0x1c0c130800d01a6 0x42a98687000a 0x15dc22d868c815b)))) (q (q (q (w 0x1194381806b13fa 0x14070826b0b62 0x2a94000c0ad0002 0x1fd2002c00111ba) (w 0x14000815f177a 0x37f2056c001106e 0x57c3fa80050e06 0x116c40a40d38002)) (q (w 0x15542a78d9102b6 0x1c0c0af87f501a6 0x2b441b8001000a 0xeec00740018002) (w 0x16319870315b2 0x3c436580530ded 0xb944e64053990a 0x124c0618411137a))) (q (q (w 0x2562056c519156a 0x4f47758cb30a96 0x32ca069c32302b6 0x3a070ceeb0b1e) (w 0x20344a081178a0e 0x211a096c6871132 0x17046d54145883a 0x5c086801b17ba)) (q (w 0x2d6425b8d1300b2 0x64600084750d0e 0x65e41d855b0361 0x127400084810322) (w 0xf7c11283a68377 0x6ac12541cb97ca 0x3ec4ac8a710632 0x1a1c31e83a9097a))))) (q (q (q (q (w 0x18120eac00108ea 0x152412189b51392 0x3cc0ffc00d16d2 0x1a1c0dd80f38966) (w 0x367a103c00108ea 0x29c418c81ab0796 0x131c25b80fb0576 0x45df84750d0e)) (q (w 0x176c31981d504fa 0x10c42934207840e 0x3e40ff8c710512 0x344c2598583136a) (w 0x11d4343807318e6 0x81c0dd800d025a 0x1b4c2e141bb8002 0x11d426380f10582))) (q (q (w 0x410381bb177e 0x6ec38182fa8377 0x1abc51841bb8002 0xc640c881d51812) (w 0x3bc42e80fb12b2 0x344c25b810d0036 0x3cc00084750d0e 0x3ce00084750d0e)) (q (w 0x3cc48381230375 0x3ce0068001025a 0x5a41d48433100d 0x6c4ad8163107e) (w 0x344c1c480fb021a 0x1a1c5ac8c85096e 0x6ec079800108ea 0x3c68488fe8247)))) (q (q (q (w 0xe2428480fb12b6 0x3c425b8ab51586 0x11d43438b59190a 0x48c00080f30376) (w 0xc6445b814481e7 0x3cc0be80fb12b2 0xf5c62e41238002 0x101c00d80ef10ba)) (q (w 0x3cc23a89870376 0x3ec09189590002 0x48e00080f302fa 0x2eb436481cb107d) (w 0x101c00d861102de 0xd641ed83890db2 0x3c21f8419157a 0x6ec5d58501156a))) (q (q (w 0x261c07c849509ba 0x11d4079868716b2 0x37fc043800d0002 0x1a1c5ac898701f2) (w 0x4079812308ea 0x1aa405640f3801a 0x423a87bb0002 0x15642ab800f0aa6)) (q (w 0x3bc00d40f981e6 0x3c28c8c8481df 0x407985590aae 0x27b207cc0f9010e) (w 0x1fa4403886b01ea 0x3bac0b583230186 0x1204345816901c2 0x407985570ab2)))))))) (q (q (q (q (q (q (q (w 0x3cc2a98481032e 0x3d607c8001093a 0x3e623a80f11569 0x15642ab800f01ea) (w 0x2062079c00101e6 0xbd417989071a56 0x17cc042837081eb 0x49609288ea8247)) (q (w 0x11f408680db09b1 0x5161928460825b 0x26f20b7c0f314dd 0x2cb42538249116a) (w 0x28dc19280470dca 0x2db413e8d211682 0x3cc24e856112f2 0x12740a2404782c6))) (q (q (w 0x2e1c023885f02c6 0x924372404782de 0xa4389417d8666 0x393c5968737091e) (w 0x63413e817304a6 0x2a940238a8c8323 0x65e0cd8ade808f 0x3cda0cdca1311b1)) (q (w 0x18a45718e0705aa 0x77a0ddc4e909be 0x181c19f865f03f6 0x15940dd86e50dbe) (w 0x7620ddc56116da 0x21220dbc063036e 0x72e0798925045a 0x7560238f4902e6)))) (q (q (q (w 0x74423985650959 0x15845a081bb0dca 0x2e1c1928163146e 0x5cc24e81d51616) (w 0x6ee27484df008e 0x5120e5cf490395 0x72c5c3816310be 0x11c0dd8173093a)) (q (w 0x37741b6848a828b 0x222c596893b0f1e 0x3d2411683250ac2 0x5cc24e84e91616) (w 0x6ee07988d911a2 0xc9444582531595 0x6ec0c681cb9616 0x3d2446880f311b2))) (q (q (w 0x516023814502e6 0x105a0c6cb870395 0x17c472d41bb8bea 0x18542c081968397) (w 0x4e20cbc00d0bb6 0x19d436a41cb8396 0x250444c888c83ab 0x21920efc00d0d0e)) (q (w 0x155c1aa41fb847e 0x34406896d0c12 0x13746a98bdc83ff 0x81c2758aa4840f) (w 0x72e0e58a87040f 0x4e4105c5d71041 0x23a40ff88ea8433 0x86426e88d31aa6))))) (q (q (q (q (w 0x86e0e582070272 0x8f672d85e314c9 0x178c4db8be91619 0x28b211ec23d1222) (w 0x23aa11fccd306b2 0x7fc11f824391a6 0x92411f88e88493 0x72c26e821b047a)) (q (w 0x86e10c8139040e 0x396c2f188d30335 0x175c26e859903fe 0x8fe0da839c847b) (w 0x4e410c821b047a 0x23fa0e5c1cb040e 0x126c47e42079786 0x1c2c17d42199212))) (q (q (w 0x1c2c4be83b08437 0x79c38585790466 0x8ce17a8bae83cf 0x2a6a11ece01001d) (w 0x175c0a54249836a 0x9562f885a28497 0x79a125c1cb0496 0x92442441e789ba)) (q (w 0x79c1254273923a 0x166c759801a83cf 0x2422125c085140a 0xbea13ac8ff11a6) (w 0x11943d542798e12 0x1164095429b8ae2 0xa76384887f0ae6 0x45404c82050071)))) (q (q (q (w 0x2346aa8019014a 0x26613082328073 0x26400c80391735 0x1eac4948845011a) (w 0x24ac4bd845909ca 0x21142a885530256 0x66422829b053a 0x79c26e81cb120a)) (q (w 0x37d416e800e8073 0xad204cc70910ae 0x28201cc1e70072 0x23aa00bc059002e) (w 0x10e466140a18f42 0x15342a88c1c822b 0x79e03d84e48397 0x81628d8509001d))) (q (q (w 0x77e4068ccb03bd 0x1afc235835b0d55 0x85a119c489091e 0x3450e4217801a) (w 0xb2600683ea8537 0x31f216ac00d1479 0x340b042dd801a 0x23e006808e82c3)) (q (w 0x1cf205cc00d0171 0x3457242df801a 0x30600680c085e7 0x277a138c00d04e1) (w 0x3450c42fb801a 0xc6600689b48607 0xe1206cc00d01b1 0x342414327801a)))))) (q (q (q (q (q (w 0x78e00681e28657 0x262006c00d03b9 0xb3a0e5c50f0396 0x77628b82790e12) (w 0x16f2199c3a31505 0x32e13e80c50196 0x5e204bc635012d 0x3cbc64e86771896)) (q (w 0xe7c2124179872e 0x3f438a4337889a 0x3bac494433d8206 0x397469d80ff053a) (w 0x139415a81190186 0x57c400808106a6 0x11dc4954081856a 0x2060408844853b))) (q (q (w 0x92648c82491089 0x924040c08104d1 0xcfe2888d528493 0x10f46d482570389) (w 0xea42a883ab0683 0x20400c80ff0c6a 0x6612482b504d2 0x2062ec83a302f1)) (q (w 0x29ba0bcc5ed0591 0x6ea124c20b11a6 0xbd43bb42c98d06 0x7d40bd81fc86a3) (w 0x203444c800e82f7 0xd4e555891a83eb 0x9d2124c24904a9 0x18ba13ac5d70436)))) (q (q (q (w 0xd5646985d7040e 0x9241aa89f70585 0x2e7c0cd435584aa 0x9d41aa88eb1212) (w 0x66e2eb824904aa 0x8fc0b18e631079 0x7d42f8882104fa 0x66c0f5849b18be)) (q (w 0x12fc40d41f58bae 0xa3c3138b7911be 0x102c28f85e905ca 0x1a0c40681ff001e) (w 0x175c0f5849b0dfe 0x1bd41a8823e84ab 0x16cc24d81f504aa 0x52a0fac20b0336))) (q (q (w 0x52e2d985d70436 0x147c56380cf1031 0x3c465821911ba 0x1b6440681ff00da) (w 0x175c2d9814b03d6 0x126c23b88fc80db 0xb0c17a89d10bae 0x66c2d981f500da)) (q (w 0x33e34181bb00db 0xb0c2eb8aab04e5 0x33c03682490b32 0x6403685ef18be) (w 0x55436040198072 0x1b6a01cc69b12c6 0x37c077406d8a22 0x1de03b8bb4819f))))) (q (q (q (q (w 0x37e00c878311ed 0x3be12884351511 0x1c0c3e587651bf9 0x26840938cda8297) (w 0x55610580de824f 0x20f20cdc27d1881 0x10bc47541eb80e6 0x6472041f591be)) (q (w 0x2364039891283ff 0x8662c588ac8417 0x247446786ff1b89 0x26ec018421b8bae) (w 0x27a441f423f8032 0x652124c5d7123a 0xc406f8249047e 0x2854470423f8032))) (q (q (w 0x16cc11f42498bae 0x2adc3df425181be 0x2a3c00d42558576 0xc40cd883c84e7) (w 0x9440aa849b0032 0x85211fc23f01be 0x8fa13ac52d0a62 0x94400c80311706)) (q (w 0x1a5c06f423f82aa 0xa3e316892c84a3 0x94600c803104a2 0x7f402f864d0849) (w 0x2a8c01588d9010a 0x17c42eb82c70d62 0x8fc0ff825101be 0x262a0ffc0df0b66)))) (q (q (q (w 0x234c46c88b90cda 0x8fc0ff80df02aa 0x55600c8031051e 0x37c2eb83531239) (w 0x365c4e8820a84a3 0x7fc11f815505ea 0xa3e3548aee82ab 0x23341478e6511ad)) (q (w 0x19fc24d8d050436 0x37c0aa86d90dfe 0x23820aac1ff047e 0x86e06f85d70486) (w 0x2b3c46f8e651129 0x55457f821b0936 0x6406f823f03fe 0x640d384a482ab))) (q (q (w 0x1fac16141ff81be 0x86e00c84a501be 0x9440cd88d31091 0x86c35b80190062) (w 0x136a0cdc15503fe 0x3c1ba850109ae 0x1c2c0cd87cb0afe 0x37c00c8155094a)) (q (w 0x237c24d88ea8337 0x175c4708b8311a6 0x37c0d380190062 0x2aac4e881f483ff) (w 0xb0c17a81ff118e 0x66c47081a70922 0x37c2eb8155094a 0x64018806b0032))))))) (q (q (q (q (q (q (w 0x37e04281208033 0x246a0aac06b0061 0x24c40b419b93a6 0x343c49241f5904a) (w 0x347a0ffc6010bfa 0x11c46d421b8cba 0x23c211fc01911ba 0xb3a121c91d01e6)) (q (w 0x23e2128c7091522 0x2382147c92d01e6 0x2402161c019028a 0x2122167c5fd1bbe) (w 0x24221a8c83901e6 0xf021a9c8ed01e6 0x3cc492435588b2 0x55c596435b91e6))) (q (q (w 0xdb61928d231326 0x56617881591a85 0xcb474e856f0575 0x2e3c05642f184fa) (w 0x11d419281cb18ae 0x94c1b6854a815b 0x348c6068eeb1442 0x72e17a869b064a)) (q (w 0x196c32e8999183d 0x36fc223818b0d4e 0x16ec6798a210202 0x40617e838f04fa) (w 0xd1405187150401 0x946ca806916fa 0x16ec6488eeb1966 0xbd4035817304fa)))) (q (q (q (w 0x13bc7a883bc80d3 0x17dc22340a3888a 0x4061c7827d0202 0x45a0c5c0bb185d) (w 0x9b45ed41178a32 0x2072100c70309aa 0xa5a103c91b040e 0xb4c51b42fd97fa)) (q (w 0x3cc47742d3864a 0x14ac630432d9226 0xc9451b8b850356 0xdd6116835086e3) (w 0xe0e464806b118d 0x25221c2c65911e5 0x196c21043958002 0x2e1c687813b0dca))) (q (q (w 0x774466413b864a 0x13446441dd9026 0x24241f988ea809b 0x23ea1cbc0f311b2) (w 0x275c02680930602 0x13600c8397072a 0xc0646480f311b1 0xe7641380f3102d)) (q (w 0x388a1cfc00111d5 0xf746db43a789de 0xff43068be48757 0x1b45b184668763) (w 0x1b612385111092 0xbd410c4247900e 0x17841d183708433 0xf060ac813a8777))))) (q (q (q (q (w 0x1d46b58b4906ed 0x125c47c40758be6 0x5cc1cd4377894a 0x25c158823c878b) (w 0x33ba1e4cdf5078f 0xdec1454327864e 0x85c26380cf0036 0x2ec0d0845108ea)) (q (w 0x686344858103da 0x2124064832308a9 0x1b9422c8d8683db 0x51c2648627001e) (w 0x6ac07d88250b8a 0xeb451b8d231532 0x23a4192827d06e2 0x2ec0d08251051e))) (q (q (w 0x94634480190b02 0xf4a145c529040d 0x3a1e5c9f10896 0x23ec0008ad90246) (w 0xed404283cb0736 0x23c42ed81730032 0x221c44785de8797 0x1a143198c7f001e)) (q (w 0xe6c47d800115b2 0x6417a89bd0186 0x1adc47885db02e6 0xf3e25283770796) (w 0xd5e2ed808506ad 0x33c6ff8e050d89 0x34921eec475098e 0x9f40b9815b0196)))) (q (q (q (w 0x1ef2065c32504a6 0xf862ee8bc105ca 0x209465682fb1a2d 0xf8446b891111d2) (w 0xeb40a3800f0196 0xdc407d83890752 0x1a241e283dd1a46 0xd120a3c3570bb6)) (q (w 0xc8c54d82530476 0x288405b818f1092 0x3cc0b982f51dd6 0x2de00c827d0446) (w 0x2dc1478cb90791 0x640a3835b065a 0x32c10340b7879e 0x51e00c82430396))) (q (q (w 0x8c40be40b7816e 0x20ec07e8e610e3e 0xd841de83691822 0xe8c69588cb047e) (w 0x94c48388190712 0x28dc0658d2306e2 0x24040b983250736 0x6447f83530bb6)) (q (w 0x2de1e780b711fa 0x5f62278555064d 0xe6c47d84d50e06 0x23c41bb85d50796) (w 0x9420c7c0b702e6 0x2dc2ea81c3078a 0x7b47754207831e 0x9f40d088eb05ea)))))) (q (q (q (q (q (w 0x17540e1820704a2 0x640c780f3028e 0x51e05b858502e6 0x63e0b98a67149d) (w 0x34ac0668a91032d 0x28dc48388190356 0x16042ea81cb0196 0x23fc34483530386)) (q (w 0x640a380b7094a 0x11e4404800e816f 0x48c03a80cf0742 0x1d604288a11672) (w 0x2dc04983c50c59 0xf144a28894819b 0x1b6405b849d0247 0x1d41cf4147819a))) (q (q (w 0x28c203ac01900d6 0x3bac44380c30cee 0x2b64342863318fe 0x22ec03a8849108e) (w 0x24c13e849d0bb6 0x1c0358147073e 0x2e7203ac019016e 0x120a3c0c301d6)) (q (w 0x654002c70302fa 0x1c03a80cd0baa 0x48c4754075816e 0x6403580750002) (w 0x2dc51180b7093a 0x3360b1835080eb 0x3bac06a82ff04b5 0x35603a8cb305fe)))) (q (q (q (w 0x24c1088f31108e 0x48e24085a700ea 0xd440bec16300e9 0x642d38123032b) (w 0xa5c2a582988247 0x68623a8428832f 0x914372852b1c82 0x2e1c0cb82e705a6)) (q (w 0x5a40ac89eb04a6 0x169c03a895901f6 0xc9436c827d0902 0x4240cb41238246) (w 0x94189410984fa 0x7b613e8299052e 0x640008aa11189 0x81c0c788fa840f))) (q (q (w 0x48c2d380750002 0x86c477418f8032 0x5fc16982a70526 0x8fc1718b410c7e) (w 0x58c0ac87a704a6 0xe0c1c28949064a 0x42ed818f112a 0x48c2d380750aba)) (q (w 0xe5400c418f8032 0x24c2103c1730736 0x64431f82d3048a 0x27ac3d388db165a) (w 0x25240be832502b2 0x63c2f08207070a 0x48c00085a700ea 0x6520bec01904fa))))) (q (q (q (q (w 0x642d3817d093a 0x5f41dd8046831f 0x642d380750246 0xe9c27c4123831e) (w 0x14c429687710f2e 0x3840f6831b0772 0x324412d822305ea 0x35417f827d02e6)) (q (w 0x38624080931e62 0x379a0bec5630a05 0x11bc22989a5088a 0x5f44978a3302d6) (w 0x3840cd88d71922 0x9f409181731e62 0x404034417d8126 0x3cc403a8b5d106a))) (q (q (w 0x5f40498bcf0126 0x15ca03aca0100d3 0x10c37e82370d1a 0x23b447d88f9018e) (w 0x10c06988388087 0x90c180848100ea 0x10e00c812300d2 0x48c48d891501a9)) (q (w 0xeac5d6824080d3 0x5cc345814105ae 0xbd400c89bd018a 0x28847988025048e) (w 0xbd40a389bd16ba 0x1294240809300d2 0x24c5e7804301c2 0xc8c4f782d680d3)))) (q (q (q (w 0x6ac0058261068a 0x942f98d950766 0xbd47758a2102fe 0x2140b9868b0fc6) (w 0x88c2be856d11e6 0x10c039832d04fa 0x6409180690486 0x23e4500804c80eb)) (q (w 0x10c1da848100ea 0x136550804380d2 0x150429d814109f5 0x258c49985fb0806) (w 0xc9417a81730da2 0x10c026848100d3 0x13604980430c5a 0x100c2608561169d))) (q (q (w 0x34c36889631266 0xc9417a88f302e6 0xbf4213834c80eb 0x26f44998b470c1a) (w 0x232403988ef0da2 0x120413e832500ea 0x23c417a869b11e6 0x1d602681230086)) (q (w 0x2c8a063c04d1071 0xc0c0bb8ca30876 0xcf400e816311da 0x65c173876b018e) (w 0x564691825303ea 0x12040b983250196 0x6e403a88f911e6 0x134478804304fa))))))))) (q (q (q (q (q (q (q (q (w 0x422021c0190246 0x1ac6918c0d05ea 0x48c0218003118a 0x26ec1a4404d8032) (w 0x13444a819b0706 0x48c0218003118a 0xc46240758032 0x31e00c81230086)) (q (w 0x298c372893b09c1 0x253a06ac3250a66 0xb5c0618d250522 0x9f43458d2301f6) (w 0x66c00c80d513ae 0x10c091804d112a 0x348a026c0c700ea 0x18a437c8b4f02a2))) (q (q (w 0x1b0c5a384f309c6 0x39ec13e81731636 0xc9417a8d970d36 0x31e1b689bc80eb) (w 0x23ec47888f300e9 0x236c00c81230006 0x1b9a03ac04d0086 0x3b645718c590696)) (q (w 0x26f431f8ced09d2 0x2dd459681930322 0x23cc46d817302c6 0x23c413e81b902b2) (w 0x13447d832504a6 0x6409180430006 0xe026807506ee 0xe72021c01902de)))) (q (q (q (w 0x34c1a8404d82d2 0xd4c1cb8dff051e 0x30c48e84810086 0x127423a8315137a) (w 0x64091800301e6 0xc24e81cb0087 0x211c695880680eb 0x127402181630196)) (q (w 0x72a03ac0750006 0x2b2069c003093a 0x2b61f98d2301f6 0x2b40a3830d0929) (w 0x348c129819701ea 0x120413e83250196 0x1d4001849d08ea 0x3b844de40438086))) (q (q (w 0x18a441b8b2d0322 0xed40b981b90782 0x127413e8b87008e 0x20fc00c8003064a) (w 0x334091804302c6 0x11e00c8003093a 0x15a421280db0631 0x1a2c412845f05ae)) (q (w 0x99203ac0030032 0x1c242f98df51ce2 0x37d467440ad8522 0x241a06ac1970e12) (w 0x171c005407580ea 0x12ec056400b8be6 0xdac5b3817f0016 0x21409d862700ea))))) (q (q (q (q (w 0x32c5c38043076a 0x2dc13e81b902b2 0x6ac07d849d008e 0xc69180fd146e) (w 0x19742d78d0e815b 0xa4010848b077e 0x5cc3c782950e36 0x1a8c0af87728053)) (q (w 0x31e0638331068a 0x23a446b8b670052 0x6e451b8159170e 0x94c24e80b704fa) (w 0xc69180fd064a 0x9f406a88dc81c3 0x56424e80c681ab 0x348c07e832504a6))) (q (q (w 0xda40ee40c78006 0x1e3c014871b1196 0x28dc0658173018e 0x3f45b3832504a6) (w 0x9f40dc8b871a46 0x354001849d016e 0x32c02180ad01c2 0x94c24e80471a46)) (q (w 0x2f92014c003064a 0x26ac1b3848d0806 0x1c6c236820d0d42 0x18fc0c9878f11ea) (w 0x16ac03a836b137a 0xb5c09d80c30c52 0x10c0b9868b076a 0x6e451b8159170e)))) (q (q (q (w 0xc9412980b704fa 0x11c0148d2301f6 0xc24e80190196 0x235c596809480eb) (w 0xc129849d11d2 0x64451d8842812b 0x1ebc236820d0d42 0x15f447a8ced0e36)) (q (w 0x25406a8b2d0326 0x6e4129802900ea 0x9f419280cb1a46 0x11c05b804302e6) (w 0xa6001849d170e 0x32e46fa8af70479 0x23ac4e7839d0a2e 0xa3c1a980f30086))) (q (q (w 0xc24e8029008e 0x1d606980298032 0x395c512833d0719 0x5cc19183110576) (w 0x32413e8c9105ea 0x23ac1a88eeb01a2 0x11c05b802900ea 0xc079849d0086)) (q (w 0x3ac70240038032 0x1a2c0e6811e8053 0xdd2021c0030032 0x6c00e8d23124a) (w 0x3ec086810f003b 0x3cc24e81730086 0x10e19780190006 0x23743b583651bb9)))))) (q (q (q (q (q (w 0x174c60582e711fa 0x6ac0d988ff1116 0x2c2c4698325013a 0xd4c4808159146e) (w 0xc24e81730086 0x234c16140438032 0x36ec48d40478006 0xc46981cb0196)) (q (w 0x46a023c047093a 0x319423a84c7019e 0x64001868b039a 0x2a92023c043008e) (w 0x10c00c8047028a 0x10e00c849d019a 0x122c51d83090165 0x377423680130f3a))) (q (q (w 0x1ec47a48365031a 0x3d476c876b11ba 0x32c0d9888b05ce 0x2c2c46983250396) (w 0x240413e8159146e 0xc24e817306a6 0x4d2021c0430032 0x5cc456800304c6)) (q (w 0x72023c0031e6e 0x46c65e80fb021a 0xc0b9868b039a 0x7600c80f3093a) (w 0x153400a85dd093d 0x73408f806f1ca2 0xb940878d3b0d16 0x5cc5c38219008e)))) (q (q (q (w 0xc79b801b007e 0x30c06d80e70032 0x201200ac043003a 0x73408f815f00de) (w 0x43c07980030d16 0x7406d80e70036 0x6424e801506a2 0x614751811a802b)) (q (w 0x760018173045a 0x7201fc0cb100d 0x73401f8329063a 0x640018b870d16) (w 0xe7200ec015093a 0x7401fc35102b6 0x5600a8019093a 0x7603e8d4f0035))) (q (q (w 0x7600e8333063d 0x10dc6188829070d 0x314c16e84d30efe 0xe8c3448009021e) (w 0x76450801c8013 0x5441c8093108d 0x58c18189d68087 0x22ec0ad88f903ea)) (q (w 0x734021827d002a 0x10e00c80030d16 0xc8c1a840479b2e 0x6403ec68100eb) (w 0xffc1e140958006 0x12a46a583fb0efa 0xe9c12a81cf03a2 0x14c43a58a7109e2))))) (q (q (q (q (w 0x152c0c287710f22 0xc8418d83b903da 0xbd47758d4d02d2 0x2e8c08281730d02) (w 0x11c04a800304fa 0x11e0218ecf0902 0x6400181cb00f9 0x5dc408881a80fb)) (q (w 0x32f4090801b0066 0x5fc0b880ab018a 0xf5c190831b1442 0x1a0417a8eeb028e) (w 0x5425286b70006 0x1a2c76781cd00fa 0x11c00c80430006 0x10e17881e88067))) (q (q (w 0x2adc25589811135 0x6f438a8c05056e 0xb3c0218d610ed6 0x2c2c4e184b10a66) (w 0x2e8c2ae810502e6 0x20d2021c00304fa 0x58c252404783d6 0xa9a04ec015012b)) (q (w 0x234c5a089d302fe 0x6400089490006 0x5444a801511b6 0x27840c38b40815b) (w 0x252400188db015a 0x5444a80190002 0x108c51340ad8066 0x2db4372893b10ca)))) (q (q (q (w 0x14cc0ac88d3064a 0x2524585809d015a 0xcc25280010006 0x23ea001c019002a) (w 0xcc00180010396 0x23aa04ec019002a 0xc04e806b0086 0x540198001094a)) (q (w 0x541bb40038032 0xc2ae8895128a 0x5400c80330002 0x1a203ec07d0087) (w 0x2524021807d00d6 0xcc00080030aba 0x6a001c019002a 0xf4007401580de))) (q (q (w 0x66381857f0f96 0x2c6468e403388ca 0xc0cf85e70582 0x10e2958174807b) (w 0x1a619281b503c9 0x21c6958169103a 0x34ac24e804d0006 0x62c01e8003010e)) (q (w 0x21c642850701e2 0x1bb40bc403d8006 0x3c40cf82c10da6 0xc308847500e6) (w 0x1f603488fe80df 0x31dc0c5803d1212 0x45c03780f30a0e 0xf60018087190a))))))) (q (q (q (q (q (q (w 0x131c1d485450035 0xc321409d8d12 0xb143418052815b 0xb42029c00318ea) (w 0x14c63b89051a56 0xc043803d0006 0x99c1858712807b 0x2d408580550e6e)) (q (w 0x27ac15f83930506 0x18a40da8ec90c56 0x14e1928173105e 0x21c0498a0106ed) (w 0xbb201ec003007a 0x19ec15640b38006 0xc07b830f1732 0x30e0b18052816f))) (q (q (w 0x3142062c2710ca5 0x3522063c003060e 0x1314007801b099a 0x1bc64286110dda) (w 0x26a037c0f10582 0x67c037409b8006 0x56c10e406f8006 0xc07c806e8193)) (q (w 0x32ec18b406f8136 0x32e00185e700a2 0x1bc068caa10079 0x7cc02d811c81a7) (w 0xe04115801b00e2 0x131458a8287062e 0xabc65f82ab0606 0xf435b80f10582)))) (q (q (q (w 0x34c2528003033e 0x6a037c06f093a 0x14ac1728e7f01ca 0x20ac078893312c6) (w 0x2152069c00308ea 0x39fc4f6864f0342 0x14e4313860b0ea6 0x2d1c51a80d30a56)) (q (w 0x184403980f11266 0xc01e84751056 0x15743868a01064a 0x34e01e86b70db2) (w 0x5d447f83db1699 0x1adc49989630a56 0x34ba06ac003064a 0x131c00d80b9013a))) (q (q (w 0xc3088b1d08ea 0xf464284dd01aa 0x11fc02a40b98006 0xae4227828307ee) (w 0x2d1c47981b50c56 0x87c499852b0832 0x2e5a06ac3250d36 0x35436e8bf10a22)) (q (w 0xdec00789330a56 0x2e447988ed184a 0x1bc0b9803d064a 0x2e600180d301e2) (w 0x21940d6816d13d5 0x87c17282e903f6 0x2d1c2fe81430996 0xc192869b02e6))))) (q (q (q (q (w 0x3094007841901a7 0xc01e80f106f6 0x1bc05c80d1182a 0x2d46a8876a80df) (w 0xafc15c862b0726 0x2d60da8b4703e2 0x2c6415782870195 0x1adc0cf82c11906)) (q (w 0x2e600180f1007a 0xe741ed801911f5 0x56c1a840cb8006 0x3094007844f0196) (w 0xd4c1bd80cb8006 0x34600180f1019a 0x3442c28211008d 0x29e405140d580de))) (q (q (w 0x18c43e787d70eda 0x14c429681f10642 0x36b41c785ff164e 0xe9a051c173036a) (w 0x182c36086bf14f2 0x1a6417982390ca6 0x106421583af038a 0x386413686850c66)) (q (w 0x5cc26a877b0f5a 0x210400185cf10a2 0x844051883f1092 0xf4068849d00e6) (w 0x35603780b901aa 0x16140198b07008d 0x11e2c2820b00e6 0x113c6f280191091)))) (q (q (q (w 0x6455c857081b7 0x56c1918db30a56 0x80441f40e1820e 0x1cc06d80e11092) (w 0xdec007844f093a 0x11c0018c2501e2 0x2e406880d5000e 0x13944b0404780de)) (q (w 0x11d407c8611111a 0x25205cc0030062 0x52c4004095893a 0x211404a892b02be) (w 0x1bc023892b0172 0xc1ed8838808f 0x178c65a406f900e 0xc402380b98006))) (q (q (w 0x107a068c0470d16 0x127455084a50e16 0x1cc01e80d10006 0xac644403d808e) (w 0x11c24085e30936 0xe3c4ad40478006 0xf601e804680e7 0xb02023c4c31469)) (q (w 0x2140a640d18006 0xc2f3819f0386 0x7f413b815c81ab 0x1442f3819f00e2) (w 0x1ec34840db8006 0xf5441340e78036 0x126406d80e681d7 0xf426280d50e9e)))))) (q (q (q (q (q (w 0x34400185e7033e 0x11c4b140d58136 0x10c49940478006 0x2400d4043864a) (w 0x17942c08d4f123e 0x10c47040098006 0x11c1a840db91d6 0x27fc3fe40478bca)) (q (w 0xa944f78c7b02d6 0x58c023817f034a 0x36c058800309d6 0x2401e8585153a) (w 0x238206dc1390aba 0x23ac47188c70186 0x3934769805481eb 0x2eac34d882f006a))) (q (q (w 0x58c2758351175a 0xc01e808701ea 0x2a042678868806b 0x217c0f082f70a5e) (w 0x1b741928aa3146a 0x58c01a8243119e 0x3d427580271756 0xf404381690b0a)) (q (w 0x158420640278006 0x2a8c687862715ae 0xd6001803d0d36 0x3c14f84430d7d) (w 0x1f4405f85a10c16 0x23ac050839d049e 0x1a2405d85cf006a 0x5a42ae80270b02)))) (q (q (q (w 0xc01e808702e6 0x35404380db0272 0x29cc53140bf8006 0x23ac4708325036a) (w 0x58c034883e81b7 0x30471384b88203 0x19c433981a506e6 0x75436a82ad0cd2)) (q (w 0x137409280e9061e 0x3060018615007a 0xc3c082ca9506a1 0xc2f28615081e) (w 0x194c1d2825c8213 0x20142318ee3014e 0x764130826b00c2 0x304084817f18f6))) (q (q (w 0x36c0808243036a 0x242f28615007a 0x2cdc68740a78aba 0x42c39f87928183) (w 0x16a41428bd50732 0x3b244f582bf0c52 0xc940da882f0186 0x58c41f80c3970e)) (q (w 0x189c15180c08203 0x404548835d054e 0x306001803d0c2a 0xab413d80750571) (w 0x2ac400180e9061e 0x7dc1a84101836a 0x31ec0db81d900ca 0x24940da810102fe))))) (q (q (q (q (w 0x310c10b41098602 0x214431b82a30217 0xf4548835d054e 0x90a08fc0030c2a) (w 0x29c08f80c10212 0x35405f813902e6 0xf40008138814f 0x31ec41f40a7814e)) (q (w 0x2c40b1804702fe 0x16140438a9d09d6 0x42ae800901b6 0x346a023c003007a) (w 0x19dc1bc801b0632 0x13145068f3d0cd6 0xc641e940b18006 0x201408e846301ba))) (q (q (w 0x764713826b00c2 0xc0da806918f6 0x2c40bf81a51042 0x400485e5008e) (w 0x11e001855d007a 0x21c01380350199 0xf4023800102e6 0x58c06140278006)) (q (w 0xf40008101006b 0x185452f83f90e86 0x59c00d40b18006 0x2fe00180e90e9a) (w 0x19438d81810025 0xd40928301036e 0x7640988061017e 0x3d40da8c7b0bfe)))) (q (q (q (w 0x42a009c8210002 0x2a441ae86370536 0x5fc0d181a50026 0x5cc01386150162) (w 0x4e40018047007a 0x4e50080d5014e 0x2c5c03885130535 0x179c1538d1d01ce)) (q (w 0x9e001819f098a 0xb3455080eb11d5 0x3440288027010e 0xf4000819f0bce) (w 0x2ea2023c0030026 0x173c19281430f4e 0x2a8444a8a151752 0x11c462849d007a))) (q (q (w 0x4e4009803d0002 0x9240288aae8027 0x32d4027803d11d6 0xc16285cb0bc6) (w 0x178c65a804f00d6 0x4e0018013058a 0xc01e803b055d 0x11e03584488077)) (q (w 0x21c0a1804311b5 0xf41cf8c5b00a2 0x5943fa404f8006 0x39c03881fd04ee) (w 0x67c2f382c1098a 0x237402788150b4e 0x29e001803d0026 0xc940ad81430439)))))))) (q (q (q (q (q (q (w 0xd2403482ee8163 0x2c40438203118e 0x2054053882f0c4e 0x238c0b9839f009e) (w 0xc01e801311ba 0xf44a980d6809f 0x11ec3fa40a78006 0xb04028881502ca)) (q (w 0x2c6001803d033e 0x80c24b82270705 0x31c10b863706ba 0x214401e80870e12) (w 0x117c71740bf8006 0x23741cf8325118e 0x104c53540c1807a 0x7ec432814f035a))) (q (q (w 0x109c17282e905ee 0xed45a384cb1266 0xc9447181730182 0x23842e78581073e) (w 0xc074803d0026 0x10f42b586568183 0x23940e28257049a 0x18d422788a10742)) (q (w 0x297c09987d08187 0x3c0618a350c16 0x30426e85150a0a 0x173c1cf801311ba) (w 0x33ec001803d11c2 0x23842e780b1017e 0x237405388e7009e 0x9a027c013007a)))) (q (q (q (w 0xab2013c0030582 0xc07b40a78006 0x30600180dc8163 0xa22061c00301d9) (w 0xc14340c78006 0x36e00181a481ab 0x266a06ec003061d 0xc4a940eb8006)) (q (w 0x3d60018b1c81db 0x2dba07bc0030535 0xc44941018006 0x42e0018c4e8213) (w 0xcea08fc00305a9 0xc63441238006 0x4ce0018c74824b 0x31ca09ac0031905))) (q (q (w 0xc642413b8006 0x50e0018bee8283 0x323a0a2c0031911 0xc4aa41478006) (w 0x5360018c928297 0x240a0a8c003192d 0xc1ec41598006 0x59e001899c82bb)) (q (w 0xfe20b6c0030e9d 0xc4d4416f8006 0x5d6001864082e3 0x21a0bbc00315ad) (w 0xc57440878006 0x5f6001864682f3 0x1282072c00301c9 0xc42841818006))))) (q (q (q (q (w 0x61e00189b0830b 0x27a0c5c0031849 0xc162409f8006 0x3a600180e8831b) (w 0xc12078c00301e1 0xc5b2418f8006 0x64e00183ec8323 0x67a0cac0030a19)) (q (w 0xc02241978006 0x66e00182a0808b 0xaa205ec0030179 0xc0ce419f8006) (w 0x6860018228833b 0x1420d1c0030989 0xc09b40518006 0x36600180d8826f))) (q (q (w 0x1aea0d2c00306b9 0xc29041b38006 0x6e60018c20836f 0x33d20ccc0030331) (w 0xc0f141bd8006 0x36001800c8387 0x12620e5c0030655 0xc16c41cd8006)) (q (w 0x3e600180f8839f 0x21a001c00304dd 0x119443f4027804e 0xdda0e8c709015a) (w 0x4c027806b00d2 0x6346e44027804e 0x24ac0a8803e83bb 0x16141bb80ad001a)))) (q (q (q (w 0x13c043801300d6 0x19fc04f400d804e 0x1c457381f8804f 0x65c06881a301ce) (w 0xd4a04fc5e70b4e 0x39e0c9890500d2 0xd4c02983e71d79 0x14e4658901036a)) (q (w 0x39c02980b91209 0x3400984a5000e 0x31541a84053813e 0x434060849d13fe) (w 0x27fc50440b980d2 0xe2c05c810d0182 0x5203fc19500fe 0x560748119117e))) (q (q (w 0x127407d8075057d 0xd8c01289d880eb 0xc8c09e871b0572 0x76c0ec83510262) (w 0x46400a80610156 0x1d42ff849d01d2 0x201408281b500d2 0x1274034830100ce)) (q (w 0x9c405440258002 0x139406d8089031e 0x19e0748077002a 0x12d403ac52b1269) (w 0x85c138825f00b2 0x4340e481cf0252 0x19c00880c7024a 0x83c0af880108ca)))))) (q (q (w 0x211407481950db2 0x343c31382b5032a 0x5cc01285a70d36 0xa740ca807f007a) (w 0xf40ca807f004a 0x1232008c5a702e6 0x2ecc38a83fd180a 0x12402a87fb0ed6)) (q (w 0x87c10686650506 0x18a42d489eb057e 0xc944178ec90c56 0x17fc03589490d36) (w 0x35a012c1b50002 0x2d444228049831a 0x2ac031064a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,14966743195),(2,1148545463832322273),(3,15033172055),(4,9371986446867490332873),(5,8265046659817452666920),(6,15368945767),(7,14631420108),(8,69219305176113335824457769),(9,1876065),(10,86321730306193),(11,69520614221766711202349190),(12,140202833780944),(13,9798992004),(14,1044962122244219081),(15,127008023060625),(17,11953868503918762827785),(18,529902414494813343615937953833),(19,17114800353),(20,123709354033309),(21,139649050722388),(22,936845489248256133),(23,118211795296389),(24,14362280022),(25,140202833780881),(26,572013784035147817),(28,21104029996758301810114578388970078236),(29,8560320684479680544932),(30,1876181),(31,85770363674710),(33,968343747262472233),(34,2951807851951600869394),(35,16711860309),(36,16711983329),(37,76473782453557428969046052),(38,702630819223314518),(39,1876052),(40,15369216040),(41,15369764967),(42,8449622213331401023608),(43,74357498236005668642996367),(47,70126183936239890450153512),(52,118206023655465),(53,712789),(54,68009936571608138043605022),(55,1013427019918327836),(56,9195020328),(57,463918595274252310),(58,122604070346783),(60,7674750854955835465861),(61,9195003944),(62,8486511198428948332585),(64,9408956497307482267768),(66,13490004008),(67,2064508),(71,1153049061915877565),(72,1139537164662259740),(73,16980287575),(74,15033098271),(75,1153048513301110991),(76,1139534415682830551),(77,125908443381800),(78,1040449725517127812),(79,15368773672),(80,9372081013107238641757),(81,38085775467803340163325993),(83,103366039732372),(86,16980582615),(87,563005484463398985),(88,14295474325),(89,1108009767845683387),(90,172884213733461338379676901440047525732382),(91,139102516445341),(93,127008962699471),(94,779209057332527249),(95,127008962781308),(96,1220755),(97,1220741),(98,8781713156155114995857),(99,1466515),(100,2576175536713918170369730648981533),(101,8301994212048570884182),(102,69277353517142),(103,14295408774),(104,1515560),(105,5460808271696019177513),(106,1532083),(108,1153061709319946445),(109,15369281669),(110,16980091037),(111,110513267834920),(112,8301994214247593861151),(113,123709353599123),(114,117110606168211),(116,1286293),(117,9999908892),(118,136903426252884),(119,62871485077200974396833925),(120,1745045),(121,17114521721),(122,14430150852),(123,16980091054),(124,14430150861),(127,9150598491985956544632),(128,6936804489577739493444),(130,1144000075715780694),(132,1148555906038071444),(133,125358621393043),(137,970583075763526675571801653294),(138,1004416528169443464),(139,139103053717710),(143,959367887646474397),(145,13490389125),(146,14429667475),(147,77380661411830275188695160),(149,9150598493086072537208),(150,118210050629779),(151,121508518396059),(153,17181909207),(154,117110337847460),(155,128105453789224),(156,16643981409),(157,118211795820677),(160,14765711573),(161,126112335646474244),(162,136904768659620),(163,14429913235),(165,140754468642973),(166,6788964824610383765577),(169,21104029996758604115365469389788381228),(170,14362280021),(172,139104999973021),(174,1153061709319749811),(176,77077544414117043620905126),(179,135802304004244),(182,74659729681894429093724324),(183,139100570288285),(184,139647976980564),(185,67),(186,117110606332082),(187,8781713155606768705748),(188,117110337511557),(189,70126183868681498664402984),(190,6788964824609578360861),(192,123709353992393),(193,463926289976598566),(194,15504023725),(195,139102516609181),(197,15101288661),(198,2039993),(199,102815344337044),(200,139100570402973),(202,16711950551),(203,15369281576),(204,1044936280230658088),(205,12617973907),(206,11074052136),(207,138001327259796),(208,2089209),(209,12349374611),(210,9335124485017309995220),(211,16711950376),(212,1026915284114505769),(215,16979583063),(216,123155772080159),(217,103366442131496),(219,13490167848),(220,12349317256),(221,136905708085288),(222,1315075283132653589),(223,53332152729631),(224,1040432680737505320),(225,140204712845502),(226,95668719894569),(227,130298906443812),(229,1148557009711120599),(230,74357461333502624380944424),(232,1139534415212454008),(234,1139540462862303411),(238,139104932864215),(239,9408979024651468054648),(243,9150553417502145052712),(247,454914145604149284),(248,56629546958889),(251,262463237412489847361056587780),(255,2080875),(258,121510330744989),(264,6510272543),(265,21103746043020827929309112404120248350),(266,2555838656236901012812690897838146),(267,12483674284),(270,21104029996760417651668833476456726557),(271,68727664525357),(272,55529901105197),(280,123315119551120690450546719),(281,20771662135726772305138711770542997524),(289,1035897191648772182),(293,968384433152565288),(300,117112082866309),(308,16644833400),(312,12483698833),(313,8412674674293281439876),(314,2555838656237159303263467652849730),(316,139103322169557),(319,2251609938311388875172779078991902),(320,10469777438),(325,126452159529056),(326,76776087812551869449257115),(344,139103322218702),(345,120410818715796),(346,16644276344),(355,16711622696),(356,136903627710504),(367,116011966808201),(368,140752589652113),(373,117110337675400),(384,900789202827526216),(385,123709353820317),(396,968384434159108228),(406,1026889992394014806),(410,136904298913976),(411,118211393167400),(412,140204444491960),(415,123709488275613),(416,4827785481977516082665799946387497),(419,572025878998720534),(423,262470492295739760873408970758),(424,69277353426974),(425,1008875593884500054),(426,15101280465),(427,1040455223410761768),(431,38388006958739093010849836),(439,140752589668570),(443,117656066457686),(446,117661972529183),(447,8560320694376492990597),(453,1031448024156020882),(456,139103322210449),(458,117661972283513),(462,702630819223224348),(463,116556689252436),(472,563017030543646797),(475,136349911810079),(483,9445872503453709451479),(486,9335043396577402855492),(495,56631627382820),(496,1139538264174731391),(500,136347495620631),(505,123709488275657),(510,68727664648261),(512,21103705478205852493701871097472204844),(514,74357498236005664280445063),(525,3726625152293264719880),(530,114362699792424),(536,9076816019291618295955),(553,3800421136337113251856),(555,1153045214296465612),(564,80273543839784),(568,101165137281064),(594,15034138720),(599,8523726870),(613,38388006936220543708807228),(626,1117010915222388856),(630,136903627702419),(637,2150173130585465956269840052797468),(639,1013431976244879517),(658,4095636603756207259692),(659,76170591758968490734878868),(687,1008920676277534853),(705,15436906723),(714,1835152),(731,136904230830167),(732,101165002956840),(736,936835043887792261),(737,828743705095618600),(747,2040039),(749,15638257704),(752,128108608430120),(755,15638241320),(761,15638011944),(767,7181492262),(786,1135037413527748780),(805,15034138710),(808,1116975180087861289),(841,69825901404207),(851,51132458672198),(857,9335160511064878801074),(858,1040453574143418566),(868,15302099044),(870,69827377365021),(872,69827377856572),(909,1823994134176776196),(911,1842008532686258180),(922,3186967),(947,1769972931565568044),(951,1819512527466643500),(952,1842030525603495980),(960,139649990246487),(970,2515281263158786803703400460992540),(981,136349106503711),(985,77380403053824954267312248),(1013,16980386005),(1030,140204712845519),(1072,117112082342021),(1074,4095636594410358423596),(1075,8275532635339926829490472726577196),(1076,3910988990995329368068),(1096,1108009218089869459),(1102,1135037413527888044),(1138,127007486189734),(1177,69827377741886),(1178,69827377741855),(1179,27490542411783),(1181,69825297276990),(1182,1148536116574019782),(1185,69827377766431),(1188,139652339761278),(1190,8254898198),(1191,117661972529180),(1205,463922444773285961),(1213,123708816728197),(1215,1076487319165960318),(1216,69827377619015),(1222,118210990080135),(1225,8523825246),(1231,25994340321632332130861060),(1241,623993719446414914264226988207),(1250,70126110207819738898301060),(1251,1153060606586618013),(1262,9933226007),(1268,8523538463),(1269,8523235366),(1274,117111747322013),(1277,14362001437),(1279,110510986133649),(1280,14362091606),(1288,77380550686333686760734924),(1303,486444291267928132),(1306,69827377856604),(1308,136353804877944),(1313,454914145604223049),(1321,563000536661000252),(1326,990895282651799685),(1327,129757876101284),(1335,17046683745),(1340,1842040974185308206),(1346,17047486590),(1352,9335092958719869878472),(1353,68916630976878448095764628),(1355,125358687879268),(1360,69827377766487),(1361,8523849822),(1362,14227873876),(1366,1135037413527748797),(1393,314470321470415540720478142508),(1397,69827377684511),(1400,140752589553759),(1403,140752589611215),(1405,1153045214564933789),(1406,1153045214363574429),(1409,110510112751632),(1410,905305998405910544),(1415,4685801187111571103467229456957588),(1417,9076843046387410083975),(1424,138551150108828),(1431,14362534021),(1434,1026944424730042468),(1435,1139540462862303355),(1439,17046929534),(1443,69827377872958),(1446,1135033560404377661),(1447,21104029996758301810123584488713207838),(1452,1108007568553976006),(1453,9371972920119111884869),(1460,1148536116775346377),(1461,1008924524165496928),(1465,68725584339004),(1468,60480052568105),(1475,1040491),(1477,68727664844845),(1481,56631627399209),(1487,136904567431383),(1494,8389361723),(1497,2576175535806227546357594954498079),(1502,140202833797265),(1509,905318643394551944),(1513,68726255427661),(1518,1278049),(1521,16979255326),(1528,963856090553565245),(1532,563005483322286121),(1538,22542538678277),(1548,1044949476249747591),(1557,68725181653069),(1566,77078171553884201188122744),(1570,56631627472937),(1574,8412674679794329354372),(1590,851249055224471620),(1605,563005485335814217),(1630,12349243527),(1644,454914145604149268),(1668,1148544913002610895),(1671,8523825262),(1679,454910297112125460),(1680,8523235350),(1684,139102516822173),(1685,139102651064477),(1693,123709488226439),(1696,9932300297),(1705,120960709206173),(1709,9150634525732254580777),(1710,8560329696078257004680),(1732,70126110207819738898407560),(1747,116556756082772),(1753,51682885484566),(1763,1013406682913554568),(1770,1067474072261730452),(1778,56630687899679),(1786,1153060607929049303),(1799,828743700128710672),(1811,1144032512986611838),(1816,5838782483),(1817,563017029335531597),(1826,15034122324),(1827,1148554808405721172),(1830,68727664771117),(1831,10256777048638680711186),(1846,17614218278324869805420976600061706248),(1851,140204444295352),(1855,122060220301447),(1876,9076870068535266394247),(1898,212949263467218831024366600196),(1905,1044949476249747601),(1910,563005484866117705),(1914,454917444138770437),(1915,463926292795170823),(1932,8389492795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751606 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x21141be8703024d 0x16601e80491256 0x12446a83e900e5 0x94018805500b2) (w 0x14c008803d02e6 0x36027800d013e 0xd3c38f8c050915 0x3932008c53f0462)) (q (w 0x445a780b509c6 0x199414182851c66 0x24cc15c89810726 0x4634d81b503e2) (w 0x29e43688b730801 0x3dc59b404990ce 0x2a4431386370dc2 0x14e01e8615034a))) (q (q (w 0x21940598239042d 0x182c30b8f19001e 0x87c313842702ee 0x21c34d8b471546) (w 0xd4c004832500a6 0x2ec34489050002 0x1c2eb8581030a 0x4c01e88ff094a)) (q (w 0x2fc1454009801a 0x98436640138026 0x2c8440e891d02f6 0xe2c0b6803b039a) (w 0x179c06880510346 0xee35b803d032e 0x2d1c17482f70a49 0xafa028c4cb1266)))) (q (q (q (w 0x6b407481db1a82 0x132c0288b4d04c6 0x14e19286b7122a 0x3aa402882390389) (w 0x2d1c31385fd0b8a 0x2244007405582e6 0xb4589808d0036 0x11943448dc7014a)) (q (w 0x1660ad8812805b 0x16042e7868900a9 0xec0b9832500a6 0x24009803d0002) (w 0x4b400a403b801a 0xb42e082711c4e 0x57c1ce880508ca 0x1a241a8805702b6))) (q (q (w 0x90c2c085cf0176 0xf4000800d0076 0xb6004804f00d6 0xb940eb817f014d) (w 0x1442658263035a 0x19bc5f880e9064a 0x173c19280550996 0x23c44a488f30b02)) (q (w 0x4035802d0136 0x240098173007a 0x1012016c04f001a 0xee344801b09ca) (w 0x4ac57e86450ae1 0x36c4bd8a5f06fe 0x2e7c05d80ff0b9e 0x49423e828c807b))))) (q (q (q (q (w 0x3a401e803b018e 0x14422815b1046 0x24642c085cf0d12 0x4c0aa86b7173e) (w 0xb4004800d009e 0x1a8426086e2800b 0x12bc10f8ae28013 0x112006c69b064a)) (q (w 0xff4615823308da 0x18a402484f31c66 0x1a6c5a38933043e 0xb606a82168027) (w 0x239a01dc0471471 0xd4c482403d873e 0x23dc00088fa8093 0x6e40f3811a809f))) (q (q (w 0x14e15a80d101d2 0x1c024405591ee 0x15e1ca803a8093 0x82416d81a901c9) (w 0x140a08125025e 0x19c4c6801a80cf 0x1942033c0f10276 0x11d40338c4d005e)) (q (w 0x482017c00501e2 0x1de626807382f2 0x1fe0788475066e 0x2360028141022e) (w 0x3c4046806700ed 0x20fa033c00508ea 0x157a03bc0431286 0xea45ac8439085a)))) (q (q (q (w 0x21c03b8689013a 0x34423a851d040a 0x812046cbdd0282 0x1fe002814100fe) (w 0x1fc03b80730139 0x5040788475040a 0x19a039c08717ba 0x23423a80731a52)) (q (w 0xea435a40679402 0x20645d9820511fe 0x2eb4726852b0c1a 0x1a6c4998a3502b6) (w 0x23f40a084dd064a 0x34ac0d84073800a 0x23b441d8073010e 0x19e722817300ce))) (q (q (w 0x46c087810d0b85 0x2712039c0d101e2 0x3440d9819b0632 0xa0203bc005010a) (w 0x17cc03b407f81ba 0x5fc0e381d480ef 0x4040b7819109ba 0x20d40b48361100e)) (q (w 0x20f4240807f00ee 0x1de00280d102c6 0x534403824b1069 0x34403b808702d2) (w 0x1de0028163107a 0x13742b083cd0dc5 0x24ec2b18044811b 0x2345218cd908da)))))) (q (q (q (q (q (w 0xd84192808700fe 0x1160028163107a 0x13ac5c581531485 0x5a402280af0d36) (w 0x1fa441f801f106a 0x20f403b816b006a 0x19c0028b8702c6 0x30c18c8d88806b)) (q (w 0x17cc042811d0182 0x6ac0054045800a 0x3ec5b582bf033a 0x2e0688085008a) (w 0x34841a382830019 0x24d47768bd302ae 0x5fc26e804a801b 0x3740b78101033e))) (q (q (w 0x21c0d8804b81d2 0x2c4658361001a 0xc9447e848101a2 0x1f2005c0051076) (w 0x55c1a3401f803e 0x4619289350022 0x19bc33d83890965 0x6a43ca80a70d4e)) (q (w 0x264c045852b0a8e 0x241e68a5d029e 0x374074832509ba 0x24dc0a14077800a) (w 0x7bc332846d0312 0x206403b8487091e 0xd840af87f91202 0x56c002808711fa)))) (q (q (q (w 0x1fe400f88cb0022 0x23f40b9800b02be 0x2e002883b1202 0x197449d827f1a1d) (w 0x13d4004813f1a3e 0x1cd43a84009864a 0x11b411281bd1c9e 0x123c51781ef0cca)) (q (w 0x2a008c361090e 0x402005c067006a 0x2c325401f85ca 0xd60ce801a8017) (w 0x48200fc01f14a5 0x1a52033c01b0186 0x2a03bc6830bde 0x2a84005407d8126))) (q (q (w 0x664016811e80ff 0x21a016c5db0382 0x2c0358aa500fa 0x59c34a407d80fe) (w 0x9640d4407f831a 0x51403f866d045e 0x14078818d0d2a 0x19ec626407f8bde)) (q (w 0x2360028a968117 0x1e03e80070015 0x564005c15b1035 0x1f600280070d32) (w 0x20f403e8af11325 0x1c3848df5166a 0x244400288ef000a 0x1274046407d800a))))) (q (q (q (q (w 0x43401a407d80fa 0x21402283a500be 0xfcc22f84250be6 0xcfc364403581a2) (w 0x3240094045800a 0x2d1c315804511be 0x169c0218035119a 0xc9448588af0aba)) (q (w 0x1400388ef00fa 0x3c40c58b0e8027 0x116002847507e6 0x6e40a38cbd08d1) (w 0x20f40ad881b01d2 0x7202fc00501a2 0x3a44ee401d8bb2 0x76c40d8061057e))) (q (q (w 0x132c13181ad05f2 0xc94009805f00a2 0x23bc03e890b115e 0x27a441e4013800a) (w 0xe2009c0050026 0x56c29f823114f2 0x17f449980070aba 0x8740374039968e)) (q (w 0x17f431483b10072 0x1c2ae8693168e 0x1a6c192848102e6 0x1be068830280bf) (w 0x1f640e8045102d 0x1c037805f02b6 0x20e4022883e811b 0x21c02f808d000e)))) (q (q (q (w 0x11600380130fd6 0xec44f580390425 0x17f40b981b50d26 0xc944998b47084e) (w 0xe6009869b1716 0x5fc058827b014d 0x6b40eb807d13d6 0x1441a182e505f2)) (q (w 0x2d1c2fe80390996 0xc943f58087008a 0xe62408173000e 0x3a404c80030291) (w 0x34428b80dd0322 0x1f9c15883908007 0x1c240ad815f15ee 0x17e00380458006))) (q (q (w 0x201c41a80090021 0x5cc2ae8035106e 0xe0038003064a 0x25c2ed83e1001d) (w 0x17c38480031bea 0xe0098039000e 0x263848df508ad 0x21c36c81ff0005)) (q (w 0x3744e380088007 0x56c04840098e12 0xb840ad87e68023 0x57c00880970562) (w 0x20fa008c0090e12 0x1c246fa8011078e 0x21c001800700d2 0xe003855d06ee))))))) (q (q (q (q (q (q (w 0x6e473f814708d1 0x34440a80eb0023 0x344074801080bf 0xd61ab80348023) (w 0x56c02f800d1025 0x24cc29580110026 0x5f441a405f864a 0x4402f8837100e)) (q (w 0x34400989330a56 0x1c0b98035064a 0x2322008c0030072 0x56c4a781b7001a) (w 0x4441c88db0026 0x36001803902e6 0x27ac0108041133d 0x6b40ab81db03ae))) (q (q (w 0x2a8c028834704c6 0x5cc19280430023 0x340098b870006 0xc9401280108043) (w 0x345c3800302e6 0xe401088db0026 0x6540e887aa8007 0x21c0ee8845000e)) (q (w 0xcd4029400d800e 0xeda008c00701a2 0xd02010c007067e 0x3b8a012c6350752) (w 0x22403c80ef0c92 0x26344ff808309ca 0x119407481950f66 0x119403a8570806b)))) (q (q (q (w 0x18345d94039800e 0x312020c69b0d7e 0x104313860b0596 0x24646ad8b790d7e) (w 0x2fe40958d3b004a 0xe426e851501fe 0x119401a88d506c2 0x1a6c009815f1002)) (q (w 0x239c0ad8823064a 0x1400381950042 0x1c0b98195108a 0x46a006c011001a) (w 0x34018401181d2 0x3c409040038006 0x3441818da6801b 0x1e001800700d6))) (q (q (w 0x132c0b2835f1c1d 0xbe434d821f168e 0x20dc403884701e2 0xc944f48be31082) (w 0x1c0b9800300d6 0x6bc043400781a2 0x150406940138006 0x4c07880031546)) (q (w 0x2bac0358837000e 0xf7a001c0030026 0x1c6c0c481d90046 0x1e3b8876f0f0e) (w 0x16e2009c0f101bd 0x51c23884e50186 0x23f4181800a8043 0xcb448980010422))))) (q (q (q (q (w 0x20f4001800501a2 0xbaa005c005121e 0x24aa011c0d1010a 0x96001803103be) (w 0x945ee87eb06a5 0xd600180d1030e 0xd201ccbdd0091 0x12201ac0870126)) (q (w 0x6cc045404182c6 0x10e00280d102ea 0x15c04380450081 0x21240018035007a) (w 0x10600180350002 0x1bac007815d0d65 0x70c37d880d01b2 0x169c2c186870396))) (q (q (w 0x10400180051256 0x21c01a803d00ae 0xc08940358006 0x11600180cc8083) (w 0x14600181b7007d 0x14e0018303007d 0x6e4008807b1c4d 0x13c008c17d073a)) (q (w 0xc04029803d0002 0xd4022835300a2 0x11600180d10016 0x344022802111ed) (w 0x1161028d528043 0x125429380c70861 0x10200dc0cf0036 0x189432a40418ece)))) (q (q (q (w 0x1ac011803c80a3 0x20d2011c0030042 0xc0c02480578422 0x1ac01e802301a2) (w 0x25aa011c0030042 0x114c220821504ea 0xc2be8c8b02d6 0x17c037804880bf)) (q (w 0xf401a81730046 0xc005802100d6 0x3ac0b58e0e8047 0x8440b4805f01a2) (w 0x344009405f80d6 0x1666f2805880d3 0x212401981650fd1 0x1a40018059100e))) (q (q (w 0x5cc011805f0092 0x84035803d006a 0x3752005c0030016 0x145568235113a) (w 0x8e06680488043 0xc47d803d04f2 0xe8c09189c48067 0xd600280850bc2)) (q (w 0xd45ad804b007d 0x2c48e80330902 0xc06888fb1226 0xd646364033800a) (w 0x27141e884eb0366 0x2142f083a30092 0xc002803d06ae 0xd40088300806b)))))) (q (q (q (q (q (w 0xcc4968073007a 0x23ec489800b123a 0x46002800301a2 0xf401587810269) (w 0x44035800301a2 0x34402980228023 0x8e00180110002 0xce00880690001)) (q (w 0xb403d807104e5 0x1400080f101a2 0x844019800b107e 0x84440380110046) (w 0x183427d402d8046 0x150c29e86c30d82 0x41c1918db3129a 0x206c40f880705ca))) (q (q (w 0xb4024806f0086 0x21c240817301e2 0x4400080230126 0xb600180050066) (w 0x176c31983550c9d 0x840ad883f0e06 0x24c078818b0086 0x2c0b480490002)) (q (w 0x44011802d0066 0x8609c80118006 0x112011c01100a9 0x23c021402d96d2) (w 0x1c0c1aa80130dde 0x3c434285db0c66 0x1bc07881090316 0x2c48c892b01a2)))) (q (q (q (w 0xc0088021120a 0x44011849d1472 0x2c0d38a848017 0x13b423840118006) (w 0xb1c34580310592 0x3c408e40138016 0xce400985b7154a 0x860058011058e)) (q (w 0x3600582c70019 0x4e010806b0025 0x2c00882c71c8d 0x43c033400d801a) (w 0x19fc0dd82c709da 0x11c009800b0022 0x1a52006c00b001a 0x4433f800d026e))) (q (q (w 0xba005c00b058e 0x2dc47d813b1c4e 0xc005807f0126 0x9c45e58050801b) (w 0x189c0b588050106 0x5a441389f516f2 0xc00288d91226 0x25fc50840118016)) (q (w 0x1134008891d0bb2 0x27d40c782b3001e 0x343868169104e 0x23ac015817100fe) (w 0xc002890911b2 0x1bec0a5400d8016 0x127407980248023 0xc02688f68027))))) (q (q (q (q (w 0x21c00980490126 0x3404380110006 0x39da008c00d0342 0xc01e88c701da) (w 0xcb4108883c8027 0x860018005121e 0x8e079802d11a9 0x96190831b0081)) (q (w 0x5ac07d89ff0fed 0x6d40c18025057e 0x2c46488f30afa 0x71412689b2805b) (w 0x176447283a11832 0x113431c802d0486 0xacc4fa800f0832 0x2c435b88f71192))) (q (q (w 0xc00580050046 0xb60588b048047 0xc6c32f83b1000d 0x3ec15f82bd0642) (w 0x60c2ff816b005a 0x3bdc0da8e31037e 0x6d40df88350016 0x8401181730016)) (q (w 0x17646ae40078026 0x1134108883f1606 0x27d405882b3001e 0x8c003816b00ae) (w 0xe72003c0130042 0x8600180f313f6 0x30f409d85830035 0x23dc04084750d0e)))) (q (q (q (w 0x4c35b802111aa 0xa0200dc005001a 0xc00d80490422 0x340098011000e) (w 0x340d080030092 0x20141388114800f 0x63c0af82df09fe 0x3c03680e30052)) (q (w 0x2cfc001818b0302 0x1c46c802b02e2 0xd5400c400d8006 0x34003800f8316) (w 0x1c00988ea800f 0xc53740078006 0x460018a84801b 0x582009c0f31401))) (q (q (w 0x16c02e818f0cee 0x44405e81a9189a 0x3c40858015165e 0x5ac3f4800b000a) (w 0x8440518807107e 0x21c0b483b501e6 0x1a2c02480130126 0x4400380030016)) (q (w 0x24f468480168027 0x2a4c4308037021e 0x3d40858015189a 0x211404a803108ea) (w 0x165405883b50342 0x68401c4015800a 0x1c0098003002a 0x68401e40078022)))))))) (q (q (q (q (w 0x1e003800311d6 0x65407c80cb1255 0x2122008c00311f6 0xc0c5835501c2) (w 0xc00388eb0022 0xc013803c8023 0x1e0038011001e 0x36001800d0091)) (q (w 0x3b52007c481000d 0xafc42480fd0206 0x2e4c77a8183004a 0x24742be8c45036a) (w 0x244c4618925003a 0x14003800b0006 0x24ac035804f0602 0x4600780070006))) (q (q (w 0x1c1b0841b1cd9 0x2c0e981f68027 0xd141108868802b 0x19408c801501f6) (w 0x57c009806100c6 0xd8446189250646 0x14003800b1226 0x2bc77683510006)) (q (w 0x1ac0748009125a 0xc00389130aba 0x1c0358105000a 0x1ac02780110006) (w 0x3c00380031256 0x41344009801a 0xdba005c00f0012 0x2c381855315f6)))) (q (q (w 0x2ef4400400d8012 0x4006882302ca 0xec00780090016 0x3c00380090002) (w 0x1dc5ad801e8003 0x2b40c6892d0142 0x1400380031226 0x6544844005801e)) (q (w 0xe0008003000a 0xc00086ff0265 0x38001008e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h76 h79 h91 h108 h120 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3915,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1050 21),(R u37 Z1912 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z184 76),Z4032,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1245 57),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R u27 Z528 27),Z4135,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1520,Z2356,Z3296⟩,⟨Z894,Z1758,(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z2796⟩,⟨⟨(R Z401 u80 80),Z4080,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1319,Z2185,(R u57 Z3117 57)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4158,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,(R u32 (R u27 Z1558 27) 32),Z2376,Z3328⟩,⟨Z925,Z1797,(R Z2591 u122 122),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3975 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2016,(R u120 Z2887 120)⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,(R u76 Z1434 76),(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u16 Z687 16),(R u32 (R u16 Z1614 16) 32),Z2399,Z3441⟩,⟨Z969,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2636,Z3769⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1182,Z2055,(R u57 Z2926 57)⟩,⟨⟨Z491,Z4117,Z491,Z491⟩,(R u85 Z1490 85),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u16 Z786 16),Z1726,(R u16 Z2439 16),Z3503⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),Z2683,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨⟨(R u27 Z532 27),Z4140,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1536,Z2362,(R u120 Z3304 120)⟩,⟨Z899,Z1765,Z2548,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3961 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1102 u150 150),(R u37 Z1973 37),Z2823⟩,⟨⟨(R Z405 u80 80),Z4084,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1337 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z650,Z4165,Z650,Z650⟩,(R u32 Z1563 32),Z2381,Z3412⟩,⟨Z932,Z1808,Z2606,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R u120 Z2903 120)⟩,⟨⟨Z469,Z4104,Z469,Z469⟩,(R (R Z1442 u91 91) u96 96),(R u37 Z2290 37),Z3199⟩,⟨(R Z720 u80 80),(R u37 (R u1 Z1666 1) 37),Z2404,Z3469⟩,⟨(R Z986 u91 91),Z1854,Z2644,Z3813⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4016,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1194,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z497 76),Z4122,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u32 Z1504 32),Z2340,Z3247⟩,⟨(R u32 (R u16 Z793 16) 32),Z1732,Z2463,Z3519⟩,⟨Z1028,(R u101 Z1892 101),Z2687,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R Z2776 u56 56)⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1293,Z2161,(R Z3100 u122 122)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4146,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1546,Z2368,Z3318⟩,⟨Z904,Z1774,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3967 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z415 1),Z4088,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u27 Z1352 27),Z2214,(R u121 Z3144 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u27 Z1570 27),Z2387,Z3418⟩,⟨Z943,Z1814,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2046,(R u120 Z2907 120)⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,(R u21 Z1456 21),(R u101 Z2311 101),(R Z3206 u122 122)⟩,⟨(R u16 Z725 16),(R u101 (R u65 Z1692 65) 101),Z2413,Z3488⟩,⟨Z992,(R Z1868 u108 108),Z2675,Z3821⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4022,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z501 76),Z4126,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u32 Z1511 32),Z2345,Z3260⟩,⟨(R u21 (R u1 Z842 1) 21),Z1749,(R (R Z2483 u80 80) u108 108),Z3525⟩,⟨Z1034,(R u101 Z1898 101),(R u120 Z2691 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z1958,(R u120 Z2792 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4047,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2168 u122 122),Z3105⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4151,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1553,Z2372,Z3323⟩,⟨Z920,Z1787,Z2583,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3971 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u101 Z1999 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z434 65),Z4093,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3166⟩,⟨Z677,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2392,Z3425⟩,⟨(R u27 Z954 27),Z1822,Z2626,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R u120 Z2051 120),(R u120 Z2911 120)⟩,⟨⟨(R Z483 u12 12),Z4113,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3211⟩,⟨(R u16 Z734 16),Z1712,Z2425,Z3495⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R u120 Z2679 120),Z3854⟩⟩,⟨⟨⟨Z180,Z4026,Z180,Z180⟩,(R Z1229 u96 96),(R u121 Z2100 121),(R u121 Z2943 121)⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u32 Z1516 32),Z2349,Z3291⟩,⟨(R u85 (R u65 Z868 65) 85),Z1754,(R (R Z2487 u80 80) u108 108),Z3551⟩,⟨Z1039,(R u37 Z1907 37),Z2700,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z185 76),Z4033,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 (R u27 Z1248 27) 57),Z2124,(R u121 Z3028 121)⟩,⟨⟨(R u27 Z529 27),Z4136,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1525,Z2358,(R u120 Z3298 120)⟩,⟨Z896,Z1760,Z2537,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R u37 Z1970 37),Z2797⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,Z1325,Z2188,(R u57 Z3118 57)⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R u32 (R u27 Z1559 27) 32),Z2377,Z3351⟩,⟨Z927,Z1799,(R Z2592 u122 122),Z3690⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),Z2018,(R u120 Z2893 120)⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,Z1435,(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z716,(R u32 (R u16 Z1620 16) 32),Z2400,Z3443⟩,⟨Z972,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2641,Z3773⟩⟩,⟨⟨⟨Z151,Z4008,Z151,Z151⟩,(R u32 Z1187 32),(R u120 Z2056 120),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4118,Z492,Z492⟩,(R u85 Z1493 85),Z2335,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u16 Z787 16) 32),Z1727,(R u16 Z2444 16),Z3505⟩,⟨Z1020,(R u101 Z1889 101),(R u120 Z2684 120),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),Z2753⟩,⟨⟨Z287,Z4039,Z287,Z287⟩,(R u121 Z1280 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3052⟩,⟨⟨(R Z534 u12 12),Z4142,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1543,Z2365,(R u120 Z3307 120)⟩,⟨Z900,Z1770,Z2551,Z3644⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3962 u79 79),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1104 85),(R u101 Z1985 101),Z2824⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,(R Z1338 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨Z651,Z4166,Z651,Z651⟩,(R u27 Z1565 27),Z2382,Z3413⟩,⟨Z936,Z1809,Z2607,Z3745⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u151 151),Z2042,(R u120 Z2904 120)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,Z1447,(R Z2299 u173 173),Z3200⟩,⟨(R Z721 u80 80),(R u37 (R u1 Z1672 1) 37),Z2406,Z3470⟩,⟨(R Z988 u91 91),(R Z1865 u108 108),Z2645,Z3816⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4017,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u32 Z1199 32),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z498 76),Z4123,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1506,Z2341,Z3257⟩,⟨(R u32 (R u16 Z797 16) 32),Z1734,Z2464,Z3521⟩,⟨Z1029,(R u101 Z1894 101),Z2688,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R Z2777 u56 56)⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,Z1296,(R (R Z2164 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u76 Z594 76),Z4147,(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1547 u96 96),Z2369,Z3319⟩,⟨Z906,Z1775,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3968 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z417 1),Z4090,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u27 Z1353 27),(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨Z671,(R u27 Z1571 27),Z2388,Z3420⟩,⟨(R u27 Z944 27),Z1817,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u120 Z2908 120)⟩,⟨⟨(R Z480 u12 12),Z4109,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1461 21),(R u101 Z2313 101),(R Z3207 u122 122)⟩,⟨(R u16 Z727 16),(R u101 (R u65 Z1698 65) 101),Z2414,Z3489⟩,⟨Z995,(R Z1869 u108 108),Z2676,Z3823⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4023,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1221 120),Z2086,(R u121 Z2940 121)⟩,⟨⟨Z502,Z4127,Z502,Z502⟩,(R u32 Z1512 32),Z2346,Z3261⟩,⟨(R u21 (R u1 Z847 1) 21),Z1750,(R (R Z2484 u80 80) u108 108),Z3545⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),(R u120 Z2692 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R u120 Z2793 120)⟩,⟨⟨(R u16 Z370 16),Z4048,(R u16 Z370 16),(R u16 Z370 16)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2169 u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4152,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,(R u32 (R u27 Z1554 27) 32),Z2373,Z3325⟩,⟨Z922,Z1788,Z2586,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3972 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z440 65),Z4094,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3168⟩,⟨Z681,(R (R (R Z1604 u79 79) u91 91) u96 96),Z2394,Z3427⟩,⟨(R u27 Z956 27),Z1825,Z2627,Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z486 76),Z4114,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1481 85),Z2325,Z3227⟩,⟨(R u32 (R u16 Z780 16) 32),Z1723,(R Z2432 u79 79),Z3496⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1879 37),(R u120 Z2680 120),Z3866⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4027,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1235,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1517,Z2351,(R u120 Z3292 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,Z2488,Z3603⟩,⟨Z1040,(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3917,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u37 Z1914 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z187 76),Z4036,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 (R u27 Z1251 27) 57),Z2135,(R u121 Z3036 121)⟩,⟨⟨Z530,Z4138,Z530,Z530⟩,Z1532,Z2359,(R u120 Z3301 120)⟩,⟨Z897,Z1761,Z2541,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2804⟩,⟨⟨(R Z403 u80 80),Z4082,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1328,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨(R Z640 u5 5),Z4160,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u32 (R u27 Z1560 27) 32),Z2378,Z3352⟩,⟨Z929,Z1800,(R Z2593 u122 122),Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),Z2022,(R u120 Z2899 120)⟩,⟨⟨Z465,Z4102,Z465,Z465⟩,(R u76 Z1436 76),(R u37 Z2284 37),(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z718 u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2401,Z3445⟩,⟨(R Z983 u91 91),Z1845,Z2642,Z3774⟩⟩,⟨⟨⟨Z157,Z4012,Z157,Z157⟩,Z1188,(R u120 Z2057 120),(R u57 Z2928 57)⟩,⟨⟨Z495,Z4119,Z495,Z495⟩,Z1500,Z2336,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u16 Z791 16) 32),Z1728,(R u16 Z2450 16),Z3506⟩,⟨Z1021,(R u101 Z1890 101),(R u120 Z2685 120),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u101 Z1934 101),Z2770⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,(R Z1282 u91 91),(R (R Z2142 u58 58) u170 170),Z3096⟩,⟨⟨(R u76 Z542 76),Z4143,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1544,Z2366,(R Z3313 u96 96)⟩,⟨Z901,Z1771,Z2560,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3963 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R Z2827 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),(R (R Z2196 u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4167,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u27 Z1566 27),Z2383,Z3415⟩,⟨(R u27 Z941 27),Z1811,Z2610,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1156 85),(R u120 Z2043 120),(R u120 Z2905 120)⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3204⟩,⟨Z722,(R u37 (R u1 Z1677 1) 37),Z2409,Z3471⟩,⟨Z989,(R Z1866 u108 108),Z2646,Z3817⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4020,(R Z165 u12 12),(R Z165 u12 12)⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z499 76),Z4124,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1507,Z2342,Z3258⟩,⟨(R u16 (R Z799 u12 12) 16),Z1735,Z2475,Z3522⟩,⟨Z1031,(R u101 Z1895 101),Z2689,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R u120 Z2790 120)⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,Z1305,(R (R Z2166 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u76 Z605 76),Z4148,(R u76 Z605 76),(R u76 Z605 76)⟩,(R Z1548 u96 96),Z2370,Z3321⟩,⟨Z907,Z1782,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3969 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u120 Z2838 120)⟩,⟨⟨(R u1 Z420 1),Z4091,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u27 Z1355 27),(R Z2218 u108 108),Z3155⟩,⟨(R u16 Z672 16),(R u27 Z1572 27),Z2389,Z3422⟩,⟨(R u27 Z945 27),Z1818,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1166 85),Z2048,(R u120 Z2909 120)⟩,⟨⟨(R Z481 u12 12),Z4111,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u21 Z1462 21),(R u101 Z2316 101),(R Z3209 u122 122)⟩,⟨(R u16 Z730 16),(R u101 (R u65 Z1703 65) 101),Z2416,Z3491⟩,⟨Z1001,(R Z1870 u108 108),Z2677,Z3824⟩⟩,⟨⟨⟨Z177,Z4024,Z177,Z177⟩,(R u120 Z1224 120),(R u121 Z2093 121),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4128,Z503,Z503⟩,(R u32 Z1513 32),Z2347,Z3262⟩,⟨(R u21 (R u1 Z849 1) 21),Z1752,(R Z2485 u80 80),Z3547⟩,⟨Z1037,Z1905,Z2693,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u120 Z2794 120)⟩,⟨⟨(R u16 Z371 16),Z4049,(R u16 Z371 16),(R u16 Z371 16)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4153,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u32 Z1556 32),Z2374,Z3326⟩,⟨Z923,Z1791,(R Z2588 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3973 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2009,Z2849⟩,⟨⟨(R u65 Z443 65),Z4098,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2222,Z3178⟩,⟨(R u16 Z683 16),(R u32 Z1608 32),Z2395,Z3428⟩,⟨Z959,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2628,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4002,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u120 Z2053 120),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z488 76),Z4115,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1482 85),Z2329,Z3231⟩,⟨(R u16 Z781 16),Z1724,Z2435,Z3500⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1880 37),Z2681,Z3867⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4028,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2106 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u27 Z524 27),Z4133,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1518,Z2353,Z3293⟩,⟨(R u85 (R u65 Z875 65) 85),Z1756,(R u57 Z2490 57),Z3613⟩,⟨Z1041,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3940 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u37 Z1915 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z190,Z4037,Z190,Z190⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨(R u27 Z531 27),Z4139,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1533,Z2361,Z3302⟩,⟨Z898,Z1763,Z2547,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3960,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2806⟩,⟨⟨(R Z404 u80 80),Z4083,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1336 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3129⟩,⟨⟨(R Z642 u5 5),Z4161,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u32 Z1562 32),Z2379,Z3353⟩,⟨Z930,Z1801,Z2594,Z3703⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3979 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1143 21),(R Z2034 u56 56),(R u120 Z2902 120)⟩,⟨⟨Z466,Z4103,Z466,Z466⟩,(R u76 Z1440 76),(R u37 Z2287 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z719 u80 80),Z1659,Z2402,Z3449⟩,⟨Z985,Z1851,Z2643,Z3810⟩⟩,⟨⟨⟨Z160,Z4014,Z160,Z160⟩,(R u32 Z1193 32),Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z496 76),Z4121,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u32 Z1501 32),Z2339,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u16 Z792 16),Z1729,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z1022,(R u101 Z1891 101),(R u120 Z2686 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2771⟩,⟨⟨Z291,Z4041,Z291,Z291⟩,Z1288,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u76 Z547 76),Z4145,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1545,Z2367,Z3317⟩,⟨Z903,Z1773,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3964 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z414 1),Z4087,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1340 u122 122),Z2207,(R u121 Z3143 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1569,Z2385,Z3417⟩,⟨Z942,Z1813,Z2613,Z3747⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3989,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u120 Z2045 120),(R u120 Z2906 120)⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,(R u21 Z1452 21),(R u101 Z2310 101),(R Z3205 u122 122)⟩,⟨(R Z723 u80 80),(R u37 (R u1 Z1678 1) 37),Z2411,Z3473⟩,⟨Z990,Z1867,(R u120 Z2674 120),Z3820⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4021,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u120 Z1215 120),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z500 76),Z4125,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1510,Z2343,Z3259⟩,⟨(R u21 (R u1 Z836 1) 21),Z1737,(R Z2482 u108 108),Z3524⟩,⟨Z1033,(R u101 Z1896 101),(R u120 Z2690 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u120 Z2791 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4045,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2167 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4149,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R Z1550 u96 96),Z2371,Z3322⟩,⟨Z908,Z1785,Z2579,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3970 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u120 Z2839 120)⟩,⟨⟨(R Z429 u137 137),Z4092,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u27 Z1358 27),(R Z2219 u108 108),Z3158⟩,⟨(R u16 Z675 16),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2390,Z3424⟩,⟨Z946,Z1819,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3996,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u120 Z2049 120),(R u120 Z2910 120)⟩,⟨⟨(R Z482 u12 12),Z4112,(R Z482 u12 12),(R Z482 u12 12)⟩,(R Z1470 u157 157),(R u101 Z2317 101),(R Z3210 u122 122)⟩,⟨(R u16 Z731 16),(R u101 (R u65 Z1704 65) 101),Z2420,Z3493⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R u120 Z2678 120),Z3825⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4025,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1227 120),(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z504,Z4130,Z504,Z504⟩,(R u32 Z1515 32),Z2348,Z3263⟩,⟨(R u85 (R u65 Z862 65) 85),Z1753,(R (R Z2486 u80 80) u108 108),Z3550⟩,⟨Z1038,(R u37 Z1906 37),Z2697,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R u120 Z2795 120)⟩,⟨⟨(R Z376 u136 136),Z4079,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1316,Z2183,(R u57 Z3112 57)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4157,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,(R u32 Z1557 32),Z2375,Z3327⟩,⟨Z924,Z1796,(R Z2589 u122 122),Z3670⟩⟩,⟨⟨⟨Z88,(R Z3974 u79 79),Z88,Z88⟩,(R u21 Z1133 21),Z2011,Z2850⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u16 Z684 16),(R u32 (R u16 Z1609 16) 32),Z2398,Z3430⟩,⟨Z968,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2630,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u120 Z2054 120),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z489 76),Z4116,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1487 85),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u16 Z785 16) 32),Z1725,Z2437,Z3501⟩,⟨Z1016,(R u37 Z1885 37),Z2682,Z3868⟩⟩,⟨⟨⟨Z183,Z4029,Z183,Z183⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R u121 Z3026 121)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,Z1519,Z2354,(R u120 Z3295 120)⟩,⟨Z883,Z1757,Z2511,Z3632⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
