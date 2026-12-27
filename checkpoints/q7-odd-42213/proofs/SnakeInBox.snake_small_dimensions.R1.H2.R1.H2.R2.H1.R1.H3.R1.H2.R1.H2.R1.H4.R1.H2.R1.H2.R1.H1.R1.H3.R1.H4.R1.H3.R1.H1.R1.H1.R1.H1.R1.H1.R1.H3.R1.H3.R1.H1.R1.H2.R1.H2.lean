import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951059927056) (lf 57349) (lf 57349)) (lf 1433773) (lf 16040714383) (lf 139104396091621)) (node (node (lf 918828892453707908) (lf 125359358771296) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 119311441649815) (lf 2056419)) (node (lf 1269787) (lf 16845856923) (lf 139103053717709) (lf 1153061708313116862)) (node (lf 10773348923201055662084) (lf 6912794631) (lf 15504023779) (lf 3162411))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 123709085573265) (lf 62129856897071)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 1794139) (lf 1153058409375531192)) (node (lf 2214830101) (lf 8388976669) (lf 69825364451415) (lf 1157563659344281824)) (node (lf 30239724216359) (lf 4698177544) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 14698602707) (lf 140203773452463)) (node (lf 46732801122323) (lf 34088551759894) (lf 53332555817045) (lf 2072701)) (node (lf 12819112087) (lf 17114325175) (lf 14967070935) (lf 3244303)) (node (lf 127004935774343) (lf 6241755205) (lf 131407143297191) (lf 3293533))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (lf 62125695639569) (lf 119311307415701) (lf 132507192107217)) (node (lf 954862087519248530) (lf 136901614297257) (lf 105181121531399715726983196) (lf 69826438225983)) (node (lf 6509830173) (lf 46734412128261) (lf 141302345490649) (lf 3211553)) (node (lf 26391030824968) (lf 6376005711) (lf 1080992019110461608) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 1474612) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 7583965263) (lf 139104396091565)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 11289668611578937106450) (lf 999917878962176150) (lf 1859763)) (node (lf 10537361555) (lf 1024059) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 125905692598437) (lf 127008023109831) (lf 59930162520101) (lf 3309867))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 132505178579089) (lf 69826438291503)) (node (lf 5570207763) (lf 101167217918100) (lf 8255168603) (lf 8389615675)) (node (lf 3394345040695296950284) (lf 8523341883) (lf 12913288357932668993614) (lf 3219847)) (node (lf 56628540153895) (lf 745549) (lf 1892455) (lf 3293511))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 1744981) (lf 1144046262788145326)) (node (lf 46732801122309) (lf 105015777091751) (lf 51133398294557) (lf 141304224768237)) (node (lf 12819062935) (lf 516129) (lf 17114587351) (lf 3293461)) (node (lf 127005875298439) (lf 14027432133) (lf 1071984270166769830) (lf 3277151))) (node (node (node (lf 92368171745412) (lf 123159530176596) (lf 92368171745412) (lf 92368171745412)) (lf 132503030849705) (lf 990909030104334484) (lf 9445818464107210014896)) (node (lf 47832446984211) (lf 136351858475176) (lf 123709890978005) (lf 69826371108926)) (node (lf 15100813469) (lf 117111747289221) (lf 123709890961569) (lf 3326241)) (node (lf 101716168319113) (lf 5302181903) (lf 1941613) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 1835104) (lf 1089541) (lf 1089541)) (lf 368677) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 2951695242168969052168) (lf 138553766936676) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12550856883) (lf 123709622509781) (lf 141303956185305)) (node (lf 12550627475) (lf 434221) (lf 9298154428528259072156) (lf 141304224751857)) (node (lf 99517413499013) (lf 117661570228358) (lf 59380406698020) (lf 3277107))) (node (node (node (lf 13221666949) (lf 98967321215016) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 5839167571) (lf 13503584176538181550126)) (node (lf 10134659219) (lf 1499191) (lf 14832853203) (lf 13946306041455445753914)) (node (lf 720662262378037388) (lf 69823216705591) (lf 15101321435) (lf 3293443)) (node (lf 10846928735012546469894) (lf 1794253) (lf 60480052543558) (lf 3244363))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 50583239802900) (lf 62129856946225)) (node (lf 117108525670547) (lf 100617327796375) (lf 53332555767837) (lf 140754468946156)) (node (lf 855771900466610318) (lf 1613893) (lf 53332690051153) (lf 3227927)) (node (lf 1384489) (lf 14832738501) (lf 128108608659625) (lf 3162467))) (node (node (node (lf 86321394720901) (lf 136353669906516) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 52232641372183) (lf 9445818463007429755056)) (node (lf 1252047979033059334) (lf 483379) (lf 121510733455517) (lf 141304358887647)) (node (lf 1351717) (lf 125358017388676) (lf 8302034753247350751392) (lf 3260709)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 68727060930637) (lf 3277179)))) (node (node (node (node (lf 2483200005) (lf 2031736) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 7583965201) (lf 1135037413527748780)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 123159866687700) (lf 140754200363224)) (node (lf 1286173) (lf 1024045) (lf 69825498701915) (lf 1157564759124410608)) (node (lf 810742502202318980) (lf 5436399625) (lf 130307766132901) (lf 3277119))) (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 5839151123) (lf 140203907735759)) (node (lf 7748434236364146507923) (lf 34638307581975) (lf 14698569883) (lf 17114816731)) (node (lf 990878240020267148) (lf 140200551866551) (lf 140202833862863) (lf 3211529)) (node (lf 100617059377319) (lf 5436448837) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 119311307530437) (lf 62129789599792)) (node (lf 117110136348821) (lf 855785096552431766) (lf 68725718556749) (lf 2089087)) (node (lf 999903581619536014) (lf 6778691653) (lf 53332622934096) (lf 3195163)) (node (lf 26940786647049) (lf 15906480269) (lf 136905372803301) (lf 3178861))) (node (node (node (lf 95118293049477) (lf 125358687682646) (lf 95118293049477) (lf 95118293049477)) (lf 1080961229026295952) (lf 51682885550102) (lf 811091)) (node (lf 12282159239) (lf 12819325107) (lf 123709890928797) (lf 140203773386943)) (node (lf 55528894308389) (lf 6912860231) (lf 9445746396616225063072) (lf 3227943)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 68726792429613) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 138548129792016) (lf 155653) (lf 155653)) (lf 1532077) (lf 8781650092566125265038) (lf 132507057823949)) (node (node (lf 1216014781417381894) (lf 126458870415456) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3557187603) (lf 122609976631495) (lf 2056403)) (node (lf 1270046982634954770) (lf 1126004372998078618) (lf 121510330736797) (lf 1148555359906676926)) (node (lf 10773348927599370608644) (lf 56630687948871) (lf 15436906723) (lf 3195179))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 1062946280693858444) (lf 132505178595473) (lf 69826572574799)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 6376104027) (lf 2056315)) (node (lf 2214830093) (lf 11658900732827557789724) (lf 69825364418639) (lf 3162371)) (node (lf 25841275035655) (lf 5369282568) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 14430134419) (lf 131407143362735)) (node (lf 29139004465157) (lf 105015777091763) (lf 68725987057755) (lf 8389615709)) (node (lf 14966595735) (lf 17114325167) (lf 17114587355) (lf 3178773)) (node (lf 100617059360903) (lf 7315497029) (lf 1071984270166999238) (lf 3342685))) (node (node (node (lf 9740061023700435124228) (lf 138550679928886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7583703057) (lf 990910679573217476) (lf 141303419347177)) (node (lf 954862087049461892) (lf 136901614280873) (lf 105181121531399715726917660) (lf 69827176546398)) (node (lf 6509830161) (lf 55531042021381) (lf 123710025179297) (lf 3244321)) (node (lf 101716168335525) (lf 7449747535) (lf 1117020816129425576) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 1490998) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 11745222791) (lf 126459138850916) (lf 11745222791) (lf 11745222791)) (lf 12282405043) (lf 972895731106496662) (lf 1728691)) (node (lf 12550643867) (lf 3959857181) (lf 8265136760400524181660) (lf 141304358969585)) (node (lf 99517145063557) (lf 118211393151111) (lf 55531981545509) (lf 3326251))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 132506252353681) (lf 69826438094895)) (node (lf 3422740499) (lf 828761849185206420) (lf 6376087579) (lf 8523833435)) (node (lf 88521223397525) (lf 4228309039) (lf 12913288357382577635406) (lf 3227907)) (node (lf 56627600613383) (lf 745551) (lf 61029808365607) (lf 3342663))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 8781505959783715618958) (lf 51132995625029) (lf 1144045712428351662)) (node (lf 10182836931262867980292) (lf 105015777091735) (lf 68725718605853) (lf 141304224768221)) (node (lf 14966546583) (lf 4228259873) (lf 17114587343) (lf 3326229)) (node (lf 819750800968704134) (lf 14832771277) (lf 1071983720075411622) (lf 3293535))) (node (node (node (lf 92368641532038) (lf 125358553464916) (lf 92368641532038) (lf 92368641532038)) (lf 132503030849681) (lf 990910679573102740) (lf 8892402629997261095088)) (node (lf 47832446984199) (lf 136351858458792) (lf 139103322218715) (lf 572024230268092478)) (node (lf 15100813457) (lf 125907840311429) (lf 141302345441489) (lf 3178789)) (node (lf 128105521160357) (lf 7449862223) (lf 68727060930661) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 1867876) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 97316511015049) (lf 139653278580836) (lf 97316511015049) (lf 97316511015049)) (lf 12282388627) (lf 136903762043093) (lf 141303956185273)) (node (lf 14698111123) (lf 434205) (lf 9298167940976408625308) (lf 141304224751841)) (node (lf 125906229502117) (lf 126457663250566) (lf 55531914428452) (lf 3309875))) (node (node (node (lf 13221798021) (lf 100066832859176) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 6107603027) (lf 140203907735783)) (node (lf 10403094675) (lf 34638307680295) (lf 16846135515) (lf 17114833147)) (node (lf 8117288054694580748428) (lf 69823216672815) (lf 123710025162959) (lf 3318163)) (node (lf 10847144907794660253702) (lf 1794255) (lf 60480052543526) (lf 3260747))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 46734747664404) (lf 62129789829200)) (node (lf 117110136283283) (lf 855785096552530086) (lf 68725987057741) (lf 140754468946140)) (node (lf 999887088542466190) (lf 5704884293) (lf 53332690051105) (lf 3277079)) (node (lf 26940786663461) (lf 15906480325) (lf 136905372803303) (lf 3228003))) (node (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 51682885648454) (lf 1007715)) (node (lf 12282159251) (lf 1007675) (lf 139103053766813) (lf 141304358887615)) (node (lf 29140078370853) (lf 125358554259588) (lf 9445746397716005191840) (lf 3309861)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 68727060930605) (lf 3309947)))) (node (node (node (node (lf 4630683653) (lf 2064508) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 62128917192721) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187621) (lf 136354006221012) (lf 140754200363192)) (node (lf 2214830107) (lf 1024029) (lf 53332690001999) (lf 1157564759124410592)) (node (lf 1026915284316102788) (lf 5436383241) (lf 128108474179749) (lf 3326271))) (node (node (node (lf 2617319431) (lf 125355600674856) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 14430150867) (lf 140203907735727)) (node (lf 1220629) (lf 34088551858214) (lf 16846119067) (lf 17114816699)) (node (lf 990879889489035404) (lf 17114325179) (lf 15101321423) (lf 3293449)) (node (lf 127005338443943) (lf 6241787981) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 1140924423) (lf 125356540198966) (lf 1140924423) (lf 1140924423)) (lf 7583703085) (lf 117112149942421) (lf 62129655382064)) (node (lf 117110136283269) (lf 855784546461073558) (lf 51132995575837) (lf 69827243663455)) (node (lf 999903581216882830) (lf 5704818693) (lf 53332622934048) (lf 3293467)) (node (lf 26391030841380) (lf 8707854109071898083468) (lf 132506789388457) (lf 3244397))) (node (node (node (lf 112710479093893) (lf 126458199326806) (lf 112710479093893) (lf 112710479093893)) (lf 1080961228892078224) (lf 122610110882003) (lf 811059)) (node (lf 14429642887) (lf 12819325083) (lf 139103322218701) (lf 1153061709118554334)) (node (lf 55528088969221) (lf 5302181895) (lf 1859683) (lf 3260711)) (node (lf 385069) (lf 16040714439) (lf 13429734148748914294828) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 1277980) (lf 155655) (lf 155655)) (lf 1532079) (lf 1712209) (lf 132507057823917)) (node (node (lf 9731956871) (lf 131956428636256) (lf 9731956871) (lf 9731956871)) (lf 3959873587) (lf 122609976533143) (lf 2056371)) (node (lf 1270064576834273307) (lf 483381) (lf 139103053717661) (lf 141304359002361)) (node (lf 99517413531813) (lf 56630687883271) (lf 1876069) (lf 3244331))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 8255152219) (lf 8523849851)) (node (lf 6241394717) (lf 1564735) (lf 12913153249393756520526) (lf 3187075)) (node (lf 56628003282983) (lf 5369266184) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 10134560903) (lf 100067638165556) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 14698569875) (lf 140203773255855)) (node (lf 46731190509573) (lf 101717107957927) (lf 53332555816989) (lf 8389501021)) (node (lf 14966841505) (lf 1144019321196298414) (lf 140202699579599) (lf 3227925)) (node (lf 127005875364007) (lf 7315628109) (lf 1071984270166999206) (lf 3211615))) (node (node (node (lf 92918464454791) (lf 139650191573046) (lf 92918464454791) (lf 92918464454791)) (lf 91882494582086001678942224) (lf 990910679573217428) (lf 141303419347121)) (node (lf 954862087519248516) (lf 101717040857256) (lf 105181121517887267174711324) (lf 69827176546366)) (node (lf 1297089471455658000) (lf 11953940565911115702276) (lf 123709890961617) (lf 3277089)) (node (lf 101716705222823) (lf 6375989319) (lf 1117024664621465768) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 1736788) (lf 1204359) (lf 1204359)) (lf 401453) (lf 6510223437) (lf 139104127590605)) (node (node (lf 13892706439) (lf 131956697071716) (lf 13892706439) (lf 13892706439)) (lf 12550840499) (lf 999917878962077846) (lf 137454121795762)) (node (lf 14698127515) (lf 8389091381) (lf 9298167940976811344028) (lf 141304358969569)) (node (lf 125906229469349) (lf 127007486173319) (lf 59930162274341) (lf 3178801))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1080987069898670284) (lf 13503521126143398363182)) (node (lf 5570224147) (lf 99517749035156) (lf 4501428942933745877018) (lf 8523833403)) (node (lf 86322065875085) (lf 8523341879) (lf 123710025195735) (lf 3252619)) (node (lf 56628540203047) (lf 181425459019852) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 51132995510293) (lf 1974385)) (node (lf 10182981046450943836164) (lf 101717107859607) (lf 53332555767885) (lf 141304224653533)) (node (lf 12819062927) (lf 401441) (lf 9371954918371161194702) (lf 3162391)) (node (lf 1035927981531660455) (lf 15906513101) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 92368641532036) (lf 126458065109076) (lf 92368641532036) (lf 92368641532036)) (lf 97318390276241) (lf 1761367) (lf 9445818464107209818288)) (node (lf 1252030384766599174) (lf 1531963) (lf 123709890977949) (lf 141304358985967)) (node (lf 123705863938193) (lf 125908377182341) (lf 141302345441441) (lf 3195173)) (node (lf 128105521225897) (lf 7449731087) (lf 62129722662989) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 1884262) (lf 2483101701) (lf 2483101701)) (lf 892973) (lf 7584096337) (lf 1080994217999302828)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 136904298930391) (lf 141303956054201)) (node (lf 14698373275) (lf 1024053) (lf 1826911) (lf 141304224686305)) (node (lf 125905692565637) (lf 5436399685) (lf 59380406452260) (lf 3277117))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 5704933395) (lf 132507192058063)) (node (lf 14161191059) (lf 34638307680279) (lf 14832853147) (lf 16980599003)) (node (lf 990879889489084564) (lf 11732696719070832541742) (lf 140202833862871) (lf 3326211)) (node (lf 10847144912192706764806) (lf 14631420108) (lf 56631426072614) (lf 3293515))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (lf 7583703087) (lf 50583239688212) (lf 62129789829168)) (node (lf 99516339626117) (lf 855785096552530070) (lf 53332555702301) (lf 139105000063196)) (node (lf 999903581619568790) (lf 6778626117) (lf 53332689952801) (lf 3293463)) (node (lf 22542605918217) (lf 13758931085) (lf 132506789404841) (lf 3309923))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 51682885648406) (lf 1007699)) (node (lf 14429642899) (lf 4228341787) (lf 123709890928845) (lf 140204578824415)) (node (lf 55528357437477) (lf 1630279) (lf 9445746397716005126304) (lf 3326245)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 62129722466349) (lf 3342715)))) (node (node (node (node (lf 4630814725) (lf 2080894) (lf 4630814725) (lf 4630814725)) (lf 11611185293) (lf 101553901350691461298487312) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140480991253) (lf 136354476007638) (lf 140754200232120)) (node (lf 1946378261) (lf 3557138461) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 1026919682362613892) (lf 5369282628) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 4764803079) (lf 126455112319016) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 14698586323) (lf 132507191861423)) (node (lf 29139004465171) (lf 34088551858198) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 12819112091) (lf 12819292335) (lf 17114603743) (lf 3326217)) (node (lf 100616656707719) (lf 7315529805) (lf 128108608413863) (lf 3244381))) (node (node (node (lf 2751537159) (lf 126456051843126) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 121510599237829) (lf 132507192107241)) (node (lf 810733704834072708) (lf 101717107974313) (lf 68725718556701) (lf 69827243663423)) (node (lf 1318945) (lf 6778560517) (lf 53332622835744) (lf 3326235)) (node (lf 22542538801160) (lf 1695823) (lf 136904835899561) (lf 3309933))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 119311441748119) (lf 679987)) (node (lf 14429905047) (lf 16845889723) (lf 123709890863261) (lf 1153061709118554302)) (node (lf 55528894275589) (lf 6912925767) (lf 6913040483) (lf 3309863)) (node (lf 483373) (lf 13893165199) (lf 13429788193594314162220) (lf 98965710602256))))) (node (node (node (node (node (lf 141838207991812) (lf 1376296) (lf 141838207991812) (lf 141838207991812)) (lf 12483674284) (lf 6510223439) (lf 139104396091597)) (node (node (lf 11745239183) (lf 138553498501216) (lf 11745239183) (lf 11745239183)) (lf 3691405331) (lf 999917878962176198) (lf 1859795)) (node (lf 1270064576834265106) (lf 483357) (lf 139103053652125) (lf 141304359002353)) (node (lf 95119098552453) (lf 12027736550504854511622) (lf 59930162520133) (lf 3260715))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 123709085556881) (lf 69826438291535)) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (lf 101167217918116) (lf 6376087635) (lf 8389615707)) (node (lf 6241361941) (lf 4228341815) (lf 12913288357932669026382) (lf 3195139)) (node (lf 30239321546759) (lf 647245) (lf 1062977070777794724) (lf 3260743))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 981902380739747986) (lf 1080995317645164718)) (node (lf 46732801187861) (lf 101717107957911) (lf 68725718605909) (lf 68727664902236)) (node (lf 10403111055) (lf 516145) (lf 14967038159) (lf 3277077)) (node (lf 127005338427527) (lf 3984911095072614285324) (lf 1044962122311188646) (lf 3244383))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 972894631594852500) (lf 9445818464107210014928)) (node (lf 1237015) (lf 136351858475188) (lf 105181121531399715324264476) (lf 69827176415294)) (node (lf 10805813393) (lf 125908377247941) (lf 141302345474265) (lf 3293473)) (node (lf 101716705222821) (lf 7449731143) (lf 1117024664621449384) (lf 3309935)))) (node (node (node (node (lf 9798992004) (lf 1753174) (lf 9798992004) (lf 9798992004)) (lf 7315267629) (lf 7583965261) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 136354743648356) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 999917328870719638) (lf 2039929)) (node (lf 120407060603027) (lf 8389091357) (lf 9298167940976811278492) (lf 141304358904033)) (node (lf 125905424130181) (lf 127008023044231) (lf 59380406698052) (lf 3227955))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 1728595) (lf 13503584177088541343790)) (node (lf 3025491222364862709779) (lf 101167217803412) (lf 14967087323) (lf 8255135803)) (node (lf 121506572230805) (lf 8523341871) (lf 140202833862875) (lf 3260675)) (node (lf 56628540137479) (lf 1695949) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 13355835527) (lf 136351522422836) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 50583239802948) (lf 62129856946257)) (node (lf 99516339626131) (lf 105015642841255) (lf 68725987057749) (lf 1153060609606910172)) (node (lf 14966841499) (lf 4161142816) (lf 1843297) (lf 3211543)) (node (lf 1035923583082487942) (lf 14027432077) (lf 136904835916005) (lf 3342687))) (node (node (node (lf 9887652997286160605188) (lf 131955623329876) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 132503030833321) (lf 52232641470487) (lf 9445818464106941382832)) (node (lf 1252047976952643590) (lf 516155) (lf 139103053766869) (lf 141304358985919)) (node (lf 123156108116112) (lf 116561924366468) (lf 9445746397716005191888) (lf 3227941)) (node (lf 128105521160329) (lf 4058707078566841466894) (lf 62129722662957) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 1966192) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 6510223377) (lf 1135039063399170220)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 837769598330101906) (lf 136904298930389) (lf 136904835801273)) (node (lf 981886983818403986) (lf 368669) (lf 53332690034775) (lf 141303956250849)) (node (lf 125906229436549) (lf 4765294601) (lf 130307766132933) (lf 3326269))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 4058562945784431820814) (lf 6107619411) (lf 132507192058031)) (node (lf 14161240211) (lf 30239992635415) (lf 14967070931) (lf 16980598971)) (node (lf 990879889489084556) (lf 12819325111) (lf 15101321431) (lf 3350935)) (node (lf 10847144912193109417990) (lf 1679437) (lf 60480052314150) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703017) (lf 121510599237843) (lf 508967238280806448)) (node (lf 117108525670533) (lf 828762948696850582) (lf 68725987057693) (lf 140754468831452)) (node (lf 999903581619568782) (lf 5167947781) (lf 53332555735073) (lf 3326231)) (node (lf 26940786663433) (lf 15906611405) (lf 136904835915945) (lf 3342691))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 47834259308566) (lf 1007667)) (node (lf 118209782145171) (lf 8254906427) (lf 139103322218709) (lf 140204578824383)) (node (lf 29139809902597) (lf 5839118407) (lf 9445746397715736690848) (lf 3211559)) (node (lf 8560118009301034123400) (lf 14027448463) (lf 68726792429645) (lf 1179664)))) (node (node (node (node (lf 2508919334607006007301) (lf 92369446043676) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218149) (lf 132506252353743) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557072917) (lf 136354476007636) (lf 136904768684216)) (node (lf 6241361947) (lf 8389042221) (lf 69825498701903) (lf 1157564758855909600)) (node (lf 1368103) (lf 43985163288584) (lf 1062977070778040516) (lf 3178821))) (node (node (node (lf 2617434119) (lf 131952670539816) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 14295916691) (lf 140203773452495)) (node (lf 46731190509587) (lf 30239925518358) (lf 1810525) (lf 1144052860663316666)) (node (lf 10805764239) (lf 140200551833775) (lf 140202699612375) (lf 3293453)) (node (lf 127005875314855) (lf 5436448781) (lf 127008828350631) (lf 3277149))) (node (node (node (lf 2751537157) (lf 131953610063926) (lf 2751537157) (lf 2751537157)) (lf 7583703081) (lf 121510599237781) (lf 141303419363565)) (node (lf 954848892909928580) (lf 136901614297269) (lf 68725718491165) (lf 69827243532351)) (node (lf 2214830097) (lf 55531042086981) (lf 53332488618016) (lf 3178785)) (node (lf 26391030841352) (lf 5436465223) (lf 136905372803241) (lf 3342701))) (node (node (node (lf 918828891648401540) (lf 139652339056726) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 122610110881991) (lf 67076786634802)) (node (lf 118209782145159) (lf 12550824091) (lf 139103322218653) (lf 1153061709118423230)) (node (lf 10773132750418941878276) (lf 5839052807) (lf 194620404039779) (lf 3326247)) (node (lf 163831125229612) (lf 16040845519) (lf 13429788191944442740780) (lf 100065222246416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca454c37d08e5 0x1a455c3830a36 0xaba456c0e901d6 0xb52457c0d50322) (w 0x62c15748b18516 0x1a9437348b381aa 0x22de2188474916b 0x1b1c45cc675089d)) (q (w 0x22f61ac85949177 0x19d437348bf8bd6 0x230e1ea807e9183 0xafa462c545090d) (w 0xaea463c5b50cf6 0x7fc19988c98342 0x1cb43b587850302 0x1c391872b0e4a))) (q (q (w 0x233634485c49197 0x1852467c61d0dc9 0xf4c156818d030a 0x1bea468c68b08b6) (w 0x19dc15e48d38d06 0x11d246bc6e711ab 0x34400748d98cfa 0x236e23184650062)) (q (w 0x1b3a46ec27f0579 0x10c422848df8d66 0xab40f482a891c3 0x424067813083d3) (w 0xa4c148811691c7 0x1dee3f2877a91cb 0x21aa473c70511bd 0x23a643788730c02)))) (q (q (q (w 0x11ca475c57d0b61 0x180446f48ed8862 0x23c63f787ae91df 0x1c24479c6b30da5) (w 0x23de1a1820691eb 0xb6247cc7050d31 0x19e42c948fb8682 0x23fe1a082d491fb)) (q (w 0x1b8a480c80b103a 0x241623989038cea 0x1b42483c18d0b45 0xa2c47f49098d66) (w 0x243619686e69217 0x1d62487c1c100ad 0x1d3c07647598fde 0x244e0c282069223))) (q (q (w 0xaea48ac74f01dd 0xa82117c233045e 0x17a436a491784fe 0x123248dc4bf1233) (w 0x180436b491d8a92 0x1cce3998754923f 0xeb43c487cd0f69 0x6f416b475583fe)) (q (w 0x248e14782a89243 0x34c007492581a6 0xfa41f68904924f 0xfb625f86d287d3) (w 0x1cdc3c541298252 0x10ec232478b83fe 0x24a633d8592920b 0xd3a495c6b7040d))))) (q (q (q (q (w 0x1fac3a8492d864a 0x24be28284648ea3 0x24c627885030769 0x81a3abc7370ead) (w 0x181c36b4933842e 0x172249bc507126b 0x6e416c4939837e 0x24f619c82069277)) (q (w 0x1a6a49fc5eb1025 0x133c40d49418e0a 0x2516171869a9287 0x114a4a3c5e90dad) (w 0x1aac37349498862 0x253634582d69297 0x15ba4a7c6b50979 0x9f416b495189f6))) (q (q (w 0x255627983b492a7 0x7fa4abc67d08a5 0x13fc36947898f12 0x256e1e883b492b3) (w 0x43e222810f0979 0x236a222c28b0551 0x36c493495d9262 0x2586038809492bf)) (q (w 0x25744b1c31b1009 0x259640d880d0876 0x259e40482df1015 0xaea4b4c32d069d) (w 0x1684409496b865a 0x20224b6c5e90bd6 0xf4c30b496f8626 0x25ce35e868c92e3)))) (q (q (q (w 0x3a4bac7111035 0xc5440d49778162 0x25b24bdc80912f3 0x97c0ed865b02e2) (w 0x14144bd497d882a 0x201402a868311b6 0x23c43f048db92de 0x2606316897f875a)) (q (w 0x25724c1c17103b5 0x257602a83910876 0x7442de82e50d3d 0x261e28e8472930b) (w 0x1c0c346881d085e 0xdd44c282c9058a 0x16f434f85bf0b82 0xe2440783f911b6))) (q (q (w 0x236e4b7880512ba 0x25ac40e870512f1 0x201c0df880b04fe 0x1a640cf880911b6) (w 0x25f440d48db8b7a 0x67c382870b102e 0x1a7c17188070d32 0x20140b0896892fb)) (q (w 0x19dc486495d92ba 0x25924c2c51d12d6 0x257412f88170e22 0x20744c2880f0712) (w 0xb8c4b3880712fa 0x1a7c34c88db0532 0x16fc2de8055033e 0xc4c40248db8892)))))) (q (q (q (q (q (w 0x25960ac816712bb 0x19bc333821b04ea 0x25f60b1855c84eb 0x205c20a89650fee) (w 0xb840e282c904ea 0x14744b3880b059a 0x202213ac19f130a 0x262e1718989862a)) (q (w 0xb24120881b0396 0x207437d87010d66 0x1acc37d427584ea 0x9d634a8274931b) (w 0x1caa4c7c0610fed 0x1c3c289918fd6 0x26562cf893e9327 0x167c2d1821f0c2d))) (q (q (w 0x266635f868c932f 0x67c0df89851015 0x26760bc81da9337 0x168c307802f0331) (w 0x20244ce88130b3e 0x196a4cfc80712be 0x268e2cf89a18bd2 0x5e44d2c2af1011)) (q (w 0x268c0ed881302e2 0x16f402a819f133e 0x193436c871d0b7e 0x267e403825f0a9e) (w 0x267c4d1c3510739 0x9d434d84151336 0xe441fe83f107f2 0x16f41ba80550b82)))) (q (q (q (w 0x266e46d8493101e 0x55a4cfc3750739 0x12b42ad810102ba 0x1ebc1d684c3086e) (w 0xcbc31687e10e52 0x147445a86e3064a 0x26443d841018d4a 0x269e1d680071323)) (q (w 0x267c080c40d0201 0xcbc316499f901e 0x1a9445a89a98dc6 0x56c0b388e49357) (w 0x2662472c2d502b2 0x202c47282cf066e 0x206a472c0e7115a 0x5c1d141018202))) (q (q (w 0x1ca43f089aa9333 0x1b6421788e50e4e 0x25f423c87f71036 0x267c080899908e6) (w 0x206c407851d06ea 0x1c9c39489108203 0xecc0804729800e 0xe441fc83fd07ba)) (q (w 0x266c40b871100aa 0xfe413a869b0b52 0x203c1c883fd07e2 0x17042df88db0926) (w 0x1562080c5bd00aa 0x1a1438148e589a6 0x22b440589010682 0x258a456c0e7103a))))) (q (q (q (q (w 0x2622480c15b0212 0x2404377868d051e 0x22b4008800f1203 0xeb43d8872d0e56) (w 0x2074073846f11ca 0x2402472c437085e 0xaa44c44901885e 0x5640ad81170256)) (q (w 0x4ae34286bb0dde 0xa5c0c5895f055d 0x90416782f90396 0x3c09587030d1a) (w 0xafa095c42f1202 0xdb44cb4297833e 0x240615388088ddf 0x3a488c5eb0cb5))) (q (q (w 0x204c377899981e6 0x6fc403825f1222 0x239409582971016 0x17042de80550cfa) (w 0x206c40e880f0b7e 0x265a095c817082a 0x16fc2de83751346 0xeb214bc817082a)) (q (w 0x11dc28b88ad1322 0xe741aa835d08e6 0xa2c15548ad882a 0x264612f865a91cb) (w 0x4ac14b88ad1025 0x2074382870b102e 0xfe413a869b0202 0xecc1ee83fd07e2)))) (q (q (q (w 0x124c4078391075e 0x16f402a837511b6 0x10c44c341018b82 0x265c1a8844e8257) (w 0x9d6406881b099e 0x204c14bc359089d 0x20743858275115b 0x10c440d84cf0256)) (q (w 0x207213ac375101a 0xebc13a8705130e 0xdd423684310722 0x20342df85bd00aa) (w 0x12fc2af42758202 0xa2c4b2880891b7 0x2724b2c2cf05a2 0x25ac405499b82ba))) (q (q (w 0x259613e819f12ca 0x267e0df89691015 0x267c40380610745 0x25943fb826302c6) (w 0x1054382881d06ea 0x1ad43468711102e 0x203c1c483b50882 0x12f24b2c5bf04ea)) (q (w 0x167a4cfc10d09e6 0xd441ac88130c1a 0x26b648c865a9357 0xaea4d7c60d0b41) (w 0x26ce19689b184fe 0xaea4dac27f057d 0x26ac1ce49b78cf6 0x16f41ba89651373))))))) (q (q (q (q (q (q (w 0x1054080880d0b7e 0x10b24b2c711102e 0x10542a789b99372 0x141c4aa49bb902e) (w 0x184c01883da92ab 0x2cc1da8207001e 0x4ec09b810d0216 0x1ad408740b392aa)) (q (w 0x1dc03883b5001e 0x157a4dec9550166 0x26fe20a84d102c2 0x59c4de49c1902e) (w 0x23c4dd89c1100a 0x1541ba89650486 0x40440685bf0b7a 0x1c4413a880f0712))) (q (q (w 0x26ee0bc859292cb 0xd124dcc3751371 0x26f60ac815305f6 0x2e239ac7370e69) (w 0x241c4094737851e 0x25c2483c35106b2 0x7e42d1821b0cca 0x25c6171818d0b42)) (q (w 0xc5440489070739 0x241e406881b06ea 0x113c4e0c6790b1d 0x27162f486c69387) (w 0x9cc40e866b0d4a 0x105c40b87f70e16 0x16f44838405082a 0x206c26785bf0b82)))) (q (q (q (w 0x3a483c101101a 0xaa44e3c0d5019e 0x20244b388050516 0x272615883150636) (w 0x72a4e5c2910d19 0x241c02a89cd9392 0x32a4e7c9651036 0xa1c227845106b6)) (q (w 0x1c943a182bb0cfa 0xc2418d81ff0f02 0x1a9426786c7042a 0x7144058315065a) (w 0x1c2c40e89cf044a 0x404406881b033e 0x8c09d49cf92ca 0x25404d800f0796))) (q (q (w 0x20143fb807711c6 0xc6c0ae81631012 0x157a4e8c34f062a 0xed44e889d38692) (w 0x97c38e87030d72 0x205c20a881b0a9e 0x15412182410472 0x133c40783890b82)) (q (w 0x273c080880d1036 0x9d44b28907100e 0x241c40d8055139a 0x17a44ca427592ca) (w 0x248e0678922920f 0x81a4b2c6a30dcd 0x35422249958522 0x11440528102939b))))) (q (q (q (q (w 0x24344e4880a814b 0x207440d86a50a2a 0x9d402a870b0e22 0x275635286c6939f) (w 0x14544ebc4150ab1 0x27664e7881704ea 0x1dc00780d50275 0x15040a883b50212)) (q (w 0x25f44b487f702ba 0x201c121824104be 0x259c16f82e30396 0xfe428a80551012) (w 0x26ca242c415090a 0x19e422949db833e 0x59c4dc80b293bb 0x25f41da87f700ee))) (q (q (w 0x714162868d0d6a 0x105424289db1016 0x15423f84830d3e 0x273c40b83f90a2a) (w 0x20742688805097e 0x2764267881b0e0a 0x153c2de85bf04ea 0xfe41c88101101a)) (q (w 0x1a32059c05504ea 0x31c22842758d6a 0x184c103448389a2 0x1b4c35a86b7076a) (w 0x1a62242c9550dae 0x16f42a7897d8932 0x26e6080846d0166 0x25b401989d106dd)))) (q (q (q (w 0x19a440b825f120e 0x133c35286c70bd2 0x56a483c32d101a 0x25b635a86d3096a) (w 0x26ac4b5867d089d 0xaea4b6c96d076a 0x163c40949cf8cee 0xed433d89ab0c1a)) (q (w 0x1b5c35a85e912d6 0x206c4b684bf0da6 0x90c1208239120e 0xb7c17188070396) (w 0x1540cf880912ce 0x40440685bf0b82 0x1a6423f84810712 0x16f434d89b9101e))) (q (q (w 0x121440245bf8166 0x121618a83131036 0xac414c82e50376 0x1a6c4dc880f0712) (w 0x20742df80b30b7a 0x16fc0e28484920f 0x26e440780b30712 0x121640e89071016)) (q (w 0x16f42dfc98b0d35 0x11fc1c849078166 0x72c120870107f2 0xc544b3496d80aa) (w 0x1214483896d0562 0x16f434d86990b82 0xb8c40449078166 0x1454476880e92db)))))) (q (q (q (q (q (w 0x1acc34c86fb08fe 0x241c40d498b86ea 0x203405984851316 0x2ce2e085bd0202) (w 0x40642d85eb10bd 0xed2242c4150abd 0x19bc33483f10c16 0x19bc10d8666920f)) (q (w 0x1c0423f86989317 0x26e624986989357 0x2746333898b0c31 0x72a4ecc3f90721) (w 0x1c024efc23903ca 0x1aec10349d993b2 0x278e12f81de93c3 0x12224f2c4150745))) (q (q (w 0xd6422a49e78a82 0x27ae4e285a093d3 0x1cae396872b000d 0x1262396c10b02a9) (w 0x25ca4f6c4490a9e 0x1e2c3f449738882 0x27c61ac885a93df 0xb524f9c3c30d8d)) (q (w 0x27d60e28995932a 0x11524fbc03306e5 0xa2c15349f98176 0x27f60dd820693f7) (w 0x27ea4c9c99303fd 0xb7c47249ff8326 0x280e20a839c9403 0x163a3c2c78503fd)))) (q (q (q (w 0x1ec41d64a058ce6 0x281e1ac839c8f63 0x12f2504c6850559 0x282e35c8543021a) (w 0x2672506c4d108a9 0xbc1544a0f84be 0x284e01280689423 0xab250ac0750445)) (q (w 0xb7c4fd4a1784fa 0x286e08583029433 0x168250ec2df1161 0xd442294a1f8c1e) (w 0x288e33b86e69443 0x13342274a2592d6 0x1c943918006944f 0x1c96268855a8e47))) (q (q (w 0x1c0a514c0e708f1 0x1acc37e4a2b8682 0x18b419489ee945b 0x28be37186e7046a) (w 0x4d2518c36d0b45 0x1541c84a338212 0x28de03a809a946b 0x11aa51cc2710135)) (q (w 0x14744214a3b86da 0xa4c3464a3d906e 0x42405c4a3f887e 0xa4c521c0d11483) (w 0xcec3814a45887e 0x29264dc8390948f 0x4d2525c7110cdd 0x10c42414a4d821a))))) (q (q (q (q (w 0x293e2f586c68907 0x1a32528c43b0911 0x1f1217fc30105fe 0x14ac180c3ad11e2) (w 0x72c19c870291e3 0x291a19cc2050d76 0x90c0474a478d76 0x294e352890c811f)) (q (w 0x26ac4ec4a558a3a 0x1540e582411357 0x295e359897a93b3 0x251452b853d0df5) (w 0x20442e085bd13b2 0xb244d549d98166 0x17042de805513b2 0x1a6a4d5c5bd0d36))) (q (q (w 0x26ac40e49d985be 0x295e38688109357 0x26ae05989ab103a 0x164252cc43b08cd) (w 0x19a252dc2a10cf6 0x1a7a52ec66f079a 0x19cc3754a5f8926 0x19e42d846eb8b62)) (q (w 0x13744704a6188ee 0x1a1410b82a694c7 0x272532c21b0da2 0x18743714a67810e) (w 0x29ae24b869c94d3 0x174c536c7170d35 0x173c2c085c694df 0x29ce03a813a94e3)))) (q (q (q (w 0x121a53ac641040d 0x284450c4a778a66 0x14b42434a118516 0x110c2454a798882) (w 0x23f42294a7b81ee 0x14f437f4a7d86b2 0x14c02a82d694ff 0x2a0e0b882ae9503)) (q (w 0x1922542c5110add 0x87409d4a8787f6 0x189c31487549513 0x2a3633c85b49517) (w 0x16c2547c5810b89 0x17a43684a918ce6 0x2a5620f85769527 0x2a5e20f85330aed))) (q (q (w 0x186c54cc3750b95 0x122c2de82d69537 0x67c07382d6953b 0x2a862e7869e953f) (w 0x184551c4190749 0x2a9e043824a954b 0x1652554c6850551 0xaa40b886851526)) (q (w 0x7141694a93855e 0x2ab654684769557 0x2942557c37d08f1 0xd442c94a518922) (w 0x2a0e05d8a829563 0x72a559c10b0269 0x18043684ab580a2 0x21bc30e886c956f)))))))) (q (q (q (q (q (q (q (w 0x2aee1be84769573 0x171a499c23b1265 0x1a0437e4abd8092 0x2b0634482a6957f) (w 0x1a561c6890555 0x1841d247358e6a 0x2b1e0e482d6958b 0x562564c37d0b6d)) (q (w 0xcfc49e4acb810e 0x2b360cb82aa927b 0xb5a567c24505a5 0x2b4614588b10482) (w 0x16ca569c6b7040e 0xc9416c4ad58afa 0x187432a4ad7833e 0x2b6e30d870295b3))) (q (q (w 0x200612f825d1001 0xcf416c824302b1 0x2b7e20c865a95bb 0x4ea570c42b013d) (w 0x15f42da4ae38056 0x1b52573c37d15cb 0x2bae2f48ae98d46 0x2b22576c21704ed)) (q (w 0x13404a4aef8c3a 0x2406f4af1808e 0x1441694af3801a 0x2bde20c87f695eb) (w 0x170a57cc4f708c9 0x1a943724afb8b02 0x218c18d882095fb 0x1bfc31d89e095ff)))) (q (q (q (w 0xc6c4154b018e02 0x23dc5804b039132 0x1692582c633148e 0x2c263678b078d02) (w 0x2784103833b0dfd 0x2c361ac88909617 0x2c3e015821d0335 0x23a461c02d1185)) (q (w 0xb7c508408f809a 0xfa629183e89423 0x1a398c731000d 0x1cbc00347278e4e) (w 0x1cbe3c081fe800f 0x7fa3c0c78303fd 0x1e3c14441ff8f0e 0x1e1e3c882888f07))) (q (q (w 0xeb2144c7930511 0x1ebc1d6478f8f5a 0x1e4e3d983ac8f23 0xeb23d6c7b50759) (w 0x1f4c2bf43ad8f6e 0x1ece3eb857e8f5f 0x15fa3dac7d50afd 0x1fc4358457f8fa2)) (q (w 0x1f463fa86b08f6f 0x1d32358c7f30d61 0x1fb4397474d8fda 0x1e3e3f6878e8e5f) (w 0x1db22bfc7ed0afd 0x1fbc393476d8fde 0x1e063f787808e4f 0x1d123c8c7ef0f21))))) (q (q (q (q (w 0x1fac3b747458fd6 0x1de63f587788edf 0x1e923d0c7eb0f41 0x1fac3c147a58fd6) (w 0x1ebe3f587ae8f07 0x1e9a3b8c7e50ee1 0x1f9400347a78fca 0x7fe3f281fe800f)) (q (w 0x1cea3c9c7e50f25 0x1f3439f473b8f9a 0x1d263e687488e7f 0x1d9a3adc7cd0eb5) (w 0x1f343d447678f9a 0x1ee63e687b88f53 0x1f2a3e0c7cd0f81 0x1f3439847cb8f9a))) (q (q (w 0x1eb63e687ac8e63 0x1dd23cdc79d0f35 0x1e743ae47758f3a 0x1dfe3ce877e8ebb) (w 0x1d2a39ec79d0e79 0x1e743cb474b8f3a 0x1da63ce87688f2f 0x25c23cec9f505b1)) (q (w 0x5e452d47cd8bba 0x1f560bc85948fa7 0x199a3ebc1bf0b8d 0x1b4a3f2c603084a) (w 0x13dc23287eb8d06 0x10bc1a884668fdb 0x98c2f58ade8fdf 0x83c1e187548fe3)))) (q (q (q (w 0x212a3f9c5910b26 0xdfc39547f586fa 0x212e23a84790872 0xd3a4b8c3591125) (w 0x62c15549f584c6 0x3a588c28b14b7 0x15ba589c94d037a 0x2c5e29c8b15883e)) (q (w 0x11a258cc5050dad 0x2bc416b4b1b86a2 0x186c3724b1d81fe 0x1a0435185cb163f) (w 0x2c8e356890c9643 0xa9a592c5491319 0x2c3c09d4b27805e 0x10d421989a69653))) (q (q (w 0x2cb620a83a49657 0x19e415781710b25 0x2cbe22a844f0176 0x24aa598c21f0c29) (w 0x24ae36b86d30436 0x1952599c6b30dfd 0x2cde2f48b358c36 0xaa4017821f0335)) (q (w 0x1b5c3698685054e 0x2cee0cf81da9673 0x252a59ec1a90b65 0x10441d64b3f8a32) (w 0x1a1436a4b418816 0x2d16341848a9687 0x196a5a3c1a915a9 0x105448dc55f1236)))))) (q (q (q (q (q (w 0x2d2e1468a1a9693 0x1ad42a08441133d 0x110c07a80b8933f 0x33c084828f169b) (w 0x1eb43ee85fe969f 0x2d4e14382bc96a3 0x113a5aac0bb08a5 0x14642ad4b578982)) (q (w 0x2cca5adc4c116b3 0x12fc4a34b5d8a92 0x2d861eb861496bf 0xaf25b1c53f0769) (w 0x15243814b658cfa 0x5c41564b678c36 0x2dae35b86d296d3 0x1e5619181ff0f29))) (q (q (w 0x66a5acc4c516b1 0xf540404b6d842e 0x2dc6019837096df 0x2dc25b9c5150dcd) (w 0x6a42da4b7187a6 0x2dde06c846496eb 0xf5c3694b798a0a 0x2df606d846496f7)) (q (w 0x2dfe2be861d0b61 0x2e060f0858d0cb5 0x2525c1c1a7057d 0x2e1e0428b8580ea) (w 0x194a5c4c4110abd 0xb41b84b8b87d6 0x36409d846907aa 0x3d407d800e971b)))) (q (q (q (w 0x8a411586e4971f 0x8a411586e89723 0xab414582e89727 0x1f642fe4b95855e) (w 0x2e661078b978f1e 0x8a411389cf1721 0x2e6e00d8594939f 0x2a9a5cec20f0bf9)) (q (w 0x1c1c4c64aa7867a 0x2e861a08b32973f 0x3a5d1c67b0b69 0x2e9e07f8ba581ee) (w 0x2ea611482270581 0x2eae2fb835f1385 0x2b525d6c0410b69 0x16425d7c22b044e))) (q (q (w 0xfac2d84bb18afa 0xfc5d64bb387ca 0x2ed62a486fe975b 0xaea5dbc549114d) (w 0x18cc3374bb9864a 0x2ef62be858e9777 0x16525cdc17b1735 0x1b4a5dfc3c1078a)) (q (w 0x2e625e0c2ad0d0a 0x1e2c3ef4bc3878a 0xca435686e6978b 0x2f2633d858e978f) (w 0x2eb25e5c3c50b1d 0x10ec2344bcd8afa 0x2f463838b5c979f 0x16525e9c5e90d9d))))) (q (q (q (q (w 0xf8c3714bd58bf2 0x19fa5ebc51f0aba 0xcc00745898b12 0x2f6e362859497b3) (w 0x1c825eec01903b9 0x2f7e37f87030c66 0x11a25f0c1c905b5 0x2e525f1c43b01b2)) (q (w 0xc943734b299652 0x2f9e07e82da97cb 0x16525f4c5150919 0xef44e14beb82e2) (w 0xdd45f44bed8772 0x2fbe3f1862c97d3 0x1b925f8c51f0dcd 0xf442874bf38d5a))) (q (q (w 0x18e44c64bf588ce 0x2fe6304890897ef 0x2fee04484230135 0x108c31a83890805) (w 0x200a5fec5470112 0x23ca3fcc7f90a0a 0xef445d48038e0e 0x1f742fd4bff8772)) (q (w 0x300e10a8c018f5a 0x1e22602c7e90c59 0xd3a603c24f04ae 0x7142e24c09865e) (w 0x1c1c5fc4c0b8c6e 0x303e3cc8334981b 0x1bfa608c6810e05 0x1acc3838bf9127a)))) (q (q (q (w 0x305621d848e9827 0x12b260bcbc70ea9 0x10cc227411d823a 0x306e35b86d49833) (w 0x16d260ec57d0b25 0x6a42be8b4707ce 0x308630d86e2983f 0x39c611c3750919)) (q (w 0x170c1228206984b 0x182434086b70b8e 0xdc2613c6d70da6 0x30a6232846707a2) (w 0x25a615c00b01a6 0x224211850f02ce 0x1adc368450f8766 0x26341238b0a985b))) (q (q (w 0x66a5fccbf91666 0x30be16f89fb1422 0x30c610386090da1 0x1652619c8fd089d) (w 0x256c2334c3582ea 0x1a042e2495b88ca 0x174c38586330df6 0x1bec34085c2986f)) (q (w 0x30dc31980b31873 0x2c0261bc70b0ba6 0x14643d64c3b8686 0x14643d84c3d8a3e) (w 0x10cc5ab4c3f8a3e 0x10ec249846496af 0x310e38589b89883 0x23fa622c711126d))))))) (q (q (q (q (q (q (w 0x1c144844c4781fa 0x312e1458c469893 0x270a626c19f05ad 0x312436985e9097e) (w 0xfec3814c4f8d66 0x314e1f8842c98a3 0x157a62ac4cf0ab5 0x1a1415544138826)) (q (w 0x31661ba848e98af 0x1a1c2e34c5b81ce 0x17ac4e14c5d891e 0x2c3c0984c5f899e) (w 0x1a9c3634c61855a 0x235e19688d698c7 0x171c2e182450395 0x2c9e59382a898cb))) (q (q (w 0x2634633c2470c8d 0x2dec6244c699666 0x31b6221800e98d7 0x2bb2637c6a50dc5) (w 0x274211ec097047a 0x1dc09d4c718c72 0x181c28088de98e7 0x9ac043809a98eb)) (q (w 0x18ec1a186fc98ef 0x2aae19e8aaa98f3 0x25263dc0d90551 0x87c50c4c7d810a) (w 0x1c143598c2f0da2 0x2c3c34582ac985f 0x8f611e809e98ff 0x1572640c70b0d31)))) (q (q (q (w 0x320e203839d07ca 0xd3a642c0d90559 0x17dc2c74baf975e 0x9a41034c8786aa) (w 0xf4c1b84c8984de 0x2ece5d9855c9917 0xaea646cc8311e1 0x16c2647c32b035a)) (q (w 0x2ecc648c3e307be 0x324e3f0862e9767 0x325604e80210135 0x5fa64bc53f090d) (w 0x26ac2e24c998426 0x326e36c85c31357 0x16e464ec3fb0725 0x144c1d8850c8b73))) (q (q (w 0x144e20b855c8a1b 0x20264fc0eb0365 0x8604d809d0042 0x194a040c1610e49) (w 0x1c4c34e4ca18c3a 0x3296386869c9947 0x1b3a653c5eb0ca9 0x17a456f4ca98e2a)) (q (w 0x111c3464cab84c6 0x32be27b846a995b 0x1bea658c6010d9d 0xd641d045b98b72) (w 0x2af60238abc9967 0xb6265ac5e90b1d 0x17040e74cb78386 0x157265cc055048a))))) (q (q (q (q (w 0x1c4434e4cbb882a 0x32fe20d865a997b 0x330624483f90725 0xde42d84cc38916) (w 0x18743744cc58c3e 0x332603a809e998f 0x22a2665c60f0da9 0x64c2d04ccd951a)) (q (w 0x174c34d4ccf8c0a 0x170c05985c499a3 0x334e2c085a08167 0x3356203874b0759) (w 0x1c2c66bc5d90d35 0x173c2c0859e99b3 0x2b3e1238ace99b7 0x3cc66ec0f9001d))) (q (q (w 0x338621d848a99bf 0x2872671c1c914e1 0x335a57ac28b15ea 0x1440e74ce58e22) (w 0x33a60cf82d899cf 0x33ae2e785810165 0x1b8a676c5cf0d35 0x84c5cb4cef8c46)) (q (w 0xfa61f483ee99e3 0x1ec21f7c62306ee 0x164a679c17f0ede 0x12444824cf586b2) (w 0x33de11c81ce920b 0x2b3267cc4f70dad 0x3fc6704cfb81aa 0x33fe07c82d699fb)))) (q (q (q (w 0x114a680c2630cb1 0x52c09949c19382 0x129c22841438286 0x1604346414b8946) (w 0x118c01884649a07 0xaa41478bd89a0b 0x1212683c469055e 0x186c6754d0982c2)) (q (w 0x343628e80809a17 0x562687c63b0e01 0x344e3808d118492 0x1c5468ac42b0ae9) (w 0x346631986fa9a2f 0x18e468dc5390e01 0x347e10f81989a3b 0x1c02690c59d08d1))) (q (q (w 0x152c3804d238a7a 0x141436a4d258c72 0x34a635989589a4f 0x122a695c4210aed) (w 0x1222696c48907f2 0x1c145994d2f8926 0x11941e884669a63 0x2fd65fa84649a67)) (q (w 0x1a6269ac25d069d 0xcb43724d378ba6 0x34ee2e786989a73 0x122269ec70d0d31) (w 0x123269fc48700a6 0x34fa6a0c0fb0716 0x19226a1c43b0926 0x171c2e181c707fe)))))) (q (q (q (q (q (w 0x351e07d848e9a8b 0x352624a87170d31 0x122a6a5c6010b41 0x5a42b94d4d80a2) (w 0x354619682bc9a9f 0x181c1b84d5384fe 0x319c37f4d558c02 0x6a44c24d578df6)) (q (w 0x35661c5848e930b 0x356e35b84bb022d 0x357625c84b508c9 0x7ae15481eb0559) (w 0x15ba6afc6831a7d 0x10fc2324d618a6a 0x30b63008c2c9ac7 0x168a6b2c2210c2d))) (q (q (w 0x14b44a74d678b02 0xfcc1fa8700929f 0x118c34186ce87e7 0x19fa6b4c3c9079a) (w 0x106432c4d6b8d4a 0x110469f4d6d84c6 0x35c62eb869e9adf 0x186c6b9c25f0cb1)) (q (w 0xdbc01882ae9aeb 0x63452f85a3135e 0x1dc04f4d7785c6 0x1c1c5fc4d798852) (w 0x35ee31e866897f3 0x121a6bec6390cdd 0x133c2274d7f8726 0x279e22089e69b03)))) (q (q (q (w 0x7d26c1c4410911 0xd0416d41f5837e 0x361e38a891e9b0b 0x1acc30087070d9d) (w 0x362e118862e9b13 0x2f4a6c6c7050d39 0x1a6a5e9c58f097e 0x1c2c34d4d8f8e22)) (q (w 0x364e12e81e09b23 0xb5a6cac4f708c5 0x174c6c74d97837e 0x366e25f86d49b33) (w 0x6da5fbc53917ed 0x8740cc4d9d8ef2 0x10743dc877c9b3f 0x1ee616e82a8883b))) (q (q (w 0x368616e818d11c9 0x31c26d1c4610b45 0x31c638783af083e 0x81c4f0833b1695) (w 0x3696138826b1697 0x1234244838f18d9 0xe3c042890e98db 0xc9c0518992921f)) (q (w 0x369e15d8c8f057e 0x11da6d4c23f0c91 0x128c1d64dab8862 0xccc3aa4dad878a) (w 0x125c34c4daf8662 0x36ce01981989b63 0x6c26dac711123d 0x36de2d885b50462))))) (q (q (q (q (w 0x163a6dcc5810fad 0x306c1034dbb8bd6 0x30406487349837 0xd0c3828bb49b7b) (w 0x88404d4bb58d66 0x34c39b4dbf8436 0x11044a74dc1887e 0x332c103494f89d6)) (q (w 0x45a6e1c33d066e 0x24f45164dc585f6 0x325e2208c969b8f 0x16926e4c3950ab1) (w 0x17446dc4dcb8c22 0x3ac5c181809b73 0x1e243c287310ede 0x92420086469707))) (q (q (w 0xafc02184769b9b 0x10c455d4dcf81d6 0x296e06d8a5a9ba3 0x11a2490c0ff1241) (w 0x145423a4ab19562 0x7145474dd38e06 0x240e4818474951f 0xdba6eac68b0555)) (q (w 0x64c50f4dd7832e 0x376e0e882e89bb3 0x246a6eec6331459 0x377e131841b02c6) (w 0xe72487c065121d 0x14543804de18786 0x105432c4de38c36 0x379e1e9836e9bcb)))) (q (q (q (w 0x1a0c2474de9804e 0x12226f6c7031bd7 0x12546524def8d06 0x37ce386869a9be3) (w 0x37d6352851d0dc5 0x157a6fbc4dd052d 0x25fc3174df9882e 0x37f61fd83909bf7)) (q (w 0x38063eb8dff8b8a 0x1a7a701c6331935 0x88430a4e0585c2 0x13345c44e0787b2) (w 0x382622e8cda9713 0x1b4a705c68308d1 0x19d44c34e0d8a0a 0x196a707cbd707be))) (q (q (w 0x286a708c3c50776 0x1c2c6684a1b8522 0x380e2e98e0299a3 0x19a433883f50c95) (w 0x3856019836e9c27 0x385e30486331b8d 0x386621d849115f1 0x2bd26b2c3d91ac9)) (q (w 0x10ec6974af585be 0x37763838ddc9a5f 0x2c5a588c2dd1621 0xf2c6b44b178e1e) (w 0x243e07d890e9ad3 0x31aa5d5c4d91755 0xebc2874c6b8d66 0xfbe29183ee8a1f))))))))) (q (q (q (q (q (q (q (q (w 0x313a6bbc5dd1aed 0x240364c4f8e0a 0x80413d406b80d6 0x2c072406d84f2) (w 0x10fc61540e181c2 0x9e63828c6a81cb 0x2ffa13dc3bb17d9 0x10241f74bed89b2)) (q (w 0x2ffe0bc891687df 0x30ae26084cd0759 0x247a635c57d1375 0x1a0c6904e1b89fe) (w 0x141436986d71782 0x2dc42344e1d81b2 0x1b4c5e086d70d06 0x1f525b8c50501b2))) (q (q (w 0x4ea5afc29716be 0x387e36b8e079c0e 0xbbc0518bad1325 0xafc0ed82a10452) (w 0x264e0d4827f1362 0x6a44c9820d03b5 0x264c00982a09327 0x5f4150499384fe)) (q (w 0x388e21882969c43 0x3452712c7091319 0xb8434d4d158e1e 0x2c3c0b4813a9c4f) (w 0x1ad427986d29c53 0x38b62c1868c9c57 0xe8a717c3d30dad 0xb7c34e4e31880a)))) (q (q (q (w 0x38d61e88e149c67 0x36f46154e378b42 0xa5c71dc4531c73 0x38fe2ef8e269c7b) (w 0xaea720c49b0ae5 0x39161778e4385e2 0x8a44dbc9b70b65 0x166c1b842298456)) (q (w 0xdf42d84e478066 0x1a32725c57d1c93 0x182436b4e4d8d66 0x394627d83b49c9f) (w 0x19e42284e5389d6 0x395e01d81b09cab 0x39663c887c50a4d 0x19e41aa85ed0b1d))) (q (q (w 0x3976220848e9cb7 0x397e0748287057d 0x398626c89f3089d 0x32a731c2310c61) (w 0xe8a732c7230e86 0x399e1bb88ed07c2 0x60a734c20b0305 0x19043814e6b8ed6)) (q (w 0x29d653a85ca9cdb 0x3992737c7051319 0x2caa738c0e901d6 0x17c4228845506b6) (w 0x13fc36a4e738d8a 0x39de29a848e9ceb 0x39e621284fd0ae9 0x39ee11382310cb1))))) (q (q (q (q (w 0x3652677c67519dd 0x83c5a84e7d8922 0x1ee273fc6530cb2 0xfc07747b98516) (w 0x1232740c2bd0576 0x1d52741c0450092 0x164c2c883c30bde 0x1aac29086e29d0b)) (q (w 0x3a260b581529d0f 0x1d52745c8d50dc9 0xed2746c5210a46 0x2e82747c4270842) (w 0x1a1c2344e918e12 0x15741dd855a9d27 0x3a5e38886989d2b 0x381274cc4070ea9))) (q (q (w 0x124c4074e9b8bba 0x1c444374e9d9032 0x1c4471f4e9f90e6 0x1cc43be81b29c7f) (w 0x3a8e3c987be9d43 0x2032752cd8f1035 0xb5a753c68f1d3a 0x17442e24ea9919a)) (q (w 0x6c2755c581037e 0x328a756c7850ef2 0xf7c4d34ca3892a 0x101c1bb839c9d5f) (w 0x110c07b84889d63 0x38be1e88e2e9d67 0x204a75ac1790541 0x1a242f485eb0b4a)))) (q (q (q (w 0x7dc01281f09d6f 0x3aee34286ce9d73 0x4ea57bcaf7102d 0xf843294ebd8442) (w 0x165275fc6230dc6 0x3b061ac8453053e 0x3b0e291837708e5 0x27ea607c1ff181d)) (q (w 0xe3c2e34ec585ba 0x28c7324ec78382 0x146c28b87b09d93 0x3b36115862c9d97) (w 0x269a767c93d0e05 0x31405f8ed186a6 0xddc2188a63089e 0xb7452d4ed386fe))) (q (q (w 0x3b5606d846894b7 0x2a6245fc179117d 0x1241c84a99833e 0x3b66397879e9daf) (w 0x351a76dc5cd0b89 0x6a44d84d47871e 0x3b7e35288ce9dbb 0x1d52611cc230b6d)) (q (w 0x6a40ef4ee18be6 0xb4c67382d49dc7 0x3b96251875499cf 0x28a2773c37d0739) (w 0x172c514c2db06ea 0x16846d9859e9dd3 0x3bae07484749b67 0x3bb6029804f1379)))))) (q (q (q (q (q (w 0xe42777c72908ed 0x10ec73e4ef1892a 0x13dc21d8d049cfb 0x3bd64a684889de7) (w 0x3bde3bb82110f01 0x3be646786731c91 0x79e15481e70559 0xb0277dc28b05a5)) (q (w 0x39c55d4efd88e2 0x3c0600c817e9dff 0x3c0e10882150b21 0x3792782c2350ea9) (w 0xc443c54f078c3a 0x23044544f09860a 0x6a45d1896a9e17 0x3c3639a87aa9747))) (q (q (w 0xc24787c3190ea9 0x3c4e1ac8c6a9e23 0x333248ac7271229 0x3ac5564ccd86fa) (w 0x1dbc3c24f15870a 0x1a9c26386c69e2f 0x3c6e1928d229e33 0x3c7607e894d091d)) (q (w 0x1ca278fc5151449 0x3bf45124f218182 0x3bf60d4832d1746 0x1d526a6c0551a99) (w 0x147465d4f238c42 0x105428e85589e4b 0x17bc2f687549e4f 0x3cae02783929e53)))) (q (q (q (w 0x1692796c35908a5 0x32642c74f2f82e2 0x189c3714c998b26 0x131c60c4f318a3e) (w 0x11ca79ac3591e67 0x3cde1be84370a42 0x3ce60ba825703c1 0x10fc14980f31485)) (q (w 0x5ec1b185929487 0x6ac1c28ae49e77 0xe941e0855e9e7b 0x2f2c2af4f3f881a) (w 0x2fca7a0c40d06aa 0x8c43c54f438652 0x3d1e0cf82d29e8b 0x1caa327c64f15f9))) (q (q (w 0x1b1a7a4c785034e 0x1d527a5c6a70946 0x18943c24f4d881e 0x3d4616e88b09e9f) (w 0x1caa7a9c20d0ea9 0x14c1c84f558026 0x3d663528a689eaf 0x2527adc3591b75)) (q (w 0x15f47ad4f5d829a 0x83e10786529eb7 0xd541ce4f5f8cb2 0x3d8e266855e9ec3) (w 0x1dda17ac2f50209 0xeec3294f658f02 0x6ca7b3c5f10d8e 0x3f45284f659eca))))) (q (q (q (q (w 0xcbc19487889ed3 0x3db654888ce9ed7 0x39827b7cbcd1b55 0x2c1b74f718862) (w 0x3dd61f383ac9ee7 0x16ca51dc0d71475 0x18745348f778ce6 0x3dee0d48e5e9ef3)) (q (w 0xa5a74cc4c31d31 0x6a46664f7d899e 0x134c206855e9eff 0x3e0e28b87549f03) (w 0xd3a209c4d30825 0x1caa7c2c2530656 0x6bc78a4f8781d6 0x8b411a85b29f13))) (q (q (w 0x3a0400387528b67 0x3e361498a409f17 0x196a7c7c35b08a9 0x264c0ee4f91842a) (w 0x2cba4c9c1790afa 0xd6447e4f9386b2 0x3e561cb844e91fb 0x123a7cbc1631a69)) (q (w 0x3243954f998092 0xfac1f086589f37 0x3e7e18b8f6a9f3b 0x11cc7d0c0411d91) (w 0x3a327d1c431116e 0x196432a827b0bde 0x3e96194832f0dc2 0x3e9e009817b03c1)))) (q (q (q (w 0x206c7d4c53d1d21 0x3eb6090834e9f57 0x1cd27d7c3e508ed 0x1c245994fb181d6) (w 0x3ed62518c189f67 0xe140ef80391b55 0x90c0e74fb78356 0x113a7dcc159009a)) (q (w 0x19fa5e5c35f1796 0xf9c6374fbb894a 0xe161c28f6e9f7b 0x3dbe3c987bf09c5) (w 0x138a7dfc6331319 0x10c479643ab8756 0x3f0e29e8d149f83 0x14f41a0870f0e01))) (q (q (w 0x3f1643188a70c66 0x2fca7e3c3411bb9 0x3dac2918fc99d9a 0x1e127e6c7851f97) (w 0x2ca23f1c7e31f92 0x13f409d4fc989fe 0x3f260b48fc89f9f 0xeb47e8c35f089d)) (q (w 0x269a7e9c7351856 0x6da7eac1a91cbe 0x3f5e0ee81e1044e 0xa227ecc04303b9) (w 0x386a0fec18303fa 0x22244508e1b8e2a 0xa2c6c24fdb9126 0x6da7eec863114e))))))) (q (q (q (q (q (q (w 0x39a40c181df03f6 0x1ac433f4fdf9fae 0x1ddc3b98fde9fc3 0xeb27f1c7270e62) (w 0xf942908fe586a6 0x20ba7f3c43108ee 0x77a7edc8a71fb6 0x196a7f4c1dd1cd2)) (q (w 0x3e7c1a74feb84c6 0x1d527f6cc071f3f 0x39027f7cc6f07ce 0x3dc41d64ff182d2) (w 0x3fce29085230d4a 0x1b9c37484a51ee9 0x3fba7bac7311ed6 0x3fbe63788b5046a))) (q (q (w 0x206c694c7091a51 0x20747fbc8051feb 0x3ea44054ff99022 0x19041a18a2c9ff7) (w 0x3ff638a88a0945b 0x1ec43b587791fbd 0xadc7f44fff8f1e 0x1dfc7ef50018cfe)) (q (w 0x400e2bf87b30ed6 0x400c33f84a51ffd 0x40027ffcfe30156 0xeb43d98773094a) (w 0x3ffc07487350e62 0x10c41bb839706fa 0x3b27ffc0410782 0xd6c7ff50018e66)))) (q (q (q (w 0x3ffe2188473116e 0x131c802c3090ea9 0x40261848780a00f 0x401c1c18fd70eee) (w 0x7840ee822704ae 0x402e1e08017003a 0x40361ad8377134d 0x10c42288fff08a5)) (q (w 0x1cd47ba4fff9f82 0x36766ce87849eeb 0x331a179c2f30cfd 0x171a56bcf7915ae) (w 0x2f9416a500f8392 0x17a45f550118d46 0x269a5f5c6d71782 0x404e06284c909b6))) (q (q (w 0x7825eec01317b9 0x3b3280ac0130032 0x405412f825713de 0xf9c11890131f46) (w 0x3bf419686e9144a 0x10c423980410146 0x301a80bcbc7116e 0x28c80a9001a002)) (q (w 0x2f1c80b87290082 0x11cc0208fff0146 0x3fe280bc8b70862 0x31439450198d82) (w 0x205c0b68fc2a037 0x204440e88050fee 0x3e8c80a825d04be 0x23d440e501d897e))))) (q (q (q (q (w 0x206c25f8811203f 0x405c80e84dd2043 0x1c1c36950179ffe 0x207480ec6b3102e) (w 0x39c7ee825f2047 0xf7c1f386529fbb 0x409e14c9016a04b 0x11cc814c0410e51)) (q (w 0xcb46038faca057 0x28c398902b178e 0x409c227801b1d92 0x22dc21884730082) (w 0x252a813c2991ffe 0xd4c7f4900d0572 0x104398877306b2 0x40ae45b843108e6))) (q (q (w 0x97c3fb8ae1102d 0x332a570c24d04ba 0xcf437382070d46 0xe5c0ef4ccb864a) (w 0x2b8466582d9033e 0x5a409b88130216 0xa84011802902f2 0x3dd4050828301c6)) (q (w 0x22dc239804101ce 0x10c422983c1097e 0x112407088090622 0x7841a38a2281c3) (w 0x38e00b801d0542 0x724570c079001d 0x205c7bc88150f3a 0x332c16c819f1b0e)))) (q (q (q (w 0x204c09a813b0216 0xa84402817902d2 0x38405082830626 0xf0418880e31eea) (w 0x11cc02080e708a6 0x12fc40488b70862 0x332e0648f2081c3 0x202c66580e108a1)) (q (w 0x22dc21884730082 0x38c7ba40e19012 0x3c8622983110782 0x3dd639583110f09) (w 0x3dd406480e308a5 0x38407489b30342 0x202440882eb178e 0x11cc02090270d1e))) (q (q (w 0xeb2070c8b70862 0x1b9c1f380e38d56 0xd1c3c58f758dd2 0xf9c7b74f79849e) (w 0x40b637386e90d56 0xe5c1be81b703bd 0x40b419787850ef2 0x252a7bcc3131ef2)) (q (w 0x5cc465900d0662 0x9fc074891702f2 0xf0445b84730082 0x252e218845108a6) (w 0x3f8e00d83591fc5 0x10c423983972055 0x1f4c10a85fca057 0x245c0bb894aa05f)))))) (q (q (q (q (q (w 0x40c631286e89297 0x5e413f81731195 0x409e81388089197 0x11cc0208bc71ef1) (w 0x114422983c1116e 0xc347f74f798862 0x11cc0b98f79098e 0x10c422884530782)) (q (w 0xa841418f20861b 0x11cc020830d1e43 0xc362188451116e 0xc347bcc0411995) (w 0xc3645b843108e6 0x1e12070c0e11035 0xc7e45a831f0666 0x3827f7c08500ad))) (q (q (w 0x3243958b23063e 0x409c18680e91296 0x10c445b84730082 0xc36051901a81c3) (w 0x1e443bd88ab1fad 0x1334076874f0ea6 0x6c00c844f16ae 0x1041868fa30026)) (q (w 0x22dc051843108e6 0x1344815844e861b 0x10c423980411d92 0xc7e18688b70146) (w 0x1eb412c87e71d99 0x3dd41f386ad0f16 0x6a426686e90dce 0x113c5ab8b930572)))) (q (q (q (w 0x6c00c901503ba 0x3ffc186831f0026 0x3842188473116e 0x3dac11886e8861b) (w 0x1d541cb8b9303be 0x2f1c26684c10f5a 0x114c239817306ee 0x1144790843108a2)) (q (w 0x22dc21884730082 0x10c423980411996 0x1334793431f916e 0x3dd40d083e70c5a) (w 0xcb476e89b10dd2 0xc7c4a58dbd0fd2 0x10c42398041061a 0x217a070c0e1116e))) (q (q (w 0xc3643289f111de 0x222c4468e1711bd 0x23d4442431f9126 0xc7c58486011142) (w 0x2bea186c351061a 0x224a18fc5cd0c66 0x22ae42d88811f52 0x237e02081770e51)) (q (w 0x40a400b900103c1 0x10446f82a10502 0x22dc218847308a6 0x2284384888491bf) (w 0xdf41ca865b061a 0x22ac2d285e90c02 0x19fc2bd8351097e 0x227a186c431094a))))) (q (q (q (q (w 0x22640ef8e7b1f8a 0x221c1be8397072a 0xc540bc8171061a 0xddc3c7430d849e) (w 0x23be1e084e30f76 0x19fc3c2837d0f5d 0xc5447784a5061a 0x5e42188313060a)) (q (w 0x1eb43da430d82e6 0x3f824a5c37706fa 0x2c261bb894b0f5a 0xa82591c7b50cfd) (w 0x114c46f8283061a 0x3ffc218847308a2 0x9443c2430d81c2 0xf142ff48df84b2))) (q (q (w 0x136426387b09c2f 0xdf41cb8fe29e43 0xeae1d383aa9f8b 0x10c42398f790619) (w 0xeec20e4fe1916e 0xe947eb825d04be 0x3e8c0098019202a 0xdf47e2844f2026)) (q (w 0x1ca220ec43106ee 0x28c20e4fe38146 0x10c42398041061a 0x3eea186cfe1116e) (w 0x5e41e0900d0f6a 0x9fc48b845108a6 0x1e1220ec37d0862 0x369a7ddc1db0342)))) (q (q (q (w 0x5dc48b4fe18352 0x1cc420e50018192 0x301c7dd501ba002 0xa7c7ddc311060a) (w 0x4004813c7310e56 0x406e07480eb2036 0x113a815cfe5089d 0x40ce0f083972026)) (q (w 0x60a81ad013052d 0x1cc43b990330422 0x301c357900ca067 0xd4c7f482b70cfe) (w 0x1dcc80b844f072e 0x1cc41be87b52066 0x406c7ff8fa306ee 0x22dc07480eb08e6))) (q (q (w 0x472357c431061a 0x47626e84310d4e 0xddc81a46a79da6 0x3a40758fa30862) (w 0x10c4239901b1ffe 0x1abe357830d116e 0x113a769c6770d8d 0x3ffc357801b202e)) (q (w 0xc3445b84732036 0xc14584430d8862 0x7842ac84c10536 0x11cc1cb839506a6) (w 0x38ec22746af8862 0xddc45b80410d5e 0x1572357c43108e6 0x38ec1ca9017869a)))))))) (q (q (q (q (q (q (q (w 0x38ee1bb80410862 0x38ec6e4cdc9089d 0xbcc5844e3b8862 0x10c44a5900d0506) (w 0x30ac6de84532037 0xddc21884c1099a 0x11cc71d86aea067 0x3722357c431116e)) (q (w 0x10c423986af099e 0x2132357c30d01c2 0x214c42488511b12 0x2c244a582f29093) (w 0x67c4248fdd056e 0x7840ee847304be 0x22dc7d180130032 0x130425f80e10862))) (q (q (w 0xc3426884cf099a 0x3e8a070c6af1ffe 0x113c2ad801b02c2 0x6c7d048498862) (w 0x10c445b844f08e6 0x3ffc07088489c77 0x1ca2070c30d0d5e 0x104398872b1f76)) (q (w 0x30445b843108e6 0x10c40bc8f2d0192 0xf7c80b46af81c2 0x3e9c5cd825f1732) (w 0x130426684d11f46 0x1abc7ff80e1061a 0xc325ccc43108e6 0x1abc7ff8b991092)))) (q (q (q (w 0xd8c08e8eae9733 0x2eac2278e3b0ab2 0x11cc0208b99099e 0xc3421888b70146) (w 0x3863578fff01c2 0x217c307893d1665 0x4763598cb10d9e 0xc3638487071109)) (q (w 0x2232357c37f2035 0x205a5ccc85b1826 0x3abe5cc811d0e0e 0xe8a7d1c04d039d) (w 0xdfc8064fdd8072 0x1acc55b4fff86a6 0x2e6440b90178e0e 0x2074070881b0a2a))) (q (q (w 0x146c3e083aa9733 0x17f45cb83130fba 0x1f4c0a58311177e 0x17f60bc843108a2) (w 0x3f6280dcba110b1 0xd645af4fd9807a 0x40de218830d206b 0x3cf45d08fbf10b9)) (q (w 0x2d7c1af8ecb0e56 0x205c28a84310e0e 0x217606080c9206e 0x206a81bc03903b9) (w 0x217607085fd10ba 0x161438a897116bd 0x11dc01f903692e3 0x145c7e98b5f9fb2))))) (q (q (q (q (w 0x22844b888890a36 0x324060885d114e 0x10c45cc81790bfa 0xc4c271485d81c2) (w 0xf044b8c7930f7e 0x2d7a5ccc45108a6 0xeb47e9cdbd053e 0x40de1a984311fb3)) (q (w 0x204440287151fe1 0x1a3c81b844f097e 0x31c28a846d0892 0x147429085231732) (w 0x205c218885d01c2 0x93c12b8fcca073 0xa7c0cf81db1f9b 0x1fa42c085cd0b8e))) (q (q (w 0x1cd439587311132 0xe7402e837506fa 0x3dbc1dd889f074a 0x40e44489037089e) (w 0x2e6406380c90182 0x148c290851d0862 0x3f425ccc85d01c2 0x30439a83ad177e)) (q (w 0x5e42fe8b5f0192 0x217429085231732 0x1f6a2fec0e10862 0x15444b847db8e56) (w 0xc441e08b510cb6 0x3e7422884530296 0xf0c32d485d84be 0x2e667088f6e92e3)))) (q (q (q (w 0x2222708cffb1039 0x367a7e8ce112036 0x1c2440e4d9f8056 0x14547e888111ff7) (w 0x3e742518b989fa3 0x3f467e8881a9733 0x3f4c5a089710759 0x10c442e825f1f3a)) (q (w 0x3f4c61549718a2e 0x97c7ce8971089e 0x2d424b8c43110ba 0x196c1e18fd38622) (w 0x3f6280dc25f1f3a 0x113c290901b0772 0x31c4b88b991fa2 0x10c412f8f9d10ba))) (q (q (w 0xe8a2fec5fd01c2 0xa0c39a485d80ba 0x1f4c15083631b5a 0x25c60bc845108a6) (w 0xd8c14183e51ddd 0x10c422982a112e2 0x3b2c271497182f2 0xd642278bbf0946)) (q (w 0x3046de872b0f86 0x2d7c4b880c70192 0x38421885fd02f2 0x11dc07487228bfb) (w 0xf0427188ef0f76 0x1eee07480ae89c7 0x19fc1f585b70f69 0x1edc20e83ad0342)))))) (q (q (q (q (q (w 0x1cc439a88cb1706 0xc2c08f87bb000e 0x9fc0a58dcf2002 0x10c422884530782) (w 0x11da20ec91702e6 0x1cac35787b781d2 0x1074271851d1d96 0x1144229814b0782)) (q (w 0x10c413f8dcf2002 0x10740609026883b 0x4004218827f1b9e 0x19fc17b87d0883b) (w 0x9fc4d885b70f66 0x3b7437085b685ef 0x107407044e38352 0x18cc37e441d8bfa))) (q (q (w 0x1cc43958fba8d5f 0x10740bc89170182 0x17f413f90011b9e 0x2a2c2db441d8862) (w 0x1ebc3e281a50a4e 0x17f63d887910eaa 0x3b6a4b8c4a90cfd 0x10725c1c5810c66)) (q (w 0x3b423b441d862a 0xeb43a98edb87ca 0x3242188dbd000e 0x1741d04eef8182) (w 0x6a42db4fbb86fe 0x2aec1cb8fde9fa3 0x1cd40558fd988ee 0x390672088109fbf)))) (q (q (q (w 0x3f7c00182f10511 0x1eb41d687730efa 0x114422983c10296 0x1dec7eb42898862) (w 0x1d4c00e80170ef7 0x16c405580ed0e52 0xa241f283eb08ee 0xa2621884530cf6)) (q (w 0x21720fec77303f9 0x7f43d683e507c2 0xa24002800116be 0x1144229814b0782) (w 0x7f620e80e10862 0x2072144c3c11cb1 0x3ff4444411d823a 0x22ac6b9811d061a))) (q (q (w 0xa241f083eb1036 0x205a08ec4bf0a2a 0x204425f82899b0e 0x57c7cf485d9026) (w 0x18745914f9f84ba 0x84c0f04b238db6 0x35cc32a839b16a2 0x2c8e3d6825f1646)) (q (w 0x148c591885d1035 0x3840a581fd023a 0x10c422884530782 0xf847ee8476823b) (w 0xfc23b41fd87ca 0xdfc42ec05d1fd2 0x40fe87ad0ee6 0x1acc12f891a9647))))) (q (q (q (q (w 0x15442a9881d1d5e 0x10c42288eaf897e 0x47428e881b0a2a 0x136c5cc411d81c2) (w 0x1dcc3be8fd89ffb 0x3f1423b47738146 0x3f1600d84310e52 0xc345d08ab710bd)) (q (w 0x207440d88ab0d66 0x3f661928a7e9157 0x25647d488211f5a 0x207435988110e12) (w 0x206c28a88ab04be 0x1eb43b98fc49043 0x10c400d83531646 0x113c0938b988ee7))) (q (q (w 0x167a455c25f0ee6 0x14843b9501b8d02 0x2fc80950278a46 0x12fc1448812a027) (w 0x409c4088431089e 0x148421888ab1042 0x38440d88210a46 0x1dca144c11d083a)) (q (w 0x113a410c5170a36 0x145421888211d5e 0x474144881b0a3a 0xd3a08ec41d01c2) (w 0x1b7c33f4289824a 0x22ae18688f29043 0x1804757c5cd0b3d 0x226c4508581204f)))) (q (q (q (w 0x3e7281bc8ab1126 0xfac7e8903704be 0x40e672c903787ca 0x301a5a9c0e916a5) (w 0x78412b825f1f96 0x1f9c39a801d002e 0x148c59187ad075a 0x40e41968efd16a6)) (q (w 0x20845a94fcb86a2 0xd6c39a4821850e 0x40e621887b51042 0x1cd400e801703b9) (w 0x52c7e5503b9cbe 0x114422983c1097e 0x35cc44f4fcb8862 0x3f2e7e5881aa07b))) (q (q (w 0x97c80a8fad1cc9 0x410600983a4a07f 0x3fa2821cb83113d 0x3ac0d38477007a) (w 0x662822c76d0e4e 0x107440450478c1e 0x301c5b481e0a093 0x1ecc33f827d050a)) (q (w 0x6c05d87350e62 0x412c7ec8b52a097 0x2aec1bf86b30e12 0x3cba7ecc3970862) (w 0x97c32d81e10bd2 0x3cbc81388a09e5f 0x409e44d88930b02 0x3cbc1868fbf1109))))))) (q (q (q (q (q (q (w 0x3f6444088830b02 0xe5455d8397204e 0xd4428a843108e2 0xad481f48858952) (w 0x28c3d988ab0cfe 0x19ec5dc8700856b 0x6a47e885b50c36 0x301c5b481da9e5f)) (q (w 0x19fc13e8285056e 0x2ec3848f2f0f66 0x6c05187310e6a 0x196c10981da96d3) (w 0x19ec1cd825f1fc2 0x3cbc2da8fe9061a 0x1692186c01b0352 0xadc3068c071306))) (q (q (w 0x19fc2858581050a 0xc343d982b51106 0x14542248b691102 0x1cc439a835101c2) (w 0x1dac20e8e710232 0x11dc07580a30e46 0x221440e801b0862 0xad607084a10952)) (q (w 0x38415a83531cb1 0x40dc7298810856b 0x3f2c1a882b507ba 0x4124070841d023a) (w 0x97c7fe8e58856b 0x136c7ed430d8946 0xf9418688ab1cb2 0x4062186c4a3097e)))) (q (q (q (w 0x149c3e29045018a 0xc3423b80a30946 0x1f167e58431089e 0x1f14442c3e10739) (w 0x10c415a844f061a 0xad6070841d023a 0x3f9c16081a70e69 0x3eb2186c32d16a6)) (q (w 0x40fc39587311f9a 0x1f8418680eb1ce2 0x2d4c218801b208a 0x1e02186cefd065a) (w 0x39943f0901504ae 0x68481f90130c5a 0xb047458285034e 0x1e523e2c32d057a))) (q (q (w 0x1f8c3d7867f0d5a 0x7741278257056e 0x39c40098019202a 0x1f14075903f024e) (w 0x2d4c77e830d089e 0x3f2c2188523065a 0x1ab415a881a8d5b 0xad6070841d023a)) (q (w 0x19fa356c5811d5d 0x1b0415a47c5850a 0xdf47e847e383a2 0x397c5ee80ca9157) (w 0xeb41dc855e96d3 0x6c732873502c2 0x3abc1a98b229d5f 0x145c28d841d0862))))) (q (q (q (q (w 0x11343f181d101c2 0xc9c1a98b089f7f 0x3a40538b5308ee 0x1b0408e84311f7e) (w 0x3843f185170a3a 0xa141794fbf83a2 0xd3c159867e85e7 0x3f2e1798c070d62)) (q (w 0x1eb43a587b516d2 0x13442a984cd1856 0x10742188fbf089e 0x1f8c28e85170a36) (w 0x74407086c1023a 0x1ed47e5903a9f7f 0x133461587ad1646 0x3efc22884530aa6))) (q (q (w 0x1b0408e841d0862 0x38428b851d0a36 0x3fa27dfc7e303a2 0x1dac227855f0736) (w 0x399439184d102c2 0x40ec1d64fcb97ba 0x3f2c2288453099a 0x3efc0d48e5f1e2a)) (q (w 0x4743f1851b0a2e 0x107407084310d82 0x1dc40c147e383a2 0x84c0c14f158e8e) (w 0x19fc17887869f7f 0x3efc3b587710afe 0x4743b984a91e96 0x7f45af80050036)))) (q (q (q (w 0x10c40e880e1083a 0x19fc1cb900283fb 0x3f1405180a708ee 0x6c0e8841d0862) (w 0x107407087730952 0x3eba2bfc1fd03a2 0x3840fe857f1fc6 0x7f621881d10036)) (q (w 0x1e3c3b883e510b9 0x406587430e8e 0x35ac72c457f800a 0x11dc05383e51296) (w 0x3b6a3c3cfe31cca 0x1ddc3be87910e66 0xc00980191fae 0x196a3c3c57f0f0e))) (q (q (w 0x2176329863104a2 0x3a3437282591d99 0x399414282b3202a 0x6843f388210cfe) (w 0x2da43d687af034e 0x137426c8f210e96 0x10742188ff30d4a 0xace0e880e10946)) (q (w 0x32a354c6a90f89 0xeb43a58abb0146 0x1dc473447c58036 0x39943a38b5f1f6e) (w 0x74420e84310196 0x40ec0d490388e8f 0x208626788e08ee3 0x1dc26b5c0f905b1)))))) (q (q (q (q (q (w 0x10c47f987ad1646 0x3842918521083a 0x1dca3b8c4d903a2 0x38428b851b083a) (w 0x39a62188d8103a2 0x3aba766cf7b0e8d 0x69e5a982c1034e 0xc2428b851b1e1d)) (q (w 0x3b6c1dc89d29db7 0xc6c73881a70656 0x133c6c0801b1cd2 0x384218851b0a2e) (w 0x32a4e9c1d1083a 0x36060028b5f1e2a 0x7f43a380a31575 0x10c4227801b0636))) (q (q (w 0x11dc1f28e5883fb 0x10742188ec90e8f 0x74407084a313a6 0x40243a74e6989b2) (w 0xf9423b8edb81da 0x40541278257200e 0x13642bf8e690006 0x38421881fd0946)) (q (w 0x7f618d81d1083a 0x1f243d789710a4d 0x397c0d081ff0f0a 0xf946c08e65014e) (w 0x274c18c8e7108ee 0x113c00d8ecd0612 0x10c40fe831b083a 0x1d1a4b8c1d101c2)))) (q (q (q (w 0x274c20e84311ce2 0x384251831b03fa 0x36064b884d903a2 0x1ebe3c287af0cfd) (w 0xadc734c3090d86 0x401c1f284771d9b 0x2f7412782570352 0x25c426c8d81202a)) (q (w 0x7f40e880e10862 0x15fc7648aba83fb 0xc6c3528f710f0e 0x10c420e852113a6) (w 0x15fe0e880e103fa 0x40541278257200d 0x10c43b9844f0afe 0x3842918521083a))) (q (q (w 0x7440fe86a51ee2 0x3bf4159844e8aff 0x7f4291857f061a 0x74420e80e10862) (w 0xace0b2834e83fb 0x60c0ed8061045a 0x1ecc12787750ed2 0x19fc18c90031cd2)) (q (w 0x75c159430d8d86 0x1e6419a83a300c2 0x6943c481ff0ece 0x1ca4055830d0b6e) (w 0xf941f083eb08ee 0xc641848b231cb2 0xace030816483af 0x10740eb430d8ece))))) (q (q (q (q (w 0x298c41080e10296 0x10c40fe845109b2 0x95c76d41d783a2 0x402c0f08477049e) (w 0x2c8c001801d002e 0x52c22884d908a6 0x744070841d03fa 0xc642fe457f8862)) (q (w 0x3f7c33f894b0612 0x1a947f987750efe 0x2c8c2bf81d70a46 0x3840a58453083a) (w 0x7f422884d91042 0x1e220ebc1d10862 0xd3c18c857f8656 0x1843548165180e))) (q (q (w 0x1cc473387610f6a 0x10745918a63208a 0x11dc07483eb1fa2 0x114c3b88e5907ca) (w 0x114426c88210296 0x10c40e880e103fa 0x95c76645fd83ae 0x5c0f081dd049e)) (q (w 0x11dc7e885fd003a 0x1dc472c83e507d6 0x1364410814b08a6 0x7f40eb843108a2) (w 0x3aba0ebc1d101c2 0x113c1dc80bf1646 0x584268855f08a2 0x145c28d841d0862)))) (q (q (q (w 0x7440eb82b501c2 0x3ffc0538b0883fb 0x69c19384770a3a 0x113c0fe801b1ce2) (w 0x145c28d843108a2 0x47420e82b501c2 0x113c1a981d103ae 0x39fc82141a78862)) (q (w 0x67c0d48e631132 0x1eb43f388a71122 0x114c591903a8bfb 0x30ac3a585fd16d2) (w 0x7f40d38551099a 0xad428d851d0a2e 0x10c43f181d7023a 0x4760e8841d01c2))) (q (q (w 0x69e0ef803908ed 0x3f5a0ebce230239 0x4c00c8f3b0afa 0x3df20fec0cb0002) (w 0x1d1a15ac11d0862 0x68c0d345fd8146 0x1e3c3978c0707ca 0x32c73287430e92)) (q (w 0x205c3878e408347 0xd6408e41a7903a 0x17f625185fc8d87 0x7f63a2877903f9) (w 0x3b4009877b0ea5 0x68a3a3cb5f1cca 0x1d1c00c81750612 0xf941f5847711d6)))))))))) (q (q (q (q (w 0x114c2fe81fd1e42 0x2eac20e84310d86 0x75c25182b5023a 0xd3a0fec1d101c2) (w 0x301c11881df0566 0x3dac37283090eaa 0xad43618bdb02ea 0x2eac29187ad0d4a)) (q (w 0x1da40eb84a3023a 0x74407081fd1fe6 0x7f608e84311bee 0x2f52159cdaf1cb1) (w 0xf941ac82b302ea 0x10c40748b5308ee 0x133c08e81fd1756 0x7f60e880e10946))) (q (q (w 0x68a159c6c503ad 0xacc5cd83090632 0x13740fe86c308a6 0x38421881d70946) (w 0x4745d581d1083a 0x7f680984528347 0x3cf45e58f3b1fa9 0x474218857d183e)) (q (w 0x186c48c86548567 0xd0440b870304be 0x20744058c130d66 0x3af430a42b58a2a) (w 0x4ec40186d507b2 0x12fc15a45fd8d66 0x14740d1881b03ae 0x2e6a15ac1d101c2)))) (q (q (q (w 0xc8a3a3cfa7173a 0x7541938595042a 0x1d1c06583a516a6 0x114c5b48e631ae6) (w 0x1e5c3ee87e70d86 0x133461587ad0e96 0xacc0eb84d10aa2 0x146c28e8517056a)) (q (w 0x47420e80e10862 0x75a159c1d10346 0xad60d182b32042 0x3f22191c1a31035) (w 0x3dbc402835f16aa 0xa22361c8110b0a 0x345c40b825f1f4a 0x1eb47cf87f702d6))) (q (w 0x10c440886c309b6 0x68c08e85150d1e 0x75c25184bf0566 0xad40e880e10a46) (w 0x74420e88090646 0x4760ff87c881c3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,515044718053547161499015979150),(53,11275468937),(54,131953274978448),(64,53332622876701),(71,113260906021007),(82,85232664866591971570057243),(89,9187550532977523703905),(112,66526292647977),(113,1837538475210555468),(114,1026939476591943827),(128,8855464076159572877366),(135,9224371956933029240979),(142,192968183365676),(148,633901773895721494031167029260),(149,572010484829167686),(161,8228238735114278961292),(165,52232909922324),(211,41210631961205089944812368298127523936),(243,815249400968585364),(244,815249400431542409),(245,1049438230926401684),(250,70126220762173494038659208),(254,28110661621870713897197574),(263,508967236401504301),(276,463901001477644326),(279,30239925592079),(286,594274089198451683344251977864),(314,1139534965237235890),(316,140204713124045),(317,55531042119757),(324,51131451834397),(331,55531511914578),(377,53881573171255),(378,1270064577169817627),(379,555361760671196352685141784152435233038374),(383,124258908332187),(384,192970331111500),(390,14942295067811167567881),(399,1148550411634647238),(412,77077802650513628523192454),(450,463926292795531271),(469,12839492374438441771036),(470,224306412503116),(500,38387453479846891496267846),(502,140754468946013),(503,69826572378191),(505,1153061706366836926),(521,563003284902903825),(546,101167352160404),(577,436896998315434013),(578,62128917282848),(625,38387195229924111663145001),(646,1135030266232471708),(647,623994625845600194305648066696),(649,53332622442513),(703,1819488887966720044),(708,4501496501875354517541),(729,56631426015279),(732,77380661420841873899577478),(735,1153058409375146109),(766,77078356079875578978869396),(807,4686036006805369921598),(851,309513422972698781974534529045),(852,563003834994483255),(854,1085497268072390852),(855,9445881521099398504638),(856,14905536733288342437946),(885,4685968447312394502206),(887,623994323909329235074650570885),(913,213856219611140),(914,436900846605959197),(915,216055242866692),(916,243207025469734916),(917,218254266122244),(918,8191210155471317213334),(919,213858904293420),(920,222652312633348),(921,3318039),(922,224851335888900),(923,7748447747163028619411),(925,3318025),(926,3350793),(927,3318029),(930,3252501),(932,3318037),(933,3350805),(934,3186967),(936,3252503),(938,3320765255823988736044),(939,3350807),(940,3219739),(941,3318043),(942,3350811),(947,3318049),(950,3219749),(951,3252517),(954,3350821),(956,3252519),(959,3350823),(960,216057927548972),(961,14646976032994075500562),(962,217707194990636),(964,222105241501740),(965,224854020571180),(967,213861052039244),(968,216060075294796),(969,220458121805900),(970,4575053767648745979932),(973,3350847),(974,8523251547150365327510),(976,3252549),(978,3252551),(979,3285319),(980,3318087),(982,222657145061452),(983,302088200883751101919889047596),(984,217709342736460),(985,224307217989731),(986,222108194734179),(987,391858252256043027),(988,100617462030484),(989,26297162090371741957390355),(992,3318109),(994,17115636078021473206967325891265527829),(997,3318111),(998,636377351706831180215142916232),(1000,15053110685878018850874),(1001,486444288650321940),(1002,486444289657053225),(1003,8560329705973257527465),(1005,200662080077828),(1010,77380144857964065217847501),(1013,140754468700371),(1014,9445872500154570547348),(1015,972894627433177157),(1016,68727060865041),(1017,250093509938992619872183500836),(1018,1035926876180766772),(1020,8154420226473410658320),(1024,131951059410985),(1025,140204713058524),(1040,563003285574426644),(1060,29319919527919615060901909),(1061,1787980734951243780),(1070,906210194089666827543739220009),(1090,52232104493124),(1108,56631157776466),(1109,495452589698506793),(1110,125350500278354),(1111,828761848849604741),(1112,855785096552554646),(1113,828761848581169285),(1114,69827377741886),(1115,51682885672982),(1116,67626139820100),(1117,563009333223923780),(1118,59380406591524),(1119,4612194980716322660393),(1120,69825297276990),(1121,108313439240333),(1122,9408812373322977894598),(1123,463909248217432086),(1124,279253416822562857),(1125,2576009637333004807194080471728132),(1126,1071984270166614182),(1127,572024230469492798),(1128,72544293892951421138411689),(1129,1153061708313116883),(1130,67624126308374),(1131,69825297047574),(1132,51682885394454),(1133,121502545084448),(1134,34088551882774),(1135,1783487578738401321),(1136,50583374045204),(1137,815239504021577868),(1138,828762948898160788),(1139,1148557009912430812),(1140,8744711522236567945300),(1141,60480052568134),(1142,51682885673030),(1143,307038147393944828785136803868),(1144,4649007398023202455628),(1145,140754603188444),(1146,140204712927452),(1147,140200551858348),(1148,1148557009912398040),(1149,1148519072331514006),(1150,55531042136100),(1151,1148519072331612310),(1152,101167016476724),(1153,572017632124526614),(1154,1013430876867567764),(1155,633898146676441616215547707565),(1156,140754603188460),(1157,1148519072331636886),(1158,69827176415287),(1159,1040449722765156487),(1160,563012082606932016),(1161,837769048171552933),(1162,387322213545590788),(1163,30240126828564),(1164,139104999932013),(1165,76473781971622239651889184),(1166,1148536666665304214),(1167,1153060609002873052),(1168,7932928714643804070023),(1169,101167217746067),(1170,117110337872019),(1171,959366236432547972),(1172,55529901023268),(1173,1153060607593160878),(1174,12818186272),(1175,9335025395928627650708),(1176,121510330744989),(1177,105015844151461),(1178,1153060609002799309),(1179,1153060609002676381),(1180,8781695141206178586793),(1181,7010591510958125162646),(1182,140200551833772),(1183,125352715100269),(1184,1148557009912398008),(1185,138544975421525),(1186,1153058409375244457),(1187,140754468700269),(1188,47834460618772),(1190,950360688727212182),(1191,1139534415481462938),(1192,77380587521269540660576461),(1193,828762947891413043),(1194,139103053660317),(1195,46733808001044),(1196,1153060609606819997),(1197,8043753310768959438996),(1198,1278005),(1199,117110136283270),(1200,53198639728292136364343429),(1201,1278077),(1202,137997232881726),(1203,136901613240372),(1204,69822679744544),(1205,69822679760934),(1206,136901614182452),(1207,1474589),(1209,1017933926738911410),(1210,141303956250748),(1211,83023128215684),(1212,2064437),(1213,2064564),(1214,9445854489604888641748),(1215,201766424133708),(1216,33854018585810625662386222),(1217,90712930852902),(1218,4685936918815998140457),(1219,572010484829143110),(1220,1474685),(1221,9445818464106941382829),(1222,1153061709319880926),(1223,9664012297),(1224,62129655382057),(1225,3800484172986658922534),(1226,7010591510958058078358),(1227,76171182117838041390874820),(1228,100615448477828),(1229,7674638247921714266145),(1230,454892702644117542),(1231,139102919516317),(1232,130299711848496),(1233,13221101638),(1234,101166076821556),(1235,3320765255821304053764),(1236,906210496653181138927253831743),(1237,75264413966151874183225470),(1238,9335178522157738754096),(1239,9335097462319832735908),(1240,34088551882790),(1241,69822679785510),(1242,30240126844950),(1243,495452588020785190),(1244,1153058409375523029),(1245,454917442998018089),(1246,76774980719648480066453646),(1247,62128917225501),(1248,486444290798026772),(1249,486444291267928132),(1250,130300517498972),(1251,99516339626118),(1252,136901479678077),(1253,1126024165750956215),(1254,828762948898103429),(1255,69822679752751),(1256,633901471333153050184327495884),(1258,69827377856604),(1259,62128917299292),(1260,1153058409375260853),(1261,91817744195637),(1262,54431530385428),(1263,833265998501306502),(1264,140204578291884),(1265,62125158744072),(1266,62128917102600),(1267,120411020517526),(1268,55531511914516),(1269,70126147164337935236415580),(1270,119311373705301),(1271,201764276387884),(1272,1026920776303419446),(1273,563017029805252677),(1274,62126567981073),(1275,125358554259621),(1276,81919790981188),(1277,101167352160420),(1278,1040433780048076967),(1279,1031425482020004013),(1280,1121496924677243028),(1281,62128917102660),(1282,67627213692996),(1283,55531042111558),(1284,138000857333908),(1285,1148538865957093533),(1286,436895897662758932),(1287,508962286787174438),(1288,136901480063109),(1289,92370050818182),(1290,8707655931444088512657),(1291,99516809379891),(1292,136901480063140),(1293,1126004372998119581),(1294,1121500773102297238),(1295,9335097462319832473764),(1296,108307600261140),(1297,69825297104947),(1298,572008833883758630),(1299,436895898602676292),(1300,60151070112832410555760727),(1301,1148555359906676919),(1302,1153061709319823535),(1303,38387896282777701094899756),(1304,8560320698775009263749),(1305,990879889489035411),(1306,117661570228391),(1307,62870636653085369849487502),(1308,72845455256526777146785932),(1309,8449599696438547423365),(1310,9371909852130196578344),(1311,1126024165952250003),(1312,7748434238013413949587),(1313,117110270566547),(1314,959367336481177747),(1315,140203706269883),(1316,77380439978837199902269574),(1317,76473745654672370307825840),(1318,990912325283455124),(1319,563017031214735452),(1320,1013431976379195542),(1321,69827377741879),(1322,572025878663061559),(1323,141304358969440),(1324,972895731307806868),(1325,7859137233649826865285),(1326,9445818464106941358256),(1327,1121523864994226360),(1328,495452589698629654),(1330,9445872477612233072813),(1331,7674638264415596716168),(1332,572024230469492830),(1333,1153058408905744568),(1334,1121528813937500344),(1335,1121528813870391480),(1336,1121523316177813670),(1337,8117346603139205333137),(1338,77077544414117043620905126),(1339,8302007728900404797638),(1340,1013430327178879174),(1341,972895730301067411),(1342,55531041751060),(1343,1153061709118447806),(1344,896317493198864519),(1345,101167216762901),(1346,42540407589477549259031706479166587036),(1347,1144046262788087982),(1348,8117346605888185802900),(1349,38387490413869084560539692),(1350,56630419439654),(1351,8781695141208258961583),(1352,67627347927110),(1353,77380587336599411385737284),(1354,77380144799411771631329440),(1355,77380144799408473029337248),(1356,1071983720074371111),(1357,1040455769877504071),(1358,4726373431238916359465472586301590),(1359,828762948695810071),(1360,1121523316177961144),(1361,62126970511368),(1362,62126970707985),(1363,8781474434586324025489),(1364,138001058799764),(1365,1040432681274720431),(1366,463918595072901142),(1367,56631157776406),(1368,66498779337617297264885796),(1369,990894733097410708),(1370,819750800968704151),(1371,1153060609606951141),(1372,8855473099851636269140),(1373,56630687973398),(1374,1044962122310688903),(1375,1153061708313157822),(1376,124806919266468),(1377,1022418282630906004),(1378,43985028849681),(1379,8523224525002509566087),(1380,60480052453414),(1381,8191210148874247389329),(1382,8449437547608159715461),(1383,1076461478293684399),(1384,828762948898250902),(1385,76473819184913246393303190),(1386,60480052568102),(1387,55617339886213690410459230),(1388,572019282331623472),(1389,1148555358832672879),(1390,8191183131675536392342),(1391,62129655119889),(1392,779209056996925574),(1393,8117310574342186369157),(1394,56631627399206),(1395,56631627538470),(1396,139104060407931),(1397,139102985871469),(1398,1080961229026295973),(1399,572019281995948070),(1400,6494006103054195196039),(1401,116558702747783),(1402,1121500773102297223),(1403,16107307089),(1404,9335065929974743187604),(1405,1071984270167023814),(1406,69827377872958),(1407,138550680191030),(1408,9445881516150320775340),(1409,138553901416550),(1410,9445881516150925017260),(1411,1130533264211607716),(1413,1153061707238981804),(1414,1135032458745126981),(1415,125355601207437),(1416,824258248953725061),(1417,63777626210742464689619076),(1418,77380144799411771899838671),(1419,9408924968811891458255),(1420,1153060608667197597),(1421,990909030103941189),(1422,4361173682034490242070852326752391),(1423,131400163344446),(1424,9261305965378909757502),(1426,1153061709319880919),(1427,101167217918085),(1428,614087176374649286547396075668),(1429,3136320334185749331972),(1430,62128917086216),(1431,6789217026189180969028),(1432,1080994217999302821),(1433,1153061709319749822),(1434,131399223705648),(1435,131407545245744),(1436,77380587534779237883355304),(1437,91812442480676),(1438,495452590436704297),(1439,69825498669118),(1440,1837530776884428881),(1441,139104060407987),(1442,1130522268155822230),(1443,495452590638030889),(1444,9335178463332792664096),(1445,1148517422460141725),(1446,968371786755506323),(1447,118209647976595),(1448,37480722248671019093557292),(1449,47832917008403),(1451,53332421550148),(1452,572010485097168925),(1453,572010485097603104),(1454,1153061709319692478),(1455,391858250309730311),(1456,1080994217999442092),(1457,1148540514956067020),(1458,45633893752854),(1459,1148555358362910831),(1461,140754468700347),(1462,1026918033095172228),(1463,887303695062114436),(1464,9445872501803636400285),(1465,122604070322238),(1466,463924642386993193),(1467,8117540287063797440669),(1468,9335025395928627847325),(1469,1153060609606918349),(1470,8117540287063797440645),(1471,572019281996062790),(1472,34155881006742070077235208),(1473,1148550411634647206),(1474,53199119357155448965939336),(1475,53199119357155448965890183),(1476,508960089911697440),(1477,508966137896763471),(1478,68916889244808476659810461),(1479,14429642884),(1480,69827176046639),(1481,69825296998447),(1482,1116992224665829524),(1483,37480832969667857997201452),(1484,37480869804611960045961244),(1485,486444287844851717),(1487,1148557009375576286),(1488,1153061709319749815),(1489,572013782222954537),(1490,968374535333134468),(1491,118209782145156),(1492,30239858483222),(1493,68726255427661),(1494,56631425687559),(1495,463926291117498400),(1496,59380540940324),(1497,463924644199129120),(1498,1148557009912258735),(1499,1135029716073300092),(1500,105007051849766),(1501,77380661380308928101482672),(1502,59380540940356),(1503,55531578957860),(1504,9445872497403442266260),(1505,37480832969669508069965873),(1506,200664764760108),(1507,8523595835),(1508,59380406452275),(1510,56631627014151),(1511,990910129817288852),(1512,1148557009375387838),(1513,77380587633793002971570244),(1515,572024229395554336),(1516,108312969494662),(1517,563005485000196132),(1518,22542538678277),(1519,631425591586668718407550746814),(1520,8523251546600273789063),(1521,8117535783463230546077),(1522,105011884277854),(1523,968378385771675814),(1524,972895727079120967),(1525,77380587498728997971075140),(1526,68725181653069),(1527,14610325770565971460142),(1528,572024229395554366),(1529,69826370846779),(1530,623989487689483388551901184148),(1531,9445881522748665897167),(1532,140204713058526),(1533,8892262985418631422092),(1534,1085494518219399313),(1535,454893802491289620),(1536,33853944789827131569438764),(1537,4132561619851944771660),(1538,15053047628335000698926),(1539,222105241526313),(1540,69822209974304),(1541,8892375605650314944687),(1542,140204713058477),(1543,4648863265240792809516),(1544,1148548762098712766),(1545,1148557009375445175),(1546,999917329072046230),(1547,38386863166017186210103340),(1548,50583642480708),(1549,1139540462862188716),(1550,56631627382820),(1551,463926292258414633),(1552,131400163344478),(1553,67103352950408152362049574),(1554,999917878961037335),(1555,77380587593332633263374534),(1556,8412688192243149996164),(1557,1837521980522930254),(1558,1153060609002873019),(1559,77078356174455570743861416),(1560,9445872513900143394990),(1561,454914145604108324),(1562,486444289656987689),(1563,9408961006405741690977),(1564,77380661366798129219485894),(1565,9445881516150320652460),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1121517267924459668),(1569,9408961006405808742613),(1570,1139547611097309341),(1571,1148536114828992690),(1572,140204713124076),(1573,1148536114828992693),(1574,828762948696719399),(1575,9408979025193572409412),(1576,9408965499558397796542),(1577,1080987069898653895),(1578,563003286044188704),(1579,1130504673687797908),(1580,999917328870326343),(1581,999917328869679127),(1582,70126220933327874010955926),(1583,4612194980717128228932),(1584,564555368375268550273622294676),(1585,68726725247067),(1586,70126220951332925597876358),(1587,1080995317645164735),(1588,77380661434356521609445582),(1589,463926291520200745),(1590,8523395679932774531204),(1591,69827377872990),(1592,77078319244940828349309135),(1593,8117490718327281189009),(1594,9445881522748665798861),(1595,8892267488468502978700),(1596,1153061709118578863),(1597,959367887847833757),(1598,6493974569610130817159),(1599,8412665656650008526989),(1600,1148554810352271576),(1601,53331616104480),(1602,959366238378950813),(1603,68726255534157),(1604,132503634845865),(1605,130307430326404),(1606,311990209856328229287444906016),(1607,56628540227631),(1608,56631426162767),(1609,14462814868921438027822),(1610,7674638256168252850309),(1611,1148538315999994054),(1612,88255311515560969450618884),(1613,9408961004756541432034),(1614,131407076188294),(1615,727939573918184966781059522583),(1616,572019282331623504),(1617,1139547610023649464),(1618,1148554809278398648),(1619,563012083211083824),(1620,9335178533710866424028),(1621,15905726481),(1622,75566202636138020875944082),(1623,9335065929974743072916),(1624,9445872513900143747292),(1625,55531042029576),(1626,130298906689604),(1627,7010591510958125006983),(1628,131404995559591),(1629,62128917299232),(1630,1139547611097399480),(1631,508966138030718993),(1632,69521204589670402033369222),(1633,8486475169637499846790),(1634,62129319985231),(1635,572019281996005438),(1636,62870636653085369849487496),(1637,3136189716049103593478),(1638,56631157776422),(1639,8892375604550803300525),(1640,1148554810352263352),(1641,1062977070912282788),(1642,1247550429136035916),(1643,1153058409979617464),(1644,1148554810352246968),(1645,1121526065091354820),(1646,100615448576132),(1647,12282159236),(1648,972895731307823254),(1649,9187519006128649724039),(1650,1139547611097505976),(1651,69520245219352135872135336),(1652,855785096552300583),(1653,1121527164602982497),(1654,1153058409308528824),(1655,572019281391935567),(1656,37480832969667857997201445),(1657,222852783928990245327164710916),(1658,55531914567716),(1659,1035925232349929606),(1660,1153060608667295957),(1661,8449437547608159789189),(1662,7969961830873688367239),(1663,828762948696850567),(1664,62129789599761),(1665,1126026915805282482),(1666,990910679573217413),(1667,66498779337637093843304582),(1668,62128917282845),(1669,1121523316177100897),(1670,572010484829167645),(1671,9445881516150320775343),(1672,8818543570815791923350),(1673,77380661294717441678770326),(1674,77077913344508114605703313),(1675,76473450434700800018350225),(1676,9445881521099398504670),(1677,9445881514501254799550),(1678,9445881516150522241214),(1679,1067452079008948356),(1680,71637304411861567680061588),(1681,1153061708313141438),(1682,1153061708514320574),(1683,1139548160517644445),(1684,140204712927389),(1685,77379554490087314904318097),(1686,972895731106570390),(1687,1121518367436087446),(1688,1148557009912316094),(1689,972894631594926228),(1690,34087612186641),(1691,1153058409979633880),(1692,69827176546359),(1693,1153058409308528856),(1694,1148554809748234456),(1695,999917878962176135),(1696,999917878962151559),(1697,1121518367436087431),(1698,628946084066479763374172848263),(1699,1040453574143393927),(1700,1121528813937500375),(1701,9335137996365948010660),(1702,972895731106242695),(1703,9445746397716005191837),(1704,69822679760918),(1705,69822679785494),(1706,1139543212782297220),(1707,77380661420845722727334094),(1708,8191322758109539254407),(1709,1139548704904274066),(1710,986407079945396372),(1711,1130525566757953671),(1712,77380661308244735987212496),(1713,990910679572709523),(1714,138554573168781),(1715,1044962122512498852),(1716,9445872495206566863053),(1717,855785096552431751),(1718,7584202769),(1719,999919528296767623),(1720,1121523315305283753),(1721,62129789599785),(1722,131399223476265),(1723,76473745600622576568541353),(1724,72845344589573134576918664),(1725,77380144848956864486310063),(1726,77380661380308926557970608),(1727,69521425955105635693084806),(1729,999919528296767638),(1730,1148518522240155798),(1731,1139543212245655772),(1732,1148557009375502556),(1733,13503584177088541343783),(1734,1148557009912266936),(1735,1139547611097530552),(1736,1148554810352271544),(1737,22542404427784),(1738,9335065929974743187652),(1739,8523224525002509721750),(1740,1139547611097522360),(1741,139105000063069),(1742,30829748465705265861550086),(1743,98967322140813),(1744,1031424932129874068),(1745,70126147164367078200475797),(1746,9408924944619749482641),(1747,255032272667680624427061526532),(1748,1144046262788145329),(1749,47834460635158),(1750,1837528577726980174),(1751,38386715538020300621275180),(1752,1153058409375604949),(1753,71335183677961894102401192),(1754,1139547611097506012),(1755,88859848212345678522023942),(1756,1040457421293019305),(1757,563012082607079492),(1758,1842018980395655174),(1759,8744693534779314937998),(1760,959366236768223379),(1761,9335178527112722636983),(1762,981889732597473426),(1763,9445881522748464226476),(1764,3579091739247865643079),(1765,8449626711987856973988),(1766,131957436235919),(1767,391858251249369095),(1768,56630687997974),(1769,77078245444430635421286422),(1770,950360688592978068),(1771,8449563661043385147557),(1772,9335097462319832539309),(1773,136351858475049),(1774,1148557009375518910),(1775,1139548152262303761),(1776,59928753053766),(1777,1153061705090981983),(1778,62129789739056),(1779,130306356584580),(1780,130306356584585),(1781,1130525566690705558),(1782,77077802650529023699435670),(1783,1130525566757953686),(1784,1148554809278390456),(1785,1148554809748234424),(1786,572025879535558743),(1788,53332488224785),(1789,38085295888482371839295534),(1790,131406002446470),(1791,70126220951341722831732870),(1792,574474002033391384641664237702),(1793,1148554810352263394),(1794,1121523865061089449),(1795,72544293960510360868069524),(1796,75264340174670879870623957),(1797,1130524467044843668),(1798,1153060609606721693),(1799,4685909891720273322016),(1800,139103321440310),(1801,633902075796053850299794063534),(1802,116561924366501),(1803,13429788191944442880044),(1804,1139534415213011092),(1805,1139543212245655709),(1806,9445872502353392214173),(1807,633901773527669423096294776980),(1808,454892702778163205),(1809,55531511930965),(1810,1148557009174143198),(1811,1153058409375260841),(1812,68917073743751320328970388),(1813,140754468692125),(1814,1126026365982359730),(1815,140754468577477),(1816,14026326024),(1817,1153058408301519029),(1818,121510263562405),(1819,71335183677961896854192325),(1820,29319882602901320300142598),(1821,28413151353713248478396437),(1822,250093207523088300872695193606),(1823,1139547611097129129),(1824,633900261706276086064218374240),(1825,34088820334630),(1826,3959873574),(1827,128106796458149),(1828,60480052543575),(1829,60480052568151),(1830,1148557008368713906),(1831,1153060609002799277),(1832,1139534415615705294),(1833,139103322218702),(1834,54432000286740),(1835,10846928735012546469897),(1836,4649011904371877331020),(1837,62129185644621),(1838,999919528229519510),(1839,47832447107091),(1840,563017029335531597),(1841,13503584176538181550119),(1842,1918587496001439842308),(1845,14315123789751604518916),(1846,9408965504507206680751),(1847,1148557009912447198),(1848,26296165952668867930267652),(1849,37783101318056913930452998),(1850,1139548160517742749),(1851,9408852905719624155286),(1852,77380144799411770892746909),(1853,62127776063527),(1854,1139534415213011140),(1855,307043285955912527111399260236),(1856,10256777048639016419346),(1857,999917878961578119),(1858,279804977871408416812245041188),(1859,69826371084375),(1860,8302034716959037333646),(1861,572017629976780822),(1862,38386900045993434027507756),(1863,123709689569425),(1864,1148557008301703351),(1865,1022438075987951764),(1866,53332622811168),(1867,1139547611097530584),(1868,309514329703929954547395837996),(1869,1121522215793647785),(1870,119311306784854),(1871,9482747966750479745108),(1872,30829305680793252013326340),(1873,191870819483724),(1874,1121528813937164412),(1875,136903760986196),(1876,71939646596753318401589398),(1877,1071983720276615337),(1878,17531416839961858464342022),(1880,53332153065540),(1881,999917878961954963),(1882,454892702778335252),(1883,7231929911395786563693),(1884,8560118009301034123397),(1885,1153060608667254963),(1886,8744747577974843482260),(1887,572024230469533775),(1888,486444290798141493),(1889,69824827506767),(1890,100617462030500),(1891,8560329705974398263431),(1892,1918587497101152796676),(1893,1783478785128718412),(1895,9408965508355497320620),(1896,27203967239140392348729348),(1897,68726725247027),(1898,8117526774614708363397),(1899,117661570228361),(1900,178674532204588),(1902,463904850171043881),(1903,572025879736934462),(1904,309519165997544756920166334510),(1905,463901001410486280),(1906,28715419661567709145317420),(1907,56630687957060),(1908,4827785482278566801817606686490711),(1909,423386199232012307),(1910,76774980796214072717869191),(1911,1927051767851252924138447939215366),(1912,9187491977934352736390),(1913,9335065929974877429893),(1914,67103352950426848959185046),(1915,162181857787941),(1916,4685981961960171429950),(1917,855785096552554662),(1918,572013783363805225),(1919,83020040822866),(1920,10773132750418941878293),(1921,6778798125),(1922,33551012259561783922475052),(1923,572019281996030000),(1924,27447959598),(1925,572013783833829438),(1926,179771359150084),(1928,562999436679675950),(1929,463926292661051433),(1931,161082346160172),(1932,68726725238869),(1933,1153061708313141311),(1934,8191322751510926254246),(1935,1004372540053184550),(1936,1783494178157273166),(1937,279808000370424894123485380652),(1938,572019281593294880),(1939,572019281593335895),(1940,34156176249234388490338350),(1941,126457663250575),(1942,55531042127892),(1943,77380661294669605875671081),(1944,572024229798355023),(1945,68725584339012),(1946,68726255476821),(1947,69825901322327),(1948,55528357437448),(1949,454917444138770437),(1950,463926292795170823),(1951,53331481591816),(1952,454917444944371744),(1953,8523726907),(1954,1842033274382549031),(1955,855785096552529959),(1956,143617668984422448746939432964),(1957,68726725271643),(1958,34155475182880996567924780),(1959,14610393325660497461292),(1960,855784546662424726),(1961,3320765255823988760622),(1962,1787940598146211846),(1963,117661570228375),(1964,572025879736934494),(1965,563012082741321813),(1966,57732701861173651116753032),(1967,62129789599789),(1968,55530706542662),(1969,436895898468458528),(1970,30829748429675369062522886),(1971,563017031214809165),(1972,1013431976379195575),(1973,222109872152620),(1974,4685981961960171290686),(1975,37480242601799905253621788),(1976,563017029469773901),(1977,116561924366483),(1978,15053115172981817532478),(1979,67627347927078),(1980,3136266277794537988117),(1983,463922444504588329),(1984,68725986926624),(1985,240189082819664412155060797484),(1986,30239724142609),(1987,14647106637931078631428),(1988,56630687752199),(1989,25994192765705135744663556),(1990,7748456756011550802067),(1991,50583239294981),(1992,62127776071725),(1993,828761844017234005),(1994,414377900465774601),(1995,53330475032593),(1996,8191322758105713942663),(1997,14647097629632178044934),(1998,62128782958640),(2000,2619671861042086060036),(2001,1035923583082487951),(2004,140204712927415),(2005,140202833535100),(2006,34088081924117),(2008,15089828495700107870212),(2009,1148557008301703358),(2010,52232909922372),(2012,69521425837986203972141206),(2013,47833319546887),(2014,572025878461669447),(2015,10773389486384832880644),(2016,55531176370196),(2017,9408924968811890999441),(2019,1148557009375518903),(2023,8301958159064376705164),(2024,495452588557656105),(2025,37480722248671019093557301),(2030,43985162919943),(2033,243207025671061508),(2034,1837518131695304773),(2037,62129655382033),(2038,14905541200598582689821),(2039,7305658333200229924999),(2040,633900261816965561004399952029),(2041,15053115190025522962517),(2042,140202833322108),(2043,140202833051676),(2044,69277554835484),(2045,141304224555134),(2047,3320805793169309999122),(2048,382836208453361669),(2050,4612091385279905382444),(2051,37782363340203726066794540),(2054,222855504344233872805989597190),(2055,8560329705973257527431),(2056,75866884406893704238850142),(2057,3431477246561202905094),(2058,26391030702085),(2059,140204713058533),(2060,139096677416988),(2061,1130533264413204676),(2062,140204712886384),(2063,139103322210430),(2065,139102985896048),(2066,62129655373895),(2068,319785261900906500),(2069,15052957544796440379470),(2070,2576173057811192995662985037332508),(2071,901257829432690471489281269780),(2072,572019281391763503),(2073,20937856200020605545055498007453540358),(2074,77380586962747861326274601),(2077,123615875099843272185790470),(2078,9298239945237286486057),(2080,43985028685829),(2083,76473302878739515617616004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x373a0d1c0e1100d 0xf845c541d784fe 0x7fe2f58f4b1cb2 0x36f2159c3e51109) (w 0x18142d042b583ae 0xe8a191c5db0312 0x634157441d80b6 0xe9c1d485268d87)) (q (w 0x1d4e1a18d0e8e8f 0x2052179c5ab05e5 0x10c415a4385870a 0x1cac0758ba8856b) (w 0x1da61958b53069e 0x1da418483190f11 0x1dc65d68db68ed3 0x397c19587c50365))) (q (q (w 0x1de4065800516a6 0x145c28d8ecb0e8a 0xd23b9c1610036 0xc54431477b80e2) (w 0xd2446a4787908a 0x1dcc3b447979ee2 0x3b2c3d6881b1016 0x113c00d85170a36)) (q (w 0x1b0c40947998862 0x11143cc47c586be 0x113c05d80e10f8a 0xa640d188e10862) (w 0x39c43cb47c592f6 0x157c40d880b02c2 0x38414c87990772 0x2384218844f0036)))) (q (q (q (w 0xb740d1479992f6 0x25ec3cc87c50fbb 0x11dc18d8e708f33 0xcac16047c587ca) (w 0x39943a180430e5e 0x1e2c3d947e38196 0x19fc19585870b5a 0x1f8c0538b531cbe)) (q (w 0xc6418d8e7108ee 0x1f8e72c84a91e96 0x1e5c3e387cb0ed1 0x6c18d8e710a4e) (w 0x10c422783a9074e 0x113c00d87c48753 0x202c3f188e10862 0x113c00d82990f32))) (q (q (w 0xd4c18488e10862 0x359a3b4c431089e 0x1da440d47978ba2 0x1f12442c7870ed3) (w 0x221418a87e30862 0x1144227801b0f32 0xea23e2c3090862 0x1e643e28787062a)) (q (w 0xea6218876908a2 0x1e1433f81ad0f69 0xbdc18283110d62 0xf941f58b0d0b0a) (w 0x1cc439584311cb2 0xbde3e7827f0e8e 0x1e222d6c5ad0365 0x323c358c3050622))))) (q (q (q (q (w 0x19fc58685850f6a 0x9fc39882f70952 0x214406082b503ae 0x6c3cc83a910c6) (w 0x10c43b48451089e 0x68c6d088ac85ef 0xea621888e10176 0x3a17bc97b05ee)) (q (w 0x3e407984a99166 0x1b4a3a3c28b11fe 0x1acc712863f1ca2 0xd2c32d47698e12) (w 0x1dcc13e83c3057a 0x5842aa8e71055a 0x63414c80e1090a 0x2ec0d18e231026))) (q (q (w 0x202c22784510036 0x18042d347738862 0x3ffc22747878bb6 0x2aec40a47998862) (w 0x11c43cc84a10ed2 0x10c440e82f70a2a 0x191458547999022 0x13ec30783b51c4a)) (q (w 0x1c2435988f50da2 0x1cac3e385270942 0x14543cc847701d6 0x2fc40e88110036) (w 0x1e1c40b87731ff2 0x204c0c6844f06a2 0xbdc36081a31c46 0x1286218880b08a2)))) (q (q (q (w 0x96c07587db0bfd 0xfac7ce84770ca6 0x12841d383e507c2 0x205c3b98ff9017e) (w 0x113c00d83510f0e 0x202c409818d08a2 0x68c17b86c10862 0x344a1d4c3a91c46)) (q (w 0xad47f244a18686 0x113c28d85171012 0x1dce21884511016 0x1e1e40280c71011) (w 0x112427f87091fe1 0x1e1c28a868f08da 0x114440e87731022 0x1dce17b84310752))) (q (q (w 0x1b5403a80770c29 0xd0c73647998276 0x42457082068f8b 0x1f1e09d81350216) (w 0x1fda3edc4a11615 0x5740b3855f0836 0x81c03e83b48fc7 0x4ec09a810b021a)) (q (w 0x1acc3e2863f12aa 0x373477f815890a3 0x205c3f18851102a 0x2e841a087070e06) (w 0x2ec35985150f0e 0x20423f1c43111c2 0x2384442c7871a52 0x1dcc1d482f70fc6)))))) (q (q (q (q (q (w 0x4c59642f7903a 0x18c417982ba8753 0x1e2c3298285064e 0x1b5412a825b0bd2) (w 0x1acc405901d1236 0x133c25f84311036 0x1f9c61585530aa2 0x1334251851b0f5a)) (q (w 0x1d1c40242f385ee 0xbdc26881a30e8f 0x3962179c2f30fba 0x113426c84a30566) (w 0x331440a477385ee 0x169c2d285d10af6 0x194c40985e9031a 0x20440b481a703fe))) (q (q (w 0x20143b9845306a2 0x112472c83e107d6 0x1454347843108da 0x13640d184a3097e) (w 0x206a0ffc81b05ee 0x7fe17b81ff09ba 0x205c36785e90ca5 0xfac40888030e12)) (q (w 0x406426d8e5907c2 0x1acc17b84a3097e 0x16520ffc2f303fe 0x6343cb42f38bd6) (w 0x1f8e3b78f208ee7 0x1e1a456c0e711fd 0x7fc40448d582d2 0x252e043809483ff)))) (q (q (q (w 0x25c617b84cf1021 0x1cac5a982f50f75 0xad41508453003a 0x1d7421881d704fe) (w 0x205c30d8d0085eb 0x1acc38387f70e06 0x206c5d0834102ce 0xbd440585510a2a)) (q (w 0x1334765851b1856 0x7fc17b84a309a2 0x21441c28e7e93a7 0x1c1c38188170c36) (w 0x206c5d083410d66 0x154428a80bb1b7a 0x146c61582f51016 0x128c26884cd1d96))) (q (q (w 0xe164e981ff05ee 0x95415082811d09 0x194c32c858d0b0e 0x1c1c30d88171cfe) (w 0x1acc5d083410e06 0x145421884531036 0xe143c345878a36 0x30ac17a880b0b0e)) (q (w 0x13442a884cd1d96 0xa6417b84a30a36 0xe164b8881103fe 0x1d42c3c10b040d) (w 0x2e62428c13b026a 0x36f4229497184c6 0x396429383c10f9e 0xbd43de45278946))))) (q (q (q (q (w 0x128c29383ab0f86 0x27a17ac43103ae 0xed403e80671d1e 0x2140438207001e) (w 0x1fdc0858109021a 0x98c0ac8155049a 0x14540d383411f3a 0x202c0b483dd0a9e)) (q (w 0xf946d580e7100a 0x1a3c23684491cb2 0xe142a784a3097e 0x69e17b84d90346) (w 0x69c293ce111035 0x149c1c241a7870a 0x69e17b81a709ba 0x19fa3dec31503fd))) (q (q (w 0x1ef417a45ad8b5a 0x69c1c2854f05ee 0x162c0c042f583fe 0x1c8c3e8876b0cfe) (w 0x47c18e87bb0e6a 0x245c229801d0616 0x9fc17a80c709ba 0x10c40ff81a703ae)) (q (w 0x47e17b84a301c2 0x81a0d3c18d1d89 0x36da0ffc33d066e 0x47c40e42f58afa) (w 0x11cc00d9028823f 0x22dc47080a3089e 0x1d1c40542f78862 0x68c404880b0fba)))) (q (q (q (w 0xbde08f82f709a2 0x11cc0208ccb1041 0x2382185c8b70862 0x10c423980411996) (w 0xd64819431d916e 0xc7466583859292 0x22dc21884730082 0xbde08f82f70616)) (q (w 0xc2e218884908a1 0x134422683a91d91 0xc747ff8948863b 0x1304267881b2046) (w 0x3ac074830b097e 0x10c417b8473116e 0x10c46e4430b823e 0xad41bb8c2a863b))) (q (q (w 0xc2c18e84cf070a 0xbdc45b80eb08e6 0x1bea15ac11f0862 0x3af436a42f787f6) (w 0xc767bc84728617 0x16421c2c68514fd 0x242c40543a982e2 0x162e08f88b701ce)) (q (w 0x1fd23a3c9c71009 0x39c23988fb037e 0x10c42c58845116e 0x114a2c5c1a3023e) (w 0x1f7440547bba01a 0x38ea2c5c58b1012 0x10c423984510d4e 0x15c420283a48d4f))))))) (q (q (q (q (q (q (w 0x113476480130936 0x14f426e880502d2 0x131c3dd8449097e 0x1a3c23686a709b2) (w 0x204445b80eb01d2 0x10c42c58473056a 0xdf440a458b823e 0x14f447a84eb0ed2)) (q (w 0x10c4239858b1036 0x47e15a811f1022 0x7f22c5c24d1259 0x132421883771ffe) (w 0xad615a881083fb 0x47a1bbc6130da9 0xc4c4028ff5062a 0x26c208fc11f056a))) (q (q (w 0xad63188e630656 0x1754319826f0cd1 0x1da631086588d4f 0x365a08fc11f1039) (w 0x9541a747bb8516 0x2acc10347bd8656 0x1f3e11681b28f87 0x16b23e8c1bd1ad5)) (q (w 0xaf415f86df0666 0x1fd618182068b5b 0x2fc80987352055 0x8c40d940bf818a) (w 0x7f412d8b98818b 0x3fcc1b0862d089e 0x1e4439387810fd2 0x10c0d987770efe)))) (q (q (q (w 0xb042d78231050a 0x10c423b8e8b057a 0x114c00983a083fb 0xd6c768482186b6) (w 0x21261dd8f6e908b 0x2fe227839d017e 0x18b4229840f2081 0x1e4439387e906c2)) (q (w 0x8c40d987770efe 0x289435583e70b5e 0xcb448680e90dd2 0x10c4239804101c2) (w 0x114a1b0c11f116e 0x2f3417a490b908a 0x202a17ac813102a 0x25260d1892d8f72))) (q (q (w 0x148428e80e103f9 0x47c1968b530a46 0x274e5ed881283fb 0x19fa531c629200d) (w 0x63453187b5142e 0x6422789d30b0a 0x2bf40d184310036 0xcb45a98ff30e6a)) (q (w 0x3dc43d681fd01d6 0xc6429185210d4a 0x10c4485811f1292 0xcb45a985230a42) (w 0x25240fe80eb023e 0x274e1dd839c8f6b 0x14742188845017d 0xcb45a985230a42))))) (q (q (q (q (w 0x1ed408f80eb08e2 0x3ac485894903fa 0x25241968b5303fa 0x47c29185210862) (w 0x20546dc8812817f 0x11dc1ba8abb06b2 0xbd23dac80b0862 0x39c2388d97034e)) (q (w 0x202c14587dd0f6a 0x14843d6877d01c2 0x23841e0811f0a46 0xbd621880bb08a6) (w 0x7f45a980eb1089 0x2ec22982f5065a 0x14840d18431017e 0x1b9205fc11f0a46))) (q (q (w 0xe41d041fd8c4a 0x1eea17ac37f08ee 0xdf440588150fba 0x10c423980e70346) (w 0x359a3dac0bf116e 0xd843da47dd831a 0x2a1c75540bf817e 0x2fc40447b59b72)) (q (w 0x1c544b88816817f 0x15cc40d83a500c6 0x5a426c83bb0e72 0x1e1c4088eef0e4e) (w 0x114c06080c70192 0xa64070843105ea 0x148428e8515017e 0x11b424d84bf023e)))) (q (q (q (w 0x39021ddc4490d1e 0x11243c3881102d2 0x7043e349498532 0xeec22747c78376) (w 0x1c544a443bb8862 0x107c2ba4949902e 0x81a50bc71512e3 0x2fa531c1ff0e5a)) (q (w 0x14841e08f6f0626 0x2ace08f851d0a46 0x1952570c315017d 0x2acc1dd4b098c4a) (w 0xe47184ab395c2 0x3ffc24d84770ae2 0x1a3c218846d0892 0x187475588149647))) (q (q (w 0xf0c40986530c36 0x7fa5aac35f0772 0x1a0434482db0616 0x2a1c19e8d108617) (w 0x3bba5b4c7d70b8a 0x3041dd85211646 0xa643c384ff02d2 0x23844088ae11036)) (q (w 0x145408f851d1566 0x13fc4a48b55017e 0x204440d88e10f0e 0x1a3c2368ae11566) (w 0x147428a80bf0532 0x68c40583bb023e 0x22dc18e84528347 0xeee0d180bf0862)))))) (q (q (q (q (q (w 0x1ca418882830f5d 0x40b4477832f0d56 0x2f1c02083c10862 0x1ebe1be835906b6) (w 0x32c42ed86012035 0x47c18987ae91df 0x68c45b843108e6 0x60415047af817e)) (q (w 0x1ca43ba83110506 0x2fc07087af1856 0xd6c45b8041089a 0x11cc08f8ec306b2) (w 0xeec57081a30862 0x68c18e88b68777 0x2fc1dd843108a2 0xa8410881808347))) (q (q (w 0x19fc76087b2863b 0xaf43bf86df1b5a 0x10c4238837d0b5a 0xeb21ddc52304fe) (w 0x3a439a884513a6 0x3841dd84771042 0x2fc0d1843103ae 0x38608f85230a42)) (q (w 0x3164d880c50dd1 0x3860d180e106c1 0x47c29085231089 0x114406081d7089e) (w 0x2fc0d1843101c2 0x171a05fc1a306c2 0x1712070c5d71bfe 0x17746f9411f950e)))) (q (q (q (w 0x75e2ee869e8347 0xd862d38d650069 0x2b6a1ddc0bf1031 0x258c40d45ad8a2a) (w 0x1dfe1a0881c8dbf 0x23ca3d7c0790261 0x3b5c0fb48218e0a 0x2a1c1fd820704de)) (q (w 0x175c46687d7048e 0xb5c148868905b2 0x2ace00887309293 0x287a56dc5d70d35) (w 0x18dc2e24ae18312 0x2d5621383b49647 0xed25c5c1631bf1 0x14ec50b4b9d8a76))) (q (q (w 0x2eb628e88b69753 0x2e1a5e5c3bd0739 0x1c546584b8780ca 0x332e307820697ab) (w 0xdba680c23b02b1 0x17a45a14d1187a2 0x3a44224d13854e 0x28165028a4e9acf)) (q (w 0x35ae2eb86411935 0x16826c0c6370165 0x134414b4dab9bce 0x9e430a8c489b6f) (w 0x1b9430d85c49b93 0xabc05d8fc09b9f 0x177c5364df79026 0x37e66f9881c94db))))) (q (q (q (q (w 0x205440b857d1b75 0x2c226ffc81b06b2 0xbcc40b4e319722 0x37dc0b8881b06b2) (w 0x37de1dd8a6d1026 0x1a7c2ef85d71bfd 0x11b46fb84990776 0x1a826fbc8130892)) (q (w 0x2a4a6ffc5df0e22 0x114c38983590176 0x2a4e1dd83590862 0x204440b84151dcd) (w 0x37fc6b8881506b2 0x11b42248a930932 0x2a4e4098df70776 0x2b6c3e68de90b41))) (q (q (w 0x6342ee85810fba 0x16840188de68fbb 0x18747244de78b46 0x29b440e8815102e) (w 0x68c3618de70af6 0x11243ee818d0bba 0x1a7c4a284990e26 0x11b42248a930bba)) (q (w 0x89410341a38776 0x1f7619788b48d87 0xaa4157828d1225 0x29b61368b869227) (w 0x2022549c5f11dc1 0x13f41da41a38346 0x2f4c2274b8789da 0x37a6210807e97a7)))) (q (q (q (w 0x2fc0d182e31031 0x196c1f186548347 0x191632287029bef 0x353a6ffc36f132d) (w 0x68c4044e3b89fe 0x30ee61d8b0a8347 0x164a720c63f1c49 0xa7633f8453053a)) (q (w 0x68a584c2551611 0x2cd42e24e51862a 0x396630d85c8966b 0x206a72fc37d16fd) (w 0x37343814e519ca2 0x6fc0704e6782b2 0xb6437988cc9cd3 0x3a736c1bf1b2e))) (q (q (w 0x175c7364e719502 0x3abe23885b49d0b 0x1d52095c37d0255 0x17ea760c4d9098e) (w 0x14744544bc5978a 0x1cb619d872c9d9b 0x15e2768c33d05b5 0x3e47344ed7884a)) (q (w 0x3b6e0b488049cd3 0x17747134ee18626 0x353e29e8d4e9ddf 0x2b6a099c10d0265) (w 0x177434c4eff85c2 0x3b2a787c8130932 0xdd472c4f158ef2 0x3dc620d86589cb3)))))))) (q (q (q (q (q (q (q (w 0x68a7bcc16313e9 0x274c2274f7b9aa6 0x11c46de8845075a 0x148c2188f7b01d6) (w 0x3dee0d180c10a42 0x114c22883531edd 0x1b042188f7b1efb 0x3dee29085231ca2)) (q (w 0x1c9c3bb832d0189 0x3ac0e880c9018b 0x22a40d188b701d2 0x1db439c4f9f8862) (w 0x3e9e1c885ca9f4b 0x15fa65fc263197d 0x183c484457f864e 0xa4459182069f5f))) (q (q (w 0x3ede0ff82db0d12 0x39447e2c7131021 0x31c7bd4fc98776 0x1c1440e4f7b8346) (w 0xeec7e4851d1f97 0x35c440a4fcd9ca2 0xb8423684991d9a 0x394438984310892)) (q (w 0x20744058fc90776 0x3f561dd8e510e0a 0x31245bcfcd116d 0x3ac07484311d9a) (w 0x3f547e48fcd116e 0x3160d180c903a2 0x204a45bc43108a6 0x22dc1a883590f2e)))) (q (q (q (w 0x3b3440a891702e2 0x3f547e481a30862 0x39441dd8fcb018a 0x22de71f8816818b) (w 0x3f2645b8d531015 0xed47e6c6b50da5 0x13fc0b48ba91fab 0xedc4088817100a)) (q (w 0x3f240758dbd075a 0x202c2908523018e 0x147472880c5116e 0x205245bc3bb0346) (w 0x3bbc77f88131cbe 0x22dc06283bb1016 0x36f6207839c916f 0x22de28e8f7b116d))) (q (q (w 0x22a44058eff1029 0x3141dd84311f3e 0x4ac40a48b7916e 0x3dee2eb86988257) (w 0x354c07580e91215 0x68c21885230a42 0xdf4476490b916e 0x3f2679688129f3f)) (q (w 0x3bbe218880b1dde 0xeea7ebc34d0cb5 0x3bbe45b80c51dde 0x29c4070838d1fa9) (w 0x336c2d1860d03c6 0x114c2288351097e 0x2b6c2eb843108da 0x3f0440a88130b02))))) (q (q (q (q (w 0xeec218890b1152 0x3bbc45b80c51ca2 0xa743518bd281c3 0x22de27586d2853b) (w 0xa762be83590539 0x34a44ae490b8862 0x3dea5e9c81d1022 0x153c22488150932)) (q (w 0xeec06280e117a6 0x3bbe23681a31ca2 0x11b4224890b1e1d 0x3140708bd30a9e) (w 0x39441dd8eef0346 0x183c2a58b0a818b 0x1acc36986d112aa 0x2f4e77b81b281c3))) (q (q (w 0x11ca0bbc1771195 0x33b444044e389c6 0x190c1da48cb9106 0xfc42ba4e51840e) (w 0xcb476e4eef87f2 0xffc20089bc9def 0xdfc71e4f0f8c86 0xd6421883ef130e)) (q (w 0x3f5620b8ac49ef7 0x1acc37e83ff1665 0x3f6e6fe8c649fb3 0x1f4a7efc24505b1) (w 0x3ebc5854fe1928e 0x2822599cb330686 0x22c1034a09961e 0x167c82385a28117)))) (q (q (q (w 0x3f9632085c49f5f 0x1b5208fc11f0b8d 0x12fc5f54fe78c2a 0x1a9a7f4c359052e) (w 0x27f47f246a78c12 0x18dc1034fe5840e 0x3fce30482069fe3 0x1a0435b8c0b0dae)) (q (w 0xcec1034ff58da6 0x3ffe1358a669ffb 0x81a801c2390cd1 0x18ec6e34a1b9436) (w 0x400e1229002a00f 0x33a232ec65d1b8d 0x336a674c1db03fe 0x371e2ec85811c6e))) (q (q (w 0x38de6d982170b41 0x1972804c19f1cb1 0x12fc479465d8c12 0x23de19d88f6a017) (w 0x38f67588fbb1c79 0x1652806c98f0741 0x1e1c27f86d70bd2 0x1c44236844912fa)) (q (w 0xa7440a501386b2 0x3cb40bc90130ba6 0x81a14ec7110862 0x404e34086b71816) (w 0xa5a14ec29d1025 0x406635986d3097e 0x385214ec29d1011 0x1a042cf85a11c5e)))))) (q (q (q (q (q (w 0x17643008711156e 0x56280dc4491c2b 0xac44b3502183fe 0x201c80d829ca047) (w 0xd642188e3c853b 0xa7614e88189c7b 0x2e82669c5cd19a5 0x7fc3ce501b8a2a)) (q (w 0x40a639886b0a04f 0x332a815c1a1141d 0x7fc50d4ccb8d6e 0x1b3a50dc6d50c1e) (w 0x2052816c60d0a0e 0x40ce30d861d19d6 0x40de36786811b65 0x1ac481cc1a11365))) (q (q (w 0x22a440a503f8e62 0x11b424c88131a76 0x10c42248f2d0a9e 0x38f671e8892a083) (w 0x387a821c4312031 0x15742ac815d097e 0x2ec71e90431052 0x38e2063c415018e)) (q (w 0x38e62268fbb1d62 0x10540638d7519d5 0x226c4d08c48818f 0x105412f80c71f3e) (w 0x2232063d041102e 0x2c2c80c8c490c1e 0x10c44508d310686 0x35d47374e3d8a2a)))) (q (q (q (w 0x38f420a8515103a 0xfb42ac40c7818e 0x20f271ec4150d66 0xed441d863f1216) (w 0x9e462484f30c1e 0x34c41238b0b0da6 0x207c71e85151cde 0x20fc42186b30906)) (q (w 0xc4c41340c7818e 0x1b4c66586d68907 0x1b4c25f88e089e7 0x207444286b3104f) (w 0x34ec40940c7818e 0x3cb423684490932 0x3b3440a48858862 0x242e188875491c3))) (q (q (w 0x31c40888850255 0x81c30986d68257 0x22160e28ed08c27 0x3eba665c4311f91) (w 0xe440048e3d86de 0x40dc53886430c1a 0x13cc10081c5151e 0x173c2c0869b05ca)) (q (w 0x11b42248ccb09e7 0x1b5a766c12b09fe 0x3b344ae4f9f8c1e 0x148c2908f7c9d9b) (w 0x10c436088151152 0x3b344ae854f0232 0x204a095c0c70256 0x204424c8d3b1ef6))))) (q (q (q (q (w 0x31c2368449102e 0x238647088109d9b 0x3b360638ecd0862 0x387a7bdc6e10cb1) (w 0x1e1c27f80bb02d2 0x11243c384ff09e6 0x13ce766812b08da 0x5a42ba84051ae5)) (q (w 0x13fc30e88a90a2a 0x10c440b8787102a 0x31c0958ecd09e6 0x4ae2558104818f) (w 0x3792063c0c7100d 0x3cb412f88132066 0x1c4c7e588110862 0x204471c8f2689e7))) (q (q (w 0x1c4c7e5881709e6 0x95435840c7818e 0x2024063880689e7 0xd641d240c7853a) (w 0x387e3208a8e853b 0x25a71cc61f1e45 0x12e42234ecd829a 0x272c18180b7816e)) (q (w 0x1740ef43038522 0x3c8e30d8a2a8973 0x39725b7c02d16dd 0xa2c52d4e5d8a7e) (w 0x3bce2488ef294b7 0x2fda3ddc2dd0f75 0x5ac7e14bf78e12 0x2fe62a48bf89efb)))) (q (q (q (w 0x1972742c2e11d09 0x18fc787465d8cc6 0x8a60d682289e1f 0x309a7d7c6852021) (w 0x246454c278baa 0x11a42ce8d071f87 0xaa434286d50d16 0x341e06c82af0a0a)) (q (w 0x2dc27e5c71314d5 0x59c5364b719c3a 0x33fe0e48cfe94db 0xb5270ec9e91025) (w 0x64c06f81ff0162 0xb7c4fd8a110552 0x145459950118516 0x40de13c83b4a033))) (q (q (w 0x209e3598705104d 0x2cca19dc33b1861 0x209c40e50418a7a 0x111467f8746904f) (w 0x343614582df1a1a 0x2ce2821c19303fd 0x166436b504589fe 0x170a823c4ff13f6)) (q (w 0x126465e504987e2 0x2042825c44908da 0x126434f4d0d9a1a 0x11b42248d0d0bc2) (w 0x112424c8aa09a1b 0x10c44708d0d08da 0x202c14c89672096 0x34366728cca91c3))))))) (q (q (q (q (q (q (w 0x276421885cf1f91 0x40427e4c8e10e26 0x34347e485e1208e 0xa644b3844913b2) (w 0x238640588e10e26 0x20444c28d371029 0x3436388846d0932 0x17c39a4fc98892)) (q (w 0xd647118b2d1856 0x3a437490331026 0x14745d683ef01d6 0x40461968811102e) (w 0x269e207805f134d 0x342e28e8d0b0dd1 0x186c2e1837511d9 0x16042e7832d0dd2))) (q (q (w 0x26441cd81e0a08f 0x167c2d185e902e2 0x1152825c25f06a2 0x2bba826c34f024a) (w 0x3f248084aef8352 0x38544094fc991c2 0x1fda7e0c4491f82 0x183455283b50842)) (q (w 0x38ac0b486d70aea 0x41344024aa589fe 0x411c28a904b154a 0x173c2c0881704be) (w 0x3f2438988e1065a 0x2052552cccb1f82 0x3f04552881715de 0x31c413880711c2)))) (q (q (q (w 0x1b5c35b8ff2904f 0x2b8410348e18da6 0x2a9650d86810d6e 0x209a577c2e11015) (w 0x6fc5b44827818a 0x332e34282da96d3 0x3d5a413c8270775 0x85432a4fc187f6)) (q (w 0x7fc5658a629f93 0xe744d383a09597 0x28b419d8ddc934f 0x242219dc7070d66) (w 0x27bc3184a2d96f6 0x2dee086815493df 0x11127f9c1611009 0x411e05d901185be))) (q (q (w 0x36dc14e805f1cc9 0x205c20a8d0b1026 0x205405180eb1a1a 0x202c4c28bad065a) (w 0xa642188807103a 0x31c4088449208e 0x1054416429d904e 0xa7614e8818975b)) (q (w 0x1acc1f68e231025 0x17644be4d0b8e0a 0x2cca4bec7050892 0x38ac81683b50a96) (w 0x4062599c7050d66 0x58465d4d0d8e0a 0x343440288171b6f 0x11b4685897d1666))))) (q (q (q (q (w 0x191214ec819053a 0x2042322c54b0686 0x18fc64d429d853a 0x2f024bec5810b9e) (w 0x204a599c4ff1c52 0x10c405d87131fd2 0x205c12f8fac9a1b 0xa7468688269c47)) (q (w 0x40444054d0d818e 0x10842ba4e298176 0x4ec6f485749fd3 0x18341da81690a76) (w 0x2f0436b8193032e 0x2f0638984ff1c56 0xcb44028e151c45 0x38a45e0881d100e))) (q (q (w 0xa7441380bb0892 0x342a063cd0d018e 0xa7406387132082 0x4ec5048e74818f) (w 0x2ccc38a84ff1c0e 0x209e68089bc853b 0x1c02063c0c71031 0x3ddc4674a098476)) (q (w 0x2f063888d369667 0x1e2a063c0c5018d 0xe42680c25b04aa 0x40243744d0b8c86) (w 0x343628e8987144a 0x31a6f4c3c906dd 0xcb468640c7817e 0x38a634482d49c47)))) (q (q (q (w 0x1c1c6ee86a71279 0x45608a84bc8d4f 0x186c16d83250dd1 0x39c2e385c90d12) (w 0x14744c3847506ea 0x2dae5b58206a013 0x2a9280cc6810da5 0xfec4aa881d1c3e)) (q (w 0x354a552cdb91d56 0x14147fa502d81ce 0x412e79c8a2ea08f 0x31c406904712b9) (w 0x206440485d30e22 0x21841728d98a08f 0x10fc5205047a08e 0x41363898db09483))) (q (q (w 0x7840dbc03b036d 0xcbc3c08777141e 0x5e41828311069e 0x208440e504f84be) (w 0x2014282904f20a3 0x413e063880d0626 0x1ba43128d9d141d 0x17418283110692)) (q (w 0x97c0bc851d03c2 0x584402850520a2 0x31c40685a9209e 0x1c4c27b8fe09b3b) (w 0x205c4068d9d1022 0x206440488071026 0x12626ced047018e 0x2f043008db51c12)))))) (q (q (q (q (q (w 0x38246d88dc69c13 0x173c38886011b6a 0x371e28083b49b6b 0x186c32c4e0989de) (w 0x205c675825f082a 0x173c8268db51022 0x367440c8807101a 0x24ba6cec0c708da)) (q (w 0x11aa6dac0d1087e 0xdb45189047805e 0x406e80d88a0a09f 0x1b52829c51d1f5d) (w 0xf8c60b50558c12 0xd3c59f86e9049e 0x1c7c82a879d064a 0x157474a84bf0da6))) (q (q (w 0x207428e90530ab6 0x414e188854f0d1e 0x38361898e0d1009 0x415635980c7101a) (w 0x17a430787d31025 0x20141928d270f3a 0x205c12f8313069e 0x414c35990550e0e)) (q (w 0x414e063880d100e 0x118c6938a1b1915 0xb5c4a6849d0d0a 0x4ec06b800f0392) (w 0x80403a8505148a 0x58c81388050fee 0x11b4829815d02c2 0x31c406854f0d1e)))) (q (q (q (w 0x23041f38f04a0a7 0x11d423c8903086e 0x3c1628e8bc71d2a 0x8d46e984370ea9) (w 0x102c2f486550c36 0xc9448d8d270822 0xc4c1a78305100a 0x4154383881704be)) (q (w 0x201c782881d0d66 0x4ea6e9c0c7101a 0x1414782c07101ae 0x3cc40287f7001e) (w 0x5740b0816301f2 0xc4482980e71ba6 0x1a3c404880d05d6 0x7141034dd3818e))) (q (q (w 0x36746e9880aa0a7 0x1c5438388889ba7 0x13ce279834e9113 0xcbc0fe50559ed6) (w 0xa840cf8952a0af 0x25a4a9c179141e 0x416608681471d1e 0x14ec82dc08902b1)) (q (w 0x18341b385a4a0bb 0xbd61a882f4a0bf 0x77c189830d0d61 0xc940cf834f03fa) (w 0x1a1435182d505ae 0x97c813860f0daa 0x183c5558206861b 0x1a1435b87d31026))))) (q (q (q (q (w 0x201c67c86d30bd2 0x4186063880d09ee 0x20244a9830d1025 0x13dc47a881d100e) (w 0x714125430d9022 0xed403682070c86 0x51c038807b00f2 0x4ec086810b0292)) (q (w 0x3cc00780d7026a 0x204427b830d01f2 0x201438a8169102e 0x1a3c175831320c2) (w 0x31c40688091016 0x1b66ce8dd31022 0x6fc1708e851291 0xc366d481f280f7))) (q (q (w 0x157211dc23b040d 0x1c4c77f49498a3a 0x36760df8e0092a7 0x2526d4c40f0ca5) (w 0x1b0a6e9c07100ce 0x4ec358810b00f2 0x4406b8731026a 0x1e40ff8cca9c03)) (q (w 0x35c703813b0daa 0x1b540168e0aa0c3 0x5a406b8e070276 0x63c518506389ee) (w 0x233451450658b02 0x1b8c192861b0b92 0x147480486751182 0x13dc27f88229453)))) (q (q (q (w 0x5c41fd830ca013 0x1a2446682a10fae 0x3a32186c1bf04fa 0x7f42c985910786) (w 0x19dc33d829b1446 0xc3455e8d9ca0cf 0x61c0fa430d8d12 0x3cc00782cb03fe)) (q (w 0xa0483341f581f2 0x322c36a42818542 0x1d47ae8136a0cf 0xb5c0ff81ed03de) (w 0x41620f6c1bf05b6 0x8da0f7c07102d2 0x20c35882550c4a 0x1cac3be8741036a))) (q (q (w 0x2c844d640838e62 0x11dc1ba8399069a 0xfbc2d480830872 0xc1c18b8788836b) (w 0xd5420783c68e83 0x1aac25643c78bda 0x41662908f5d886e 0x3a1c1d685ed1b51)) (q (w 0x38841ae89289b53 0xa0c057417d82fa 0x10dc72d87b09253 0x14741f784751096) (w 0x41ae1e48370a0d3 0x19dc14181fd2051 0x3d72836c2a10692 0x1eb474684e70206))))))))) (q (q (q (q (q (q (q (q (w 0x1ac4207875b0f82 0x1b542f48b090cb6 0x1b041888305069a 0x7ec3584103818e) (w 0x3dd41ce44e7a0aa 0x17b42c6878b1d1a 0x35b420c8adf0c4a 0xc141a681b50b1b)) (q (w 0xc440be834920da 0x3d7607c8884836b 0x17443da8d9d061a 0xc4c0b247b58b02) (w 0x396c3b2c7930eca 0x16c23c84770a42 0x16e1f781b506fe 0x11d425587590209))) (q (q (w 0x59421c80af0ec2 0xc141a6858d0106 0xd24836829b0626 0x20e0be831107de) (w 0x148472d84190ec9 0xdfc23c84770746 0x1ed4409805b0106 0x16a423686d907de)) (q (w 0x153c40581bf03a2 0x205c063880d09ee 0x57c3fb405b9c22 0x17547fa40839a2e) (w 0x16c14dc715036b 0x31c40684f71016 0x2bc095847480b7 0xc4c18284390506)))) (q (q (q (w 0x4ae0be875b0e62 0x11dc2908e5b0f59 0x204c095837f08f2 0x11b41f784e70f6a) (w 0x16c40588170db2 0x202c14d806d1012 0x1b4063880d09ee 0x1e0202dc6c10a4e)) (q (w 0x1d8453682910d86 0x1fdc0b2800f03da 0xa042c68a4520c2 0xc141a4834d100a) (w 0x31c40681bf0626 0x1ed4409831102ba 0x4ae40b846d0db2 0xb6c0078a6d03fd))) (q (q (w 0xc3452290610fee 0x4ac40282810b1a 0xc4c1828349069a 0x11b43da88130622) (w 0x39c063880d037e 0x153c40b815d0db2 0x4ae063880d09ee 0x14843d6840f1ec1)) (q (w 0x1947f7417d88e2 0x196c36e858883db 0x2bdc6b6826313ea 0x11cc1ba81ed0fee) (w 0x10e414182a102fa 0x4184007803701da 0xc4c4028169148a 0x6fc23687b51026))))) (q (q (q (q (w 0x39c063880d09ee 0x139c39983ef0db2 0x1b4405812b102e 0x1b4405829b1012) (w 0x4ae063880d09ee 0x5f649e829105b5 0x13dc02d812b203d 0x41a202dc0c7101a)) (q (w 0x236440b88131c42 0x28a428e85d50ba2 0xd344d6412b837e 0xa0606b800e83db) (w 0x2014141c50503d9 0x1acc063880d02c2 0x186c48c86528537 0x157c28a84bf1456))) (q (q (w 0x204420a829b0aba 0x207435388170d66 0x4ae408880b0256 0x12fc1a4896503d9) (w 0x205c79384151976 0x6fc514851d0baa 0x322c2e88aa48537 0x59c7828d2708c6)) (q (w 0x1a2c18988050a0a 0x12746ef87f71b0a 0x31c40681bf08da 0x205c35988110d1e) (w 0x39c14d881d0d4e 0x1b402d88110256 0xb4a02dc8091016 0x186c19285cb0d12)))) (q (q (q (w 0x11e448188c106ea 0x19c007412b88ea 0x7d407c80f30fee 0x1a244a482d302c6) (w 0x2044734881d082a 0x254c4a0881700f6 0x175c5778e3f1dfe 0x202c0df805b1032)) (q (w 0x28ca02dc46d00da 0xedc3aa406d81a2 0x14842918231076a 0x2c8448686e5071a) (w 0x67c19686a30d6a 0x205c5848f648537 0x1b4c73a87150bd2 0x38040bb800f0536))) (q (q (w 0x354c4d980eb01d2 0x34a40b4881d00da 0x141418883050b52 0x31c4068313100a) (w 0x207428e890c82ef 0x388a14dc6a30d66 0x147438f88c10baa 0xad2186c6d9065a)) (q (w 0x95428d878b0fd2 0x194c0f6865b1976 0x17a41888305082a 0x1c1c40b82b58daa) (w 0x1b4c2d4830d103a 0x201428288110536 0x12ae063880d0626 0x205c293c4151321)))))) (q (q (q (q (q (w 0x201c5ff88130c02 0xa6c36a85e90956 0x201428281771022 0x31c40689170626) (w 0x34320bbc80900b6 0x11e2255c51d1182 0x10e07582bf0086 0x3f2c82685d705c9)) (q (w 0x1626063880d0562 0x3ac1188e211d41 0x16a46a989b316a6 0x38322c6c32d04fe) (w 0xa6e063880d0536 0x204a353cff30ab5 0xa6c40846dd9d6a 0x16c40481770b12))) (q (q (w 0x40cc2c688128537 0x744196851d0dd2 0x26ca2c6c8171022 0x1b723accd53193e) (w 0xcb413f86e92066 0x1c4440b858d100e 0x204428e88090536 0x16e02d81770b12)) (q (w 0x39bc31f8e090da5 0x1acc063880d0a2a 0x3834404429b8e0a 0x20342c4c7050d66) (w 0x5dc02d881d018e 0x1a043518dce80b7 0x36740298b6882ef 0x16362e885811b72)))) (q (q (q (w 0x171c2e283fb0769 0x1ad423489fd06ce 0x17442c086830d6e 0x14143f5892e8dbb) (w 0x6d23b2c46d093a 0x308477441b58a0a 0x2f9434086850d46 0x5ac68b47938d46)) (q (w 0x1fae35a83b48f6b 0x23824a4c3670769 0x3e47d34953838a 0x2aac8138ba90d12) (w 0x18dc0e2820102d2 0x1d962a7876492cb 0x17544d6c1bf1451 0x29161b88e0a9467))) (q (q (w 0x381c09d807d1cea 0x2a960b487c320c6 0x240c42583e717dd 0x342c2e3484b88f2) (w 0x2b7434488cd01f2 0x15a577c1c51556 0xe3404681c901f2 0x1d44a4800f00d6)) (q (w 0x4ec036846900f2 0x286c3e186830d6a 0x11a41b6800e80d7 0x2b74345829301f2) (w 0x2a92035c06b1556 0x5a403585e715de 0x1e63cf836480d7 0x23840da82eb12c9))))) (q (q (q (q (w 0x6d60e28792811b 0x240c23a82351181 0x2ea43f547939096 0x1ec71347c3926e) (w 0x24524407b8bae 0x292c74983f106e2 0x9a459186070c02 0x1c4c24b87ec8fd7)) (q (w 0x309c0dd87ea9097 0x238431b85d30dae 0x1fae17287110a0a 0x3c143cc80771489) (w 0x23d23ccc5050276 0x43c1da490389ee 0x236282808c821f 0x99c04383430495))) (q (q (w 0x59c42886410376 0x59c555885092cb 0x1fae3f58d98948b 0x1952525c54b1cdd) (w 0xca41a586e11e52 0x84c5a84aab865e 0x16c090880495bb 0x59420c841c95df)) (q (w 0x1d14391876306fe 0x1aa20ec0cd0e86 0x39d2035c4f705d6 0x1ac23a2c2010c2a) (w 0x1d141db87638f5a 0x2a9455582251642 0x1ac3e3858d1026 0x11dc28a852106ea)))) (q (q (q (w 0x11b421c80a308ea 0x203427b805b0176 0x207440b83ef018e 0x11d23a2c15d1012) (w 0x1d34290843701da 0x5943b0875f0f22 0x4c1d28aa3081e 0x1d1420e80010036)) (q (w 0x204402d80c70562 0x46440e881707de 0xdd4590474595de 0x6c00983a10206) (w 0x26cc074819f083a 0x1d144058d53065a 0x203440884f700b6 0x207440b83ef018e))) (q (q (w 0x40e57781191012 0xc4432d826300dd 0x204c20783c70bda 0x1ac2c687ad09c2) (w 0x28c23a85150a42 0x2ec23680cd0872 0x1f043a4873f07de 0x5a440e881709ce)) (q (w 0x1b040818313100a 0x16c40480c7101a 0x10dc23a406b9022 0xe9420787ad0a42) (w 0x400d801301da 0x16c158806b0006 0x205c273873307de 0x1ae404881d0206))))))) (q (q (q (q (q (q (w 0x9543c287790eb1 0xd3c182831104be 0x16a4035880b065a 0x40c40b8809103a) (w 0x1be0ae808280d7 0x2034236808d12b9 0x20e38a8809018e 0x1c8c3a183130199)) (q (w 0x38340b487c2811b 0x3a404680c3100a 0x20c4058d5301d6 0x31c40684f700b6) (w 0x207403587151012 0x1d0c066406b9022 0x17d47a740838e46 0x237c207865b0cb2))) (q (q (w 0x2ec3b240cd8f62 0x40e063880d00b6 0x15745ac840b0f59 0x10760b084e71d2a) (w 0x1c7c20e81031009 0x1ac28e854f1012 0x3baa081c817103a 0x59c428441d8872)) (q (w 0x39c3fb888509c3 0x10bc1a884751faa 0x1414497846b0d16 0x261a2c6c0c7101a) (w 0x1ca40208fbb0fde 0x201406180bd0f26 0x203405d85a90b1a 0x1274158851d018e)))) (q (q (q (w 0x28cc403854f08da 0x1636326880900b6 0x11ac3418d551a4d 0x20c282892f0022) (w 0x1c8e40680bb100a 0x127439180c30119 0x10742a780c708da 0x202c13f851d0086)) (q (w 0x16c03581030b1a 0x26b2035c809103a 0x203442588110bae 0x1744f24103818e) (w 0x10e423a437f86fe 0xc4c2c6c0831fc6 0x97c80a851d06fe 0x40c4038817018e))) (q (q (w 0x31c406884b1022 0x207440482b10176 0x261a081c05b00d6 0x2304374819f1cb2) (w 0x175c196851d12d6 0x20344258811103a 0x202c13f80bb018e 0x3ac051903e86ff)) (q (w 0x201c12f8d53202a 0x202c40b881d06fe 0x1ac404805b0206 0x14144a98a288207) (w 0x212c408880912ba 0x1c4440e805b0176 0x40c063880d0ba6 0x1fac4ae437f80d6))))) (q (q (q (q (w 0x1ac404810306fe 0x16c05d80c7101a 0x31c481880c80d7 0x14144b2410380d6) (w 0x1cd421782f486ff 0x13541d6846508d6 0x157c28d8517097e 0x30c05e81611976)) (q (w 0x377c3fb837f100a 0x1acc063880d0176 0x29143fb42f5882a 0x24bc175868b1bbe) (w 0x31c40680bb0a0a 0x11b424e82f50d66 0x202403581031022 0x205c404895d00b6))) (q (q (w 0xad202dc06b1f8e 0x16a418988050a0a 0x1acc36c80c7101a 0x202c081806b1022) (w 0x16e40b880900b6 0x202402d87071c19 0x1ac35980c7101a 0x16c2c4806a80b7)) (q (w 0x264202dc0c7101a 0x98c3fd4103880a 0xcf466542b584be 0xdfe02e873085eb) (w 0x15a2c4cccb0da5 0xe344a440578802 0x1ad40bb8b210bce 0xe3402b85ca8e47)))) (q (q (q (w 0x1cfe042809680af 0x81a3a1cae90dcd 0x2ec58d4745910a 0x1d663c58c048e93) (w 0x1d123afc3711b29 0x1b4c30786850d6e 0x12fc79347458dae 0x1d9605d8fe08ec3)) (q (w 0x2ac23a4c7490fa9 0x2b9a3c9c42f0cf2 0x10f434647c38352 0xed431c8a4a8f8f) (w 0x1fae63a88f309de 0x1fbe169819f15cd 0x167a3fdc681156d 0x1ad44a4485188ba))) (q (q (w 0x32c246fccb111de 0x18d422e89490d6a 0x2f043008ceb19b6 0x24be27783b491df) (w 0x7fa4a9c7eb1039 0xd443ea49659c9e 0x26b634185e908d2 0x2ec514c6d30dae)) (q (w 0x26b43694a459fc2 0x13dc7f080bb19f2 0x292e3418462935b 0x3462551c3ff0cd9) (w 0x13dc3694aa58a5e 0x2ac62a587529557 0x2ba627b88031039 0x202c577d00716d5)))))) (q (q (q (q (q (w 0x2da627b8e4f103a 0x2bbe27b8e4f15dd 0x164a3f9c1d30fe5 0x2b9a5f2c17b06ba) (w 0x2a7e1be8479153e 0x81a5f7c4371151 0x1adc5708c891af6 0x30162ed86010d02)) (q (w 0x407a610ce4b1029 0x23cc40e4c2789ee 0x13dc682875e9913 0x342e27b8fcc8ebf) (w 0x172a46fcc0511bd 0x301632181c7071a 0x1d7a686c0b101b9 0x1a0c6ca4d7b8d06))) (q (q (w 0x33e43698c8b1b3b 0xb926e7c0db1917 0x3832700cfcb0562 0x381e303875f0d06) (w 0x2004708c98f03c1 0x396627b8dce9c7f 0x13dc3698d691af5 0x39d62ec904c9ad3)) (q (w 0x33e436985971b39 0x165e24b904d09ee 0x2ec41aa8f03172d 0x36762be817918d6) (w 0x138a720c5391c81 0x138e0d4837d151a 0x24f24c9c1a91325 0x2ac47fe4a8d9316)))) (q (q (q (w 0x18247048ab19a4a 0x349635989090da6 0x2abc45482b91181 0x210c51e8e93999a) (w 0x3a864c9883908da 0x392c21b86271b39 0x14145144d9d9152 0x2ffc05d8313105e)) (q (w 0x8c43ac4a299086 0x2304374898707ce 0x147419689b3178e 0x28a675083111452) (w 0x2f34750c3111d59 0x2b9c7258aaf0c52 0x207428e8d9d178e 0x226a6cec64d0d82))) (q (q (w 0x3bae6ce829900d6 0x20f614c806b1079 0x3b607687330d61 0x1e4c5af84750146) (w 0x3f8447080bb044a 0x5e428e882b0a0a 0x20f414c806b0626 0x19345148d9d1dd6)) (q (w 0x1414241483d9a4a 0x120e41e8839148a 0x6940d5843901d9 0x138c6668aaf1152) (w 0x222a076c83b0a3a 0x220444980ed00d6 0x3b669282990906 0x393c5b582250e81))))) (q (q (q (q (w 0x12fc26284838f5a 0x15742ad8e95080e 0x13542af44e382c2 0xd3a41ec40d1077) (w 0x29161958a29849e 0x1eb47f64d9d8e82 0x12fc2414eeb96b2 0x20f42ae855b080e)) (q (w 0x28f440f816116b2 0x2012241c46d1086 0x3a542ae84071dd6 0x2f1c7f9851d16e2) (w 0x2dc4241881d0a3a 0x3b669280ed1012 0x1c9c3c0805f1e71 0x3b0c118862d0fc2))) (q (q (w 0x3ac46086e9144a 0x1f0c46b832d083a 0x1846c94483978e 0x3b607688108c5b) (w 0x3f8436780bb1c15 0x235e06c88048d9f 0x307c3174a3d9012 0x16326c9c7e1168e)) (q (w 0xcbc514458da02a 0x382e484881c9453 0x14743534f398c02 0x247c28284bf1e72) (w 0x9ac10340ed81da 0x3b607688108d4f 0x3ce60f081b703b5 0x2eb23a4c7491fc1)))) (q (q (q (w 0xeb45af8735017a 0x16445cd83b90cf2 0x146c0bc87d30faa 0x17a429347d38a2e) (w 0x4a405d8b9496bf 0x1d543ad83bf020e 0x2d4c12783070e82 0x213437f8325069e)) (q (w 0x145c80d87d310be 0x82410f83dd0a2a 0xed42ad855f105a 0x12fc28284ef0c2a) (w 0x242436985e907ae 0x1a3c44688a10d66 0x2dc44174107900e 0x1d243d688530e82))) (q (q (w 0x19544498411046a 0x17a434186b31322 0x4a612f86d70da6 0x8d432a85e91c15) (w 0x145c208825f0eaa 0x8d432a43bf8a36 0x1f4e5a887550e93 0xefe1778317077d)) (q (w 0x20bc4848b370e01 0x12fc282855f077e 0x145428d85170252 0x97c1a783251976) (w 0x36fa083c807020e 0x264430a8089080a 0x17a41eb87f91c12 0x207435989090da6)))))))) (q (q (q (q (q (q (w 0x5740b08163102e 0x41e40386c1020e 0x1d84094cb5f0dad 0x201c0838817077f) (w 0x19d4454410781da 0x292c369476194d2 0x214e0768816905b 0x282613b823f1411)) (q (w 0x12fc2828d09103d 0x292e42186b30da6 0x12fc32a8de30ab5 0x1acc48486d30bd2) (w 0x97c1a78325103a 0x2644202802094d3 0x152c2f4860f1412 0x1fe441780891212))) (q (q (w 0x1b0428285011c12 0x5740b081630252 0x41c0768a4b14d2 0xefc403402190a6) (w 0x8640888530042 0xc1c08d90591e99 0x104441d40ed862e 0x141406c85fc820f)) (q (w 0x2e3463f813a877f 0x1fe675184e48bfb 0x20be02f835d1659 0x10a41dc41d1f61) (w 0x107439a883b11b2 0x104426a85588087 0x214e1c188ea9077 0x2f1c7758e0f0ab9)))) (q (q (q (w 0x28260b08e9511b3 0x26740f0803b0b19 0x412a01dc179205e 0x28ba4cec8a90732) (w 0x163c0ba86730afa 0x28be1e28bbf0782 0x292e5078e7b0d61 0x2072534c5ed1321)) (q (w 0x147440e4a099412 0x843838a09166f 0x11da504c8070a9e 0x97c5a444778872) (w 0x205c35981611693 0x843478a090e3e 0x17f2504c8070a9e 0x2d7e40485fd81b2))) (q (q (w 0x57460384830076 0x1f642ad8bc70a0a 0x1fe43d6881d100a 0x201c06386c10f1e) (w 0x84383864d1412 0xd24373403b8a9e 0x15742ac84a5103a 0x11cc4ce881c8907)) (q (w 0x843838483086e 0x1294403864d0a9e 0x2cfa241c03b0ab6 0xec241881d0692) (w 0xee2a780210e0e 0xec241c4070ab9 0x141406c8b28933b 0x205431388529653))))) (q (q (q (q (w 0x20744028b2900d6 0x1a3c01d899d02ba 0x153c01087071412 0xef41dc87d48077) (w 0x28bc59485591012 0x3a540ae881d100a 0x201c347803b074e 0x84383864d1412)) (q (w 0x843838b370a9e 0x1ae40b803b8a9e 0xd0475a827d05a5 0x3cf40cf880b0b1a) (w 0xbac40a8a0f1326 0x20141df805b1012 0x1ac12f8cbb02ba 0x1c7c4038a09018e))) (q (q (w 0x153c010868f0076 0x205c2088a6880d7 0x1f562f78c348b1b 0x146c40b87f90909) (w 0x1ac28b8a090076 0x2022429c6c1018e 0x20145258993877e 0x1eb4429815d0aaa)) (q (w 0x1c7c4038a09102e 0x153c010868f0076 0x163403585170a36 0x236201dc8070076) (w 0x204a035c1610a3a 0x26a4460403b8076 0x17c1b2458d8cea 0x214e20a89e5073a)))) (q (q (q (w 0x217431881fb16a1 0x1e7c3f0885306fa 0x105473f878f0f22 0x169c2c085e48f3f) (w 0xd442f481710b4a 0x184562865b03c2 0x1dc423c485384c2 0x1dc6454837d0cf2)) (q (w 0x217628b84c50ab5 0xc1c3c58b510e91 0x2d04205834f062e 0x102e74a855d04be) (w 0x1c1c403806b1039 0x153c0108e95102e 0x1474383881c80d7 0x840358749902e))) (q (q (w 0x102c403406b8a9e 0x201a205c85d0d82 0x1b64205851b0f3e 0x1ac32681070e3e) (w 0x1a3c06386c110ba 0xec2c2854f0042 0x17340e485c880d7 0x1b0420387f88817)) (q (w 0x1e7e74a855d018e 0x186c405840b001d 0x24346da8a3b102a 0x207440288a91d0e) (w 0x1a3c236849d086e 0xdd425284bf0a9e 0x156c3cf843708e6 0x153c01088170e0e)))))) (q (q (q (q (q (w 0x1ae65d806b0076 0x76c32a81a91cc5 0x8543cd87e7066a 0x2d043d681fb0422) (w 0x246c20882ef0fa6 0x97c38f834f0d66 0x145c40387490c9a 0x1b04035851d0a36)) (q (w 0x16142a780210d1e 0x12fc0f6406b8076 0xcd635984150ab2 0x201428283490e85) (w 0x1c1c300881d02c2 0x1c7c19a88168817 0x153c010868f0816 0x205a01dc06b0076))) (q (q (w 0x1414359870703da 0x14742aa8805103a 0x8403581610076 0x37ec724403b8a9e) (w 0x22a40d68679086e 0x36bc373406b999a 0x164c2ca86730bde 0x10c1ae8b2d002a)) (q (w 0xfbc79384c5075a 0x101c03540439076 0x1de479887b080d7 0x22a43b88675086e) (w 0x1eb43de8740866b 0x104612d878a8817 0x3e1a23ac0e708e9 0x8c464944a581d2)))) (q (q (q (w 0x1d0e7258ae70f22 0xe8c1ce801706c9 0x1d26193878086cb 0xe8c7a08f151cad) (w 0x392c573857d0c42 0x3b2a3b8c41506fa 0xf043cdc3650f42 0x11da3cfc55f073a)) (q (w 0xd54765872b094a 0xdf47c4839d06ba 0x1c9c21c87b686ab 0xe8c00b80630e72) (w 0x11de1be8f89073a 0x102a3d0c6810b95 0x234423547b7820e 0x127406c850516f2))) (q (q (w 0x157465d806a8fa7 0x205436c883b9d2a 0x1e7a46cc29900b6 0x40721aac37d06aa) (w 0x20540638355082a 0x16c18988050a0a 0x1aa1aac8d90532 0x74423b840d082a)) (q (w 0x20540b186d90076 0x1ae14c805b06aa 0x2054035855508ed 0xa6402d835502c6) (w 0x2052035c03b03a2 0x32ec41d88170676 0x21743db43558db2 0x21763838d249077))))) (q (q (q (q (w 0x20143e9c7d31a4d 0x146c42e88171076 0x1a3c236880906aa 0x1ac359803b0a9e) (w 0x14146c487d286ab 0x5844048805077e 0x1acc035835502ba 0xec2a7868f08da)) (q (w 0x2014021881680d7 0x17445b885d51026 0x205402d830d1c46 0x230437484730b5e) (w 0x207428e832d144a 0x1ac01d854f0d1e 0x200c65d88168087 0x2072035c55b097e))) (q (q (w 0x205474a806b066a 0xec0e8829900b6 0x11d4589406b8086 0x160c51f8e4d085e) (w 0x10c40586b30076 0x6fc49e82d2861b 0x69c762830d030a 0xa2c01d8a5b05ba)) (q (w 0x156a186c0431016 0x244a19ac33509aa 0xb6449d81bd124e 0x26621aaca5b05ba) (w 0x296c16e83550fa2 0x20140e8833486ab 0x202c01d82dd1a0e 0x2024186881d0086)))) (q (q (w 0x28cc40a433580d6 0x202c01d8817066a 0x2024186881d0086 0x39c095433580d6) (w 0x1d8440a87bb037e 0xb74186881d066a 0x202c01d806b1012 0x1dc43cf406b8086)) (q (w 0x16c40a841506fa 0x205c01d81d1018e 0x202c28a8ba10e0e 0x1ac28e881d0086) (w 0x147440e834106aa 0x10c405803b00d6 0xd7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(16,77380587516760990008942679),(29,9335011860384760733783),(33,9335011834544626786359),(43,69823804943402543954854023),(45,139103724535895),(53,9335011834544626786336),(54,990909026748571795),(55,76473450434700800017309725),(60,14315123807345938309124),(61,9187518997881305768086),(64,53332622876701),(65,3099179116718851145732),(69,102266125279367),(70,3099291706709535408132),(71,113260906021007),(82,85232664866591971570057243),(89,9187550532977523703905),(91,117661972979867),(95,8120885333),(98,11342110805),(99,16979255381),(102,119688342123799251673104425),(112,9445881522747860172957),(113,1837538475210555468),(114,1026939476591943827),(118,2576145821921144589223178453393437),(128,8855464076159572877366),(129,114906549289001),(131,508960089374457885),(135,75566055071188231870718099),(138,9224371956933029675195),(142,192968183365676),(143,76775645027646455489609894),(148,9445872497398878314537),(153,8117553768722064375948),(161,8228238735114278961292),(165,52232909922324),(187,9261310487120478986302),(190,9408681751339047633046),(209,92914571714612),(211,125906363785385),(218,75868618400834982125486167),(219,10847144912193109417993),(235,1121522215793655977),(243,815249400968585364),(244,815249400431542409),(245,1049438230926401684),(246,9335178522157738754081),(247,68007870329103000978653317),(250,70126220793698691430146184),(254,572024230469156911),(255,12819292332),(263,508967236401504301),(276,56628540219439),(279,30239925592079),(285,105015844151468),(286,594274089198451683344251977864),(314,1139534965237235890),(316,140204713124045),(317,55531042119757),(320,959353042293112966),(321,76473782422015189952626721),(324,51131451834397),(331,55531511914578),(333,9408979025202296643671),(334,626466576951970530033482834068),(345,6375989316),(346,92368641335345),(377,563012082606833700),(378,1130504123529347222),(379,9445881521098123239623),(383,124258908332187),(384,192970331111500),(385,75566202618122521378513079),(389,5132011720999380514724550693535892),(398,88255274419400942389723140),(399,1148550411634647238),(401,1085493419445690537),(412,77077802650513628523192454),(413,140204713058535),(426,959371186516959401),(432,5111761501465224958596606862622853),(434,11953940565911384195142),(443,1139548159443837101),(447,1823980390281453572),(450,1153061707440439475),(468,90716957876322),(469,12839492374438441771036),(470,224306412503116),(477,16643711061),(483,508962289404715020),(500,38387453479846891496267846),(502,140754468946013),(503,69826572378191),(505,1153061706366836926),(517,34155475169369097972744221),(520,1842034373894217774),(521,563003284902903825),(526,51682885427219),(546,101167352160404),(571,3800421136335905292304),(577,53332622827552),(578,62128917282848),(592,9445881505701805949078),(594,1787976884513071108),(596,6789217063576938889350),(597,70126220505421030774784055),(604,26391030841351),(624,990887586070429841),(625,9445872508942676639773),(627,1819524076029780000),(633,1819516376025833504),(646,1135030266232471708),(647,623994625845600194305648066696),(649,53332622442513),(659,62129655521321),(703,222105577119788),(707,95669055627419),(708,77380587498733948122742934),(709,12819243040),(710,110621398472192531379150926),(715,9445872513349582594261),(726,1148555356684542047),(729,56631426015279),(732,77380661420841873899577478),(735,1153058409375146109),(766,68916889244792532868792477),(777,9445872497405053059246),(790,2751758353),(802,140204511453359),(807,4686036006805369921598),(814,9408979020804653916343),(851,1085469776657350801),(852,563003834994483255),(854,1085497268072390852),(855,9445881521099398504638),(856,27112415278),(865,12483657775),(871,5192923327529446914979628344320041),(878,5132071145447509560596275303620756),(879,2064540),(885,4685968447312394502206),(887,623994323909329235074650570885),(913,2821385952321448669251534769029672489226068030),(914,436900846605959197),(915,216055242866692),(916,243207025469734916),(917,218254266122244),(918,9408839379524223475862),(919,213858904293420),(920,222652312633348),(921,3318039),(922,224851335888900),(923,7748447747163028619411),(925,3318025),(926,3350793),(927,7674566190327542120583),(928,27112357917),(929,311994743623349231121865490508),(930,77380587548294986983727254),(931,99515802632220),(932,1769949291864244268),(933,3350805),(934,3186967),(936,3252503),(937,1153061708514443439),(938,3320765255823988736044),(939,3350807),(940,33854018585804027250196524),(941,3318043),(942,3350811),(943,76472970819351584565772492),(944,572019281996005463),(945,405366852517535790),(946,77380587498711402630520873),(947,3318049),(948,508963388110798895),(950,3219749),(951,3252517),(953,1040457421158785193),(954,3350821),(956,3252519),(957,59243416400319521383055493),(959,12819292286),(960,216057927548972),(961,14646976032994075500562),(962,217707194990636),(963,98966516178965),(964,222105241501740),(965,224854020571180),(967,213861052039244),(968,216060075294796),(969,8117526740523471757348),(970,4575053767648745979932),(971,1040457421158686884),(972,626470203840253949153092206737),(973,247617327813474943094565208134),(974,8523251547150365327510),(976,1130534363857469606),(978,3252551),(979,3285319),(980,3318087),(982,222657145061452),(983,6383294111765882896517),(984,217709342736460),(985,224307217989731),(986,9335137992517187502225),(987,34155733477830424946540573),(988,100617462030484),(989,1040432131384615062),(990,62126098341920),(992,3318109),(993,463926292795285545),(994,1148555359436914863),(995,1126024166355148978),(997,3318111),(998,636377351706831180215142916232),(999,10847144917140509089798),(1002,508962287793840169),(1003,8560329705973257527465),(1005,9445881505701604622486),(1006,69827377741871),(1009,1319623416538112078),(1010,77380144857964065217847501),(1013,9445881522749202899157),(1014,9445872500154570547348),(1015,57430765657770606170251351),(1016,68727060865041),(1017,2048766033420227541992927238889511),(1018,9224227818652189425818),(1020,37480131907821365579317276),(1021,1153060609002873059),(1024,131951059410985),(1025,140204713058524),(1040,140204713124060),(1043,76774980719650129333895310),(1046,9445872497405791477956),(1047,508962289739964421),(1054,53331481591837),(1058,3320796782121629925382),(1060,37480242601799905454964764),(1061,1139547610023633044),(1064,71335183677961896854233301),(1065,614090803484090946724596883473),(1070,140204713058517),(1090,1040432131183337622),(1092,1157564208629399648),(1108,56631157776466),(1109,495452589698506793),(1110,1148519072331612183),(1111,828761848849604741),(1112,855785096552554646),(1113,828761848581169285),(1114,69827377741886),(1115,1153060609606820059),(1116,67626139820100),(1117,563009333223923780),(1118,59380406591524),(1119,4612194980716322660393),(1120,69825297276990),(1121,108313439240333),(1122,9408812373322977894598),(1123,463909248217432086),(1124,279253416822562857),(1125,77380439942792452984569952),(1126,1071984270166614182),(1127,572024230469492798),(1128,72544293892951421138411689),(1129,1153061708313116883),(1130,1013408883010084885),(1131,117110136283164),(1133,121502545084448),(1134,34088551882774),(1135,633901773933556344464890044585),(1136,1153060609002799278),(1137,815239504021577868),(1138,828762948898160788),(1139,1148557009912430812),(1140,8744711522236567945300),(1141,60480052568134),(1142,51682885673030),(1143,633901773859769369270167445601),(1144,4649007398023202455628),(1145,140754603188444),(1146,140204712927452),(1147,17114325164),(1148,1148557009912398040),(1149,1148519072331514006),(1150,55531042136100),(1151,1148519072331612310),(1152,101167016476724),(1153,140204712927445),(1154,1013430876867567764),(1155,633898146676441616215547707565),(1156,140754603188460),(1157,3320765255823988793390),(1158,69827176415287),(1159,1040449722765156487),(1160,563012082606932016),(1161,828761848916811924),(1162,387322213545590788),(1163,30240126828564),(1164,139104999932013),(1165,76473781971622239651889184),(1166,1148536666665304214),(1167,1153060609002873052),(1168,7932928714643804070023),(1169,101167217746067),(1170,117110337872019),(1172,3025504733163744821267),(1173,1153060607593160878),(1174,99517144924214),(1175,1139532216055480524),(1176,121510330744989),(1177,105015844151461),(1178,1153060609002799309),(1179,1153060609002676381),(1180,8781695141206178586793),(1182,140200551833772),(1183,125352715100269),(1184,1148557009912398008),(1185,138544975421525),(1186,1153058409375244457),(1187,140754468700269),(1188,1031444175731146949),(1189,6494042131851214160008),(1190,950360688727212182),(1191,1139534415481462938),(1192,77380587521269540660576461),(1193,9445872513350387802238),(1194,139103053660317),(1195,46733808001044),(1196,1153060609606819997),(1197,8043753310768959438996),(1198,1278005),(1199,117110136283270),(1200,53198639728292136364343429),(1201,1278077),(1202,9445872508950931824823),(1203,136901613240372),(1204,69822679744544),(1205,69822679760934),(1206,136901614182452),(1207,1474589),(1208,77380144799411771899764896),(1209,1017933926738911410),(1210,141303956250748),(1211,83023128215684),(1212,2064437),(1213,2064564),(1214,1148554809681158351),(1215,201766424133708),(1216,33854018585810625662386222),(1217,90712930852902),(1218,4685936918815998140457),(1219,572010484829143110),(1220,1474685),(1221,9445818464106941382829),(1222,1153061709319880926),(1223,9664012297),(1224,62129655382057),(1225,77078356079871730688172084),(1226,7010591510958058078358),(1227,76171182117838041390874820),(1228,100615448477828),(1229,7674638247921714266145),(1231,139102919516317),(1232,130299711848496),(1233,13221101638),(1234,101166076821556),(1235,279801652587444636142385905670),(1236,906210496653181138927253831743),(1237,75264413966151874183225470),(1238,77380587521264585139462185),(1239,9335097462319832735908),(1240,34088551882790),(1241,69822679785510),(1242,30240126844950),(1243,495452588020785190),(1244,1153058409375523029),(1245,454917442998018089),(1246,76774980719648480066453646),(1247,62128917225501),(1248,486444290798026772),(1249,486444291267928132),(1250,130300517498972),(1251,99516339626118),(1252,136901479678077),(1253,1126024165750956215),(1254,828762948898103429),(1255,69822679752751),(1256,633901471333153050184327495884),(1257,51132458647620),(1258,69827377856604),(1259,62128917299292),(1260,1153058409375260853),(1261,91817744195637),(1262,54431530385428),(1263,833265998501306502),(1264,140204578291884),(1265,62125158744072),(1266,62128917102600),(1267,120411020517526),(1268,55531511914516),(1269,70126147164337935236415580),(1270,119311373705301),(1271,38085258954455229361668140),(1272,1026920776303419446),(1273,563017029805252677),(1274,62126567981073),(1275,125358554259621),(1276,81919790981188),(1277,101167352160420),(1278,1040433780048076967),(1279,1031425482020004013),(1280,1121496924677243028),(1281,62128917102660),(1282,4612194984565687418948),(1283,55531042111558),(1285,1148538865957093533),(1286,436895897662758932),(1288,136901480063109),(1289,92370050818182),(1290,8707655931444088512657),(1291,76473450434700800018735264),(1292,136901480063140),(1293,76473782494107423305220253),(1294,1121500773102297238),(1295,9335097462319832473764),(1296,108307600261140),(1297,69825297104947),(1299,436895898602676292),(1300,69822142816288),(1301,1148555359906676919),(1302,1153061709319979213),(1304,8560320698775009263749),(1306,117661570228391),(1307,62870636653085369849487502),(1308,72845455256526777146785932),(1310,117107988004892),(1311,1126024165952250003),(1312,7859114702455671259283),(1313,117110270566547),(1314,30239724216352),(1315,140203706269883),(1316,77380439978837199902269574),(1318,990912325283455124),(1319,563017031214735452),(1320,1013431976379195542),(1321,69827377741879),(1322,572025878663061559),(1323,141304358969440),(1324,972895731307806868),(1325,959367338091946117),(1326,9445818464106941358256),(1327,1121523864994226360),(1328,495452589698629654),(1329,67102135280663800793243798),(1330,9445872477612233072813),(1331,7674638264415596716168),(1333,1153058408905744568),(1334,779215654804922503),(1335,1121528813870391480),(1336,1121523316177813670),(1337,8117346603139205333137),(1338,77077544414117043620905126),(1339,8302007728900404797638),(1340,1013430327178879174),(1341,972895730301067411),(1342,55531041751060),(1343,1153061709118447806),(1344,896317493198864519),(1345,101167216762901),(1346,42540407589477549259031706479166587036),(1347,1144046262788087982),(1348,8117346605888185802900),(1349,38387490413869084560539692),(1350,633902378027517761154866208951),(1351,8781695141208258961583),(1352,67627347927110),(1353,37783101318059662709833774),(1354,77380144799411771631329440),(1355,77380144799408473029337248),(1356,1071983720074371111),(1357,1040455769877504071),(1358,4726373431238916359465472586301590),(1359,55617340012301285031919703),(1360,1121523316177961144),(1361,77380144848951916751347888),(1362,77380661420846272550281435),(1363,8781474434586324025489),(1364,138001058799764),(1365,1153060609606820053),(1366,463918595072901142),(1367,56631157776406),(1368,1153061708514320556),(1369,222660030251014),(1370,819750800968704151),(1371,1153060609606951141),(1372,8855473099851636269140),(1373,56630687973398),(1374,1044962122310688903),(1375,1153061708313157822),(1376,124806919266468),(1377,1022418282630906004),(1378,43985028849681),(1379,8523224525002509566087),(1380,60480052453414),(1381,67102135271650004267352209),(1382,8449437547608159715461),(1383,1076461478293684399),(1384,828762948898250902),(1385,76473819184913246393303190),(1386,60480052568102),(1387,55617339886213690410459230),(1388,572019282331623472),(1389,1153058409308160169),(1390,37480722248671019093557285),(1391,62129655119889),(1392,9335097462319832473769),(1393,8117310574342186369157),(1394,56631627399206),(1395,56631627538470),(1396,1139543211977121918),(1397,139102985871469),(1398,1080961229026295973),(1399,77380661434357071029641399),(1400,6494006103054195196039),(1401,116558702747783),(1402,1121500773102297223),(1403,16107307089),(1404,9335065929974743187604),(1405,1071984270167023814),(1406,69827377872958),(1407,138550680191030),(1408,9445881516150320775340),(1409,138553901416550),(1410,9445881516150925017260),(1411,1130533264211607716),(1412,69826572550191),(1413,1153061707238981804),(1414,1135032458745126981),(1415,125355601207437),(1416,824258248953725061),(1417,63777626210742464689619076),(1418,77380144799411771899838671),(1419,9408924968811891458255),(1420,1153060608667197597),(1421,990909030103941189),(1422,4361173682034490242070852326752391),(1423,131400163344446),(1424,9261305965378909757502),(1425,8892375605650314879142),(1426,1153061709319880919),(1427,101167217918085),(1429,3136320334185749331972),(1430,62128917086216),(1431,6789217026189180969028),(1432,1080994217999302821),(1433,4685981961960171225126),(1434,70126220951315328780828720),(1436,77380587534779237883355304),(1437,91812442480676),(1438,495452590436704297),(1439,69825498669118),(1440,1837530776884428881),(1441,139104060407987),(1442,1130522268155822230),(1443,495452590638030889),(1444,9335178463332792606752),(1445,1148517422460141725),(1446,968371786755506323),(1447,118209647976595),(1448,37480722248671019093557292),(1449,47832917008403),(1450,1013429776953229457),(1451,53332421550148),(1452,572010485097168925),(1453,572010485097603104),(1454,1153061709319692478),(1455,68916889244785385506316340),(1456,1080994217999442092),(1457,1148540514956067020),(1458,45633893752854),(1459,1148555358362910831),(1460,77380587593328783763947574),(1461,1153060607593136300),(1462,1026918033095172228),(1463,108313439338637),(1464,1153060607123431581),(1465,122604070322238),(1466,463924642386993193),(1467,8117540287063797440669),(1468,9335025395928627847325),(1469,8191340761509778399382),(1470,8117540287063797440645),(1471,572019281996062790),(1472,34155881006742070077235208),(1473,1148550411634647206),(1474,53199119357155448965939336),(1475,123709890871453),(1476,508960089911697440),(1477,6510313489),(1478,68916889244808476659810461),(1479,14429642884),(1480,69827176046639),(1481,69825296998447),(1482,1116992224665829524),(1483,37480832969667857997201452),(1484,37480869804611960045961244),(1486,123710025187532),(1487,1148557009375576286),(1489,572013782222954537),(1490,968374535333134468),(1491,118209782145156),(1492,9335137992517053178016),(1493,68726255427661),(1495,463926291117498400),(1496,59380540940324),(1497,463924644199129120),(1498,1148557009912258735),(1499,1135029716073300092),(1500,105007051849766),(1501,77380661380308928101482672),(1502,59380540940356),(1503,55531578957860),(1504,1139547611097522392),(1505,37480832969669508069965873),(1506,33853944789819433645621292),(1507,8523595835),(1508,59380406452275),(1509,59928551669828),(1510,56631627014151),(1511,990910129817288852),(1512,1148557009375387838),(1513,30829748429673169972142086),(1514,9335178533710396661980),(1515,572024229395554336),(1516,108312969494662),(1517,563005485000196132),(1518,22542538678277),(1519,631425591586668718407550746814),(1520,8523251546600273789063),(1521,8117535783463230546077),(1522,55531914207237),(1523,968378385771675814),(1524,972895727079120967),(1525,77380587498728997971075140),(1526,68725181653069),(1527,56631157809239),(1528,572024229395554366),(1529,69826370846779),(1530,623989487689483388551901184148),(1531,1148557009375469775),(1532,140204713058519),(1533,8892262985418631422092),(1534,1085494518219399313),(1535,454893802491289620),(1536,33853944789827131569438764),(1537,4132561619851944771660),(1538,1040455772629491847),(1539,222105241526313),(1540,69822209974304),(1541,8892375605650314944687),(1542,140204713058477),(1543,4648863265240792809516),(1544,1148548762098712766),(1545,1148557009375445175),(1546,999917329072046230),(1547,38386863166017186210103340),(1548,50583642480708),(1549,1139540462862188716),(1550,56631627382820),(1551,463926292258414633),(1552,126451219996759),(1553,67103352950408152362049574),(1554,999917878961037335),(1555,139103322153086),(1556,8412688192243149996164),(1557,1837521980522930254),(1558,1153060609002873019),(1559,77078356174455570743861416),(1560,9445872513900143394990),(1561,454914145604108324),(1563,9408961006405741690977),(1564,77380661366798129219485894),(1565,1153061708514443436),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1121517267924459668),(1569,9408961006405808742613),(1570,1139547611097309341),(1571,1148536114828992690),(1572,140204713124076),(1573,1148536114828992693),(1574,828762948696719399),(1575,9408979025193572409412),(1576,9408965499558397796542),(1577,1080987069898653895),(1578,563003286044188704),(1579,1130504673687797908),(1580,999917328870326343),(1581,999917328869679127),(1582,70126220933327874010955926),(1583,4612194980717128228932),(1584,564555368375268550273622294676),(1585,68726725247067),(1586,70126220951332925597876358),(1587,1080995317645164735),(1588,77380661434356521609445582),(1589,463926291520200745),(1590,8523395679932774531204),(1591,69827377872990),(1592,77078319244940828349309135),(1593,8117490718327281189009),(1594,9445881522748665798861),(1595,8892267488468502978700),(1596,1153061709118578863),(1597,959367887847833757),(1598,6493974569610130817159),(1600,1148554810352271576),(1601,53331616104480),(1602,959366238378950813),(1603,68726255534157),(1604,140754468700286),(1605,633901773084934054532141981828),(1606,311990209856328229287444906016),(1607,56628540227631),(1608,56631426162767),(1610,7674638256168252850309),(1611,1148538315999994054),(1612,88255311515560969450618884),(1613,9408961004756541432034),(1614,131407076188294),(1615,727939573918184966781059522583),(1616,572019282331623504),(1617,1139547610023649464),(1618,1148554809278398648),(1619,563012083211083824),(1620,9335178533710866424028),(1621,15905726481),(1622,75566202636138020875944082),(1623,9335065929974743072916),(1624,9445872513900143747292),(1625,55531042029576),(1626,130298906689604),(1627,7010591510958125006983),(1628,131404995559591),(1629,62128917299232),(1630,1139547611097399480),(1631,62129655521297),(1632,69521204589670402033369222),(1633,8486475169637499846790),(1634,62129319985231),(1635,572019281996005438),(1636,62870636653085369849487496),(1637,1130507972356915350),(1638,56631157776422),(1639,8892375604550803300525),(1640,1148554810352263352),(1641,1085497268072390820),(1642,1247550429136035916),(1643,1153058409979617464),(1644,1148554810352246968),(1645,1121526065091354820),(1646,100615448576132),(1647,12282159236),(1648,972895731307823254),(1649,9187519006128649724039),(1650,1139547611097505976),(1651,69520245219352135872135336),(1652,55617339985305522233745444),(1653,1121527164602982497),(1654,1153058409308528824),(1655,572019281391935567),(1656,37480832969667857997201445),(1657,222852783928990245327164710916),(1658,55531914567716),(1659,1035925232349929606),(1660,1153060608667295957),(1661,8449437547608159789189),(1662,7969961830873688367239),(1663,1040432681274720391),(1664,224857711657009),(1665,1126026915805282482),(1666,990910679573217413),(1667,1139527816062607517),(1669,1153060607929049301),(1670,810733704968315012),(1671,9445881516150320775343),(1672,121510263562372),(1673,9335043394382272430189),(1674,77077913344508114605703313),(1675,76473450434700800018350225),(1676,9445881521099398504670),(1677,9445881514501254799550),(1678,9445881516150522241214),(1679,1067452079008948356),(1680,71637304411861567680061588),(1681,1153061708313141438),(1683,1139548160517644445),(1684,140204712927389),(1685,77379554490087314904318097),(1686,972895731106570390),(1687,1121518367436087446),(1688,1148557009912316094),(1689,972894631594926228),(1690,34087612186641),(1691,1153058409979633880),(1692,69827176546359),(1693,1153058409308528856),(1694,1148554809748234456),(1695,999917878962176135),(1696,999917878962151559),(1697,1121518367436087431),(1698,628946084066479763374172848263),(1699,1040453574143393927),(1700,1121528813937500375),(1701,9335137996365948010660),(1702,972895731106242695),(1703,9445881507354093748381),(1704,69822679760918),(1705,69822679785494),(1706,1139543212782297220),(1707,77380661420845722727334094),(1708,8191322758109539254407),(1709,1139548704904274066),(1710,986407079945396372),(1711,1130525566757953671),(1712,77380661308244735987212496),(1713,990910679572709523),(1714,138554573168781),(1715,222855504344242878904793227270),(1716,77380587534781988810170577),(1717,9408961000907847622825),(1718,7584202769),(1719,999919528296767623),(1720,1121523315305283753),(1721,62129789599785),(1722,131399223476265),(1723,76473745600622576568541353),(1724,72845344589573134576918664),(1725,76473819383094722090934476),(1726,77380661380308926557970608),(1727,69521425955105635693084806),(1728,75264524646616316440338529),(1729,999919528296767638),(1730,1148518522240155798),(1731,1139543212245655772),(1733,13503584177088541343783),(1734,1148557009912266936),(1735,1139547611097530552),(1736,1148554810352271544),(1737,970583076095590595141503926313),(1738,9335065929974743187652),(1739,8523224525002509721750),(1740,1139547611097522360),(1741,139105000063069),(1742,1819484488779169821),(1743,98967322140813),(1744,1031424932129874068),(1745,70126147164367078200475797),(1746,9408924944619749482641),(1747,255032272667680624427061526532),(1748,123315119582654135857242190),(1749,70126147164364328347664516),(1750,1837528577726980174),(1751,38386715538020300621275180),(1752,1153058409375604949),(1753,71335183677961894102401192),(1754,1139529467276009619),(1755,62128917299229),(1756,1040457421293019305),(1757,563012082607079492),(1758,62127574925380),(1760,959366236768223379),(1761,9335178527112722636983),(1762,981889732597473426),(1763,1139532216391082190),(1764,9408979025202901713068),(1765,8449626711987856973988),(1766,131957436235919),(1767,5192923325111779774727307115536533),(1768,56630687997974),(1769,53198971783202859289526405),(1770,950360688592978068),(1771,8449563661043385147557),(1772,9335097462319832539309),(1773,136351858475049),(1774,1148557009375518910),(1775,1139548152262303761),(1776,59928753053766),(1778,62129789739056),(1779,8560320698774942154901),(1780,116562259910788),(1781,1130525566690705558),(1782,77077802650529023699435670),(1783,1130525566757953686),(1784,1148554809278390456),(1785,1148554809748234424),(1786,572025879535558743),(1787,62129655373872),(1788,1121523865665077374),(1790,131406002446470),(1791,623994323909329235074583462020),(1792,76473745582601028884561975),(1793,1148554810352263394),(1794,1121523865061089449),(1795,5192923329041231446366365985447989),(1796,139103053717710),(1798,1153060609606721589),(1800,79168058761252),(1801,633902075796053850299794063534),(1802,1139547611097506004),(1803,13429788191944442880044),(1804,1139534415213011092),(1805,1139543212245655709),(1806,125350500278292),(1807,9408884439714383716527),(1808,454892702778163205),(1810,1148557009174143198),(1811,1153058409375260841),(1812,1022421581367271574),(1813,140754468692125),(1814,1126026365982359730),(1815,140754468577477),(1816,572024230469533743),(1817,1153058408301519029),(1818,121510263562405),(1819,71335183677961894102442152),(1820,34156250045217882449068076),(1821,9445872500154973225117),(1822,5132024103121443089840328007811204),(1823,131951059345444),(1824,1148557008704381135),(1825,34088820334630),(1826,3959873574),(1827,128106796458149),(1828,60480052543575),(1829,60480052568151),(1830,1148557008368713906),(1831,1153060609002799277),(1832,8818584118607547416748),(1833,139103322218702),(1834,54432000286740),(1836,633901773084934052332917137557),(1837,62129185644621),(1838,1148538315932745878),(1839,572019281996062807),(1840,563017029335531597),(1842,1918587496001439842308),(1843,631424986754742959875395158166),(1844,75264155684703895750516887),(1845,14315123789751604518916),(1846,636378257774015576790543966358),(1847,1148557009912447198),(1848,7342632904285098229892),(1849,37783101318056913930452998),(1850,9335174030110769291477),(1851,9408852905719624155286),(1852,77380144799411770892746909),(1853,62127776063527),(1854,1139534415213011140),(1855,307043285955912527111399260236),(1856,10256777048639016419346),(1857,999917878961578119),(1858,77682892871240829436764310),(1859,69826371084375),(1860,8302034716959037333646),(1861,572017629976780822),(1862,38386900045993434027507756),(1863,123709689569425),(1864,1148557008301703351),(1865,572013783833829431),(1866,53332622811168),(1867,1139547611097530584),(1868,309514329703929954547395837996),(1869,1121522215793647785),(1870,119311306784854),(1871,9482747966750479745108),(1872,17531416871488155367563270),(1874,1121528813937164412),(1875,136903760986196),(1876,71939646596753318401589398),(1877,1071983720276615337),(1878,17531416839961858464342022),(1879,3800470684180291043351),(1880,53332153065540),(1881,999917878961954963),(1883,7231929911395786563693),(1884,8560118009301034123397),(1885,1153060608667254963),(1886,8744747577974843482260),(1887,572024230469533775),(1888,37782363340203724858834988),(1889,69824827506767),(1891,8560329705974398263431),(1892,1918587497101152796676),(1893,1783478785128718412),(1894,62871189996858036395802760),(1895,9408965508355497320620),(1896,824256600089084054),(1897,68726725247027),(1898,8117526774614708363397),(1899,77380144799410672119685280),(1900,178674532204588),(1901,15100813340),(1902,463904850171043881),(1903,572025879736934462),(1904,15100813365),(1905,463901001410486280),(1906,28715419661567709145317420),(1907,56630687957060),(1908,4827785482278566801817606686490711),(1910,76774980796214072717869191),(1911,9445746396615621009568),(1912,9187491977934352736390),(1913,1139534415213011077),(1914,67103352950426848959185046),(1915,572013781216305193),(1916,4685981961960171429950),(1917,855785096552554662),(1918,572013783363805225),(1919,1153058409308151977),(1920,10773132750418941878293),(1921,6778798125),(1922,8117526747124300128389),(1923,572019281996030000),(1924,27447959598),(1925,572013783833829438),(1926,179771359150084),(1927,8818584112558756855958),(1928,562999436679675950),(1929,463926292661051433),(1931,161082346160172),(1932,68726725238869),(1933,1153061708313141311),(1934,8191322751510926254246),(1935,1004372540053184550),(1936,1783494178157273166),(1937,1148555358832615535),(1938,572019281593294880),(1940,34156176249234388490338350),(1941,126457663250575),(1942,55531042127892),(1943,77380661294669605875671081),(1944,572024229798355023),(1945,68725584339012),(1946,68726255476821),(1947,69825901322327),(1948,88859811120687052333850660),(1949,454917444138770437),(1950,463926292795170823),(1951,53331481591816),(1953,8523726907),(1954,1842033274382549031),(1955,855785096552529959),(1956,143617668984422448746939432964),(1957,68726725271643),(1960,855784546662424726),(1961,3320765255823988760622),(1962,1787940598146211846),(1963,117661570228375),(1964,572025879736934494),(1965,563012082741321813),(1966,1040432131183337607),(1967,62129789599789),(1969,436895898468458528),(1970,30829748429675369062522886),(1971,563017031214809165),(1972,1013431976379195575),(1973,222109872152620),(1974,4685981961960171290686),(1975,37480242601799905253621788),(1976,508967237542346769),(1977,116561924366483),(1978,15053115172981817532478),(1979,67627347927078),(1980,62128917037073),(1981,4685981953712290521136),(1982,1148550411231920273),(1983,463922444504588329),(1984,68725986926624),(1985,240189082819664412155060797484),(1986,30239724142609),(1988,56630687752199),(1989,25994192765705135744663556),(1990,7748456756011550802067),(1991,50583239294981),(1992,62127776071725),(1993,828761844017234005),(1994,414377900465774601),(1995,53330475032593),(1996,8191322758105713942663),(1997,14647097629632178044934),(1998,62128782958640),(1999,1153060608197492909),(2000,2619671861042086060036),(2001,1035923583082487951),(2002,2400521),(2004,140204712927415),(2005,140202833535100),(2006,34088081924117),(2007,9261094287949012394078),(2009,1148557008301703358),(2010,52232909922372),(2011,72846340961463739788607638),(2012,69521425837986203972141206),(2014,572025878461669447),(2015,10773389486384832880644),(2016,131406002446487),(2017,130307430326407),(2018,141304224751712),(2020,62129789337645),(2021,1139547610023633080),(2022,140754468700379),(2023,8301958159064376705164),(2024,495452588557656105),(2025,37480722248671019093557301),(2026,53330877685777),(2027,62129655382049),(2028,1153061709319626942),(2029,591805464999363113123472277638),(2030,43985162919943),(2031,8818399452329718177942),(2032,77380587498685011130130452),(2034,77077581330138582339649705),(2035,76473782543651419736080556),(2036,77379554490089513927573649),(2037,62129655382033),(2039,7305658333200229924999),(2040,1085498917339480236),(2041,10469777441),(2043,140202833051676),(2044,69277554835484),(2045,141304224555134),(2047,8892267488468502978696),(2048,382836208453361669),(2049,9445818463007429484711),(2050,4612091385279905382444),(2052,1139534415614607388),(2053,140754603188317),(2054,79169535377449),(2055,8560329705973257527431),(2056,136901480063124),(2057,76473819441645366543835308),(2058,26391030702085),(2059,140204713058533),(2060,140754468757724),(2063,139103322210430),(2064,8191178622027588354190),(2065,136901614297140),(2066,62129655373895),(2067,1040432681274671254),(2068,238716070226083844),(2069,4169419054460850004009),(2070,83021651173429),(2072,572019281391763503),(2074,77380586962747861326274601),(2075,1148557009912283342),(2076,571987392802971689),(2077,123615875099843272185790470),(2078,9298239945237286486057),(2080,1153061709319807201),(2081,1031429330310701221),(2082,633901773084934034738583503005),(2083,8117540287062857785477),(2084,8781695141208057848015),(2086,1139547610493493461),(2087,70126147164368727669645445),(2088,139104932823166),(2089,1040433780786299047),(2091,69827176570927),(2092,572007736318550042),(2093,8191286718314249896081),(2094,8301967182756507205777),(2095,9335083949870810767524),(2098,8560329707623531487365),(2099,9335178526562966872196),(2101,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200c40b841503d9 0x58440285050d66 0xd24460412b80d6 0x2054095881d1152) (w 0x341a095c06b00b6 0x9346e9430d85ba 0x3cc07c8659001e 0x205c733861b1b9a)) (q (w 0x1acc1a088031456 0x145428e8555103a 0x1414186805b0256 0x5840b188050fee) (w 0xec405806b02ba 0x16c40a403b8086 0xf341e4859e8087 0x1a32095c42d00d7))) (q (q (w 0x1acc7f2828d11a2 0x201c4d68812861b 0x2e8c44443358e2a 0x8441c885906fa) (w 0x204a010c03b1106 0x201c40588150f86 0xcd619a8808877f 0x15d423ac4250769)) (q (w 0x1dc638a8cf88aab 0x841df879f8c02 0x2abc21c87288043 0xec40847d19152) (w 0x1f4e39887408077 0xec3cf83350075 0xd3c18387f2866b 0x145429086e100de)))) (q (q (q (w 0x8943138be50fa2 0x15f479e8c2115ce 0x204c5b4880511c2 0x2dc427b82b1102a) (w 0xec01083350e2a 0xec27b8d87100e 0x205c72f8c888043 0xec01084f71026)) (q (w 0xef410a8b5080df 0xfbc56c8d731d0e 0x97c61383358c3a 0x16143608807102e) (w 0x1be01d802100de 0x1ba3cfce5f1025 0x205c3cf803b1ff6 0xef43c8479f8042))) (q (q (w 0x96c3bb8ad90cb2 0xcbc1968ead0362 0x19cc01f88cf0652 0x392453085b71d0e) (w 0x20fc42183ef0c3a 0x97c19a47d186fa 0x1b043e8881d102e 0x1bc3cf85850e12)) (q (w 0x8640a803b0042 0xb6a037c43d1415 0x1b84557433581f2 0x11bc33f479f9c96) (w 0x15f47258f0b0db6 0x1f465b28aba8db7 0x2b9c3e882b70db5 0x11c474542b7865a))))) (q (q (q (q (w 0x1b6e30e8b7f198e 0x16c633984710b61 0xade40982b715d1 0x1fce27b832d203d) (w 0x1fcc48186db1039 0xec40982b7102e 0x2f347508808856f 0xc94194879f06aa)) (q (w 0x18a4573880b03a2 0x1e7e38a8d0a8db7 0x3b8438a8ba90aa9 0xd522aac4f70f3e) (w 0x1b6c725435592ca 0x3c2c28a85548db7 0x13dc1aa88090db6 0x309c409880b0e2a))) (q (q (w 0xade15b803b0042 0x30821aacc270075 0xd5440988170c3a 0x237c5ea42b7856e) (w 0x331a2aac71509ee 0xcb46a988cf0b62 0x17d456c45b18c3a 0x3ab43bb825b0f22)) (q (w 0x29842db803f0362 0x1874743837d07de 0x19cc467832f0652 0x205c30e85b11c92) (w 0x840e8803b0aaa 0x3be20d8c355056e 0x205c613832d0c3a 0x16c40d3880a8b63)))) (q (q (q (w 0x6c401d85551012 0x8640a82b70042 0x6c62e18a350b89 0x8215bcf030f29) (w 0x327c15e45b180b6 0x2cc415645f592d6 0xba459c46db8daa 0x1c5427b868f0562)) (q (w 0x2da23cfc5b10076 0x40323f9c03b0e2a 0x14541ba83510f6a 0x1a0c0da85cb08d2) (w 0x71431b84f70d02 0x238401088070da6 0x202c01d84f70e2a 0xed20dac79f0fe6))) (q (q (w 0x406435a8607180a 0x3c47086d30dae 0x337c442479f8e2a 0x34c06d879e8fe7) (w 0x16c427b8021036a 0x1a0c58d41b58076 0x8f23cfc6d317d6 0x2c3c71f81e100b2)) (q (w 0x15ac2b68b9502e2 0x204c40b825f0f3e 0x16c427b868f100e 0x7a11ec1b50076) (w 0x68481d805f02f6 0x3343aa83ad0e56 0x46c0919059078e 0xd3c18b8307024a)))))) (q (q (q (q (q (w 0x7e12f832d16a6 0xf1c2f48b090ea9 0x46c09186d520b2 0x5dc1048307024a) (w 0xb6c19281ff069e 0x202c14581c901f2 0x97c1f78037003e 0x204c40b800f100a)) (q (w 0x7e34785e7100e 0x34c06d80d9184e 0x840da823d0176 0x33601d85b109ee) (w 0x1a2c36d83d30da9 0x13dc57c8caf0d06 0xec2d881b5019a 0x36c06c801e8247))) (q (q (w 0x8461381230176 0x334072803b09ee 0xcd200fc1b50b62 0x81447040cd8392) (w 0x6d638a8aaa8247 0x6d43408b2316d5 0x393c09189fd0baa 0xec010871509ee)) (q (w 0x13dc3cf4123803e 0x57420541b59026 0x14841da8153076e 0x14c027838d0a2a) (w 0x1ad45908d5b121a 0x3c0e086d30d46 0xcb40da80d301b6 0x201400f84f70042)))) (q (q (q (w 0xec40b83ef16e2 0x6d61aa81230b62 0x296c3dc80d319b9 0x840da880b0f76) (w 0x27a0dac01f0b62 0x1b540f483cd07b2 0x7a60bb88cd0db6 0xab211ec32d0be9)) (q (w 0x8f413e867b0752 0x1e2c3bb8da90ca2 0x1e6440283070f02 0x27d410687f702d6) (w 0x842d487bd069e 0x205c1f7881303a2 0x7c1aa832d0246 0x10421d4c03b0b62))) (q (q (w 0x2c246d4865517e6 0x7a446681e6878f 0x1b542f483c70c36 0x49407641e782ee) (w 0x1df2076cb090cb6 0x8f400780eb1566 0x16a413e828f057a 0x2c247e1832d16a6)) (q (w 0x1a2c2348b430bd2 0x16c401d84f70042 0x7a61aa801f03a2 0x79c36a8cab0fed) (w 0x840f481eb02ee 0x205c1f7881309ee 0x7c1aa832d0246 0xea40ae803b0b62))))) (q (q (q (q (w 0x9f40f182ac83cf 0x67c0dd896b1226 0x7c2d8802103ce 0x19445e441e386aa) (w 0x1ddc6d4835d047a 0x1d043c0878b0e62 0x1ef41a78307041a 0x79e1f7832d16a6)) (q (w 0x1b5479486a303f9 0x46c18385e920b2 0x46e19680ed024a 0x10841da843d0ebd) (w 0x9344cd856b084e 0x1fdc03280850236 0xfbc01b81e702be 0x204c40b800f100a))) (q (q (w 0x78c06980db01b2 0xec27b80210b52 0x48c00f81d10b62 0x16c208dc1b506aa) (w 0x48e08d801f125a 0x202c00780f90f75 0x46c09180d301b6 0x7e00f85b10042)) (q (w 0x46e0df82dd1df5 0x1a143458d210da9 0x1b542ce82ac8247 0x68402f87d2836b) (w 0xaa20f1c1db03c2 0x1692091cb950246 0x1b242d241e786da 0x7a61928dc30e46)))) (q (q (q (w 0x1a3c15882e90245 0x7c01d85b109ee 0x79e0cb81e68247 0x7ae419828b0fe5) (w 0x3a1aacf5d001d 0xcdc66f8a3f17c2 0x7ac14582070d6e 0x8400f85811066)) (q (w 0x1c9c050835483d7 0x16a411281b70eee 0x166459a43559016 0x81c35b86d50bd2) (w 0x17c02e819f06aa 0x97c14581e103b6 0x842c088171016 0x7ac0b884f71b0e))) (q (q (w 0x16c400f8193032e 0x1a3c0918b9503d7 0x3b2091c03b0b62 0x78c1a781711a26) (w 0x205c01b825f07de 0x2d4c403800f100a 0xba46c38c27065a 0x7c27b868f0562)) (q (w 0x48c06c80db01a6 0xb6a076c03b0b62 0x72407c874503d2 0x202c0f5800f0516) (w 0x36c06985810d1e 0x48c0768d87184e 0x7c27b80210b62 0x8fc0f940ed8076))))))) (q (q (q (q (q (q (w 0x81c55e88cd0247 0xa3c146800f13fa 0x13dc36e81b483c7 0x6343b981e30076) (w 0x17448328ae10b62 0x8400f858101da 0x11c46de8e8c836b 0x8f40d98a230582)) (q (w 0xc5c18387810eee 0x2074402832d1612 0x16a401b81d1102e 0x69c405877306a2) (w 0x6d406980d9001e 0x2b848328555061a 0x6342d085e90ee6 0x3b42d885d10b02))) (q (q (w 0x7e010801f0076 0x2062010c51d0ec1 0x1cbc3c6403b803e 0x14144ae40ed84ca) (w 0x164c2f483510d9e 0x204c2be81791762 0x205a0d9c807102a 0x1c4440e81b58042)) (q (w 0x7c0f1c8190e0a 0x202440888150366 0x125c7038cf88367 0x7a600f87151032) (w 0x7a42f0904d1031 0x259a0f4c1b3003e 0x7a44278fcb1c02 0x2a7a0d9c01f0366)))) (q (q (q (w 0x26144b3880b0516 0x204440989530a3a 0x6cc14c88070076 0x6cc4ec83be83d3) (w 0x7a60f4803b0bc2 0x7c0f481e31021 0x7a62038c1683c7 0x1fb20f1c1e31029)) (q (w 0x6cc01d84971cb2 0x397c45241b383c6 0x1c244478897113a 0x78c0d987130e2a) (w 0x147427141b3803e 0x7ae0b0855c83c7 0x16a11ec51d1b6d 0xa6402d423f96e2))) (q (q (w 0x1c440f1880484cb 0x1c440d9805b16e2 0x1c444a9803b1022 0x2e0459641e38076) (w 0x7aa174c41504be 0x207440284150536 0xec02d8b71102e 0x7ae40881b303c6)) (q (w 0x205c11ec23d1009 0x78c11f81eb0537 0x1b6a0f5c8110366 0x1a0c3458d2707a6) (w 0x341c34a8b7908d6 0x207211fc50501b2 0x6cc02d823f0536 0x7ac0f188110e0a))))) (q (q (q (q (w 0x396402d41e38076 0x6cc38984971096 0x191a0d9c03b03c6 0x9142e081e387f6) (w 0x1c043418ccb091e 0xd6462f41eb8dfe 0xc3625a85088537 0x175c1708e850d35)) (q (w 0xea612f865486ab 0x33d21dfc5d31901 0x125469e43c782f2 0x11c606d8acc8823) (w 0x166410f865d0c29 0x276450c8c4904f2 0x10ec248848689c7 0xc9428a86e88aab))) (q (q (w 0x2bea2cec2d91dea 0x10bc24745b18c6a 0x185621d849e8beb 0x76a323c71111dd) (w 0x6847a44651802a 0x1b3e1e185fa8cbb 0x18d42408a810721 0x1b6e2e285c705ae)) (q (w 0x72a36ec1ad15a9 0x1c8e2e285c300aa 0x20323a2c70918d1 0x1ad445b475f803e) (w 0xd1612383448f1b 0x2ef23ccc05505b5 0xfec336479f86b2 0x4d4014807e8f7b)))) (q (q (q (w 0x414c2e5407f826e 0x1a1c2e547d38b02 0x1fce34384868fdb 0x34aa419c3f10769) (w 0x188c37448398a66 0x13c4037483b8a3e 0x20fe1c485c280df 0xc24746484f8c7e)) (q (w 0x14d47d948898632 0x1b54359871e911f 0x173c2e148b78dae 0x1545c148d18b02) (w 0x2dcc24448d9863e 0x76a46fc6830d46 0x130c1d648ef8422 0x241606c89049207))) (q (q (w 0x110c14980f70171 0x249e34584868173 0x214a496c7171a6d 0x1f7c2ff493b8832) (w 0x173c2d145ff8f16 0x1e741238ea892a7 0x3cb23cec201038a 0x2d8a4b2c3c70cf2)) (q (w 0x1454666499b8a8a 0x26762db861b0e02 0x274a4d6c60119a5 0xc0429249d38782) (w 0x38924facf350603 0xacc4784a098a6a 0x32441bc839c9417 0x289630685a4941f)))))) (q (q (q (q (q (w 0x9fc06080c91f15 0xff42008dec945f 0x3047cd4a3382b2 0x6bc1c085b6946b) (w 0x292e21a84509477 0x2fca534c3f10725 0x17c445d4a9f8662 0x130c6314aab86a6)) (q (w 0x2ba629a8a509567 0x29c42e28d3d150d 0x13dc6454afb8b9e 0x2ca627485729637) (w 0x13e44824b318a5a 0x2cd67778390920b 0x2b2a58dc4911635 0x1c144dc4b3781fa))) (q (q (w 0x2d8e12d8fc89673 0x2aaa5b2c70516b9 0x9143244aab89b2 0x119a122c5c70b86) (w 0x133c2ac4b698926 0x2dce03a813096d7 0x32925c0c70d1a9d 0x2a242d24b9b892e)) (q (w 0x38c43aa4a899d7a 0x137c265830f0642 0x10dc7a584729743 0x105428b8558975b) (w 0x2f562968d3e9793 0xe2434684bb0769 0x65c5ca4be18b02 0x10fc17f4be59b42)))) (q (q (q (w 0x1ae43e34beb9b82 0x2fce218844e8f8f 0x30167ce862318dd 0x40c43c44c219e42) (w 0x2b640db4c279ed6 0x84410a81e103b6 0x21244c841b783f6 0x6dc48682150d56)) (q (w 0x2e641d58bc7184e 0x10246b941b78efa 0x136c3d881fb8c46 0x6de61081b70992) (w 0x2e821d5c675052d 0x17ac35289d51d7e 0xeae1d586c68993 0x16ce2be85b3175d))) (q (q (w 0x1df66998e4708cd 0x1d52424c4cf114d 0xc3c19084cb09be 0xc861c485b0861f) (w 0x80410b821f1c25 0x16c60d489b48997 0x2525ccc033208d 0x167a1fbc09f07ee)) (q (w 0x2ebe2ec8ba18c06 0x3792610c25f03b5 0x10ec5b44c2784be 0xcc0178b68986b) (w 0xffc2434b698876 0xffc2464c5f8b86 0xe2453b4c6387f6 0x31a627a8ed694ef))))) (q (q (q (q (w 0x15ba63fc52d1b05 0x254a644c41f0e2e 0x15044a449538b02 0x324627884649917) (w 0x23423bdc36d0ef5 0x2eea4d5c5811356 0x2fb42af4bbb8e1e 0x30f43c44c93899e)) (q (w 0x186c6914c9f9452 0xc2418c8ec0994b 0x32ae12f8ca70c46 0x3aa25b2c34116c9) (w 0x1e76240879d150e 0x3725c7cb8f18d9 0x1741c34c6d8012 0x32be20a8a07165a))) (q (q (w 0x2c6a666c95511c1 0x15ca58dc7131de6 0x82c5d84cf98a6e 0x33f2105c5ef15b2) (w 0x2afc0594d09871e 0x342e05b82fe957f 0x196a689c2850cb9 0x15459a425984b2)) (q (w 0x173c2c088d10b8a 0x171402a89de91a3 0x2a1c3914b358b86 0x349608581309a43) (w 0x34ae4a486030d59 0x353e64b8d6f0725 0xe426adc0fd091d 0x23126c1c31f11b2)))) (q (q (q (w 0xfd41f88d8991a6 0x124c21d84869b43 0x314c1d985091b53 0x3db26dbc3cb085a) (w 0x197c3694dbd8c3a 0xb442474dbf8daa 0x14d43a24dc38d16 0x18e42a28b9e8e8b)) (q (w 0x289e1a98a26973f 0x1b9a190c5cd0641 0xf9c1ce49a99352 0x374e28f84070dc6) (w 0xe741d2803d070d 0x2cde0b38b369bc7 0x37ee28f84070ab1 0x38062c085d11d8d))) (q (q (w 0xb5a703c38f0915 0x34ba705c29301ee 0x381a4bbcd4312ee 0x13d41da4e0f81f6) (w 0x4460888b4c9c27 0x31b264fcc9f0ab5 0x13c40994c6d801a 0x388e106834e8267)) (q (w 0x44e14981131699 0x355a5a6c0850135 0xdb45e74e478d72 0x31d63838c749c93) (w 0x124c68289771881 0x5b42b84e578876 0x356607d8d588ae3 0x3e5a72cc4e91c25)))))))) (q (q (q (q (q (q (q (w 0xbec11d4e63865a 0x3a1674e84648477 0x2b82743c2470c91 0xdba570c5810ba2) (w 0x2702750c02d07aa 0x1d524e0c3590bd6 0xfe46284ea38812 0xb3439b4c518722)) (q (w 0xb6a39bc28b0552 0x7145478ead848e 0x16046fe85c6951f 0xaa26fec443001a) (w 0xc0a75ac28b0592 0x110c21f86830b02 0x3ad46fe85c48607 0xc0e2c080b50606))) (q (q (w 0xb6c1fd80f70721 0xbf400685c70b8a 0x160414583030d1a 0x22c41528de69bfb) (w 0x37f439b80d30162 0xc0c34682ff05fa 0x379a181c28b0b02 0x81c0c982ad01a6)) (q (w 0xc0c1458581038a 0x16843028e868e6f 0x1a3410382a50dee 0x2d454782db05ae) (w 0xfec181828b0162 0x160439b85c50b8e 0x1cde0c982ac816b 0x1cdc10380f3151d)))) (q (q (q (w 0x2d61458303016a 0xc0e0cb8de70559 0x404c6df8d110b3d 0xe3454786490c02) (w 0x7242e385c500a6 0x3c2c08dd90516 0x2fc4344d11816a 0x203c40c8df510d3)) (q (w 0x21d405f88a49beb 0x34426facdf510fe 0x344614585810606 0x3a6facdf51036) (w 0x16042e281c90606 0x1fd26fec0b50516 0x1acc320893d016e 0x16046ec8d111c9a))) (q (q (w 0x16823facdfd0516 0xec430b89971bae 0x16044f0868d088e 0x18cc3fa80b50516) (w 0x379c39b47f59bfa 0x344614585810326 0x167c32f86610add 0x12dc25883b106de)) (q (w 0x37d417e868d088e 0x2a1c16f82db0936 0x7242e38a8100a6 0x186c05a828b0b02) (w 0x81c05a800f1bfa 0x16041818d110fea 0x3d5c2e343038516 0xc0c0e28643151e))))) (q (q (q (q (w 0xc0e6fe828b0b02 0x10f44a48ba10769 0x14c16d82fd0d1a 0x81c14585c10722) (w 0xc0c2c08c0b199e 0x65c00744b78c6a 0x3a3fac1c90cc3 0x7243fa8a819462)) (q (w 0x2d425b85c70feb 0x2a0225bc3030b02 0x1712540c00f032e 0xc0c05a85810fea) (w 0x1cdc22d85a28feb 0x1bdc49e868d0326 0x14c54782db150e 0x160454081c90b8e))) (q (q (w 0x1fd418180b50516 0x403a181c7f5096e 0x2f64156445b871e 0x168a25bc00f0062) (w 0x2d414584b70cc2 0x2d62c0830308b6 0x1844306893d0d7d 0x1692181c3b105fa)) (q (w 0xa9405c44b7a086 0x2d42e688168cc3 0x9d622082748feb 0x65c1da836b1449) (w 0x97c3df81b6944b 0x1c39587311832 0x17c02e89a7103a 0xe742048415100e)))) (q (q (q (w 0x12dc05083510742 0xed416d8e4d0c1a 0x289400780f70886 0x1744145858104ea) (w 0xe3c05a85bd06ea 0xd2003c7f50712 0xc6c3a341b781aa 0x65c156881b096f)) (q (w 0xa2c16d80f7001e 0x1c1c780b50b7a 0x1efc30881fe8f7f 0x65c1b585a4951f) (w 0xa2c1658d849743 0x1a3417e86bf1c16 0x2a3c5d0800f0886 0x2d42de828b0b02))) (q (q (w 0x1efc00383b1071e 0x382c5938e708f7f 0x2a3e05a85bd0516 0x65c2d280310559) (w 0x1692018c28b0b02 0xdbc2218be10cc2 0xa2c2c08031001e 0xc63df8a8f071e)) (q (w 0x206c3a384dd0d8d 0xed4220868d0d46 0xc42f48599055a 0x2d414585810f7e) (w 0x20340038389071e 0xc6063880e800f 0x20642ccc0bf101d 0x1c05a85cf0cc3)))))) (q (q (q (q (q (w 0x14c47444007901a 0x14c4cc47bf821a 0x65c0c981ff05b6 0x1b7c6428a8f8516) (w 0x2d42de828b003e 0x2d42e78819000e 0xf5c1da4ba1901e 0x39240f384b3190b)) (q (w 0xc0c54785a48967 0x370416d8be106ce 0x1a34259800f01ee 0xe3c1c4843b12be) (w 0x16042de80071742 0x1afa003c0b50516 0xd9c23485010a92 0xed2181c4bb0876))) (q (q (w 0x123c25d83030a8e 0x1c07b8dc117d6 0x1604145843b0d1a 0x12ce0cb82ac8607) (w 0xb6c1ff86f51d0d 0x3fc0e4848f0b96 0x12ce06d84b28b7b 0x12cc00780d30605)) (q (w 0x160421d868d0b7a 0x1c05a85cd0516 0x1f4c0e28eac8607 0x12ce003828b040e) (w 0x34c1458beb0e6e 0x19222dec0f30b02 0x337237ac6bf0766 0x173c2de84b317ca)))) (q (q (q (w 0x140436a47d3816a 0x201c4f18816951f 0xd402c82db033e 0x79c2e8819707b2) (w 0x16f414580cd001e 0x2d41b385810b9a 0x2e860c98dca806b 0x2f86324893d0199)) (q (w 0x173414581c90b96 0x8141d78007016a 0x16041b38ba10fa6 0x201c1d488168fa7) (w 0xd416685cb0c36 0x79c56685e903fe 0x174414587d3001e 0x16f400380b50b9a))) (q (q (w 0xd62c083671742 0x79e145820517c1 0x172c0f380f90965 0xd406d800f0392) (w 0x16f400380b50b9a 0x16041b38ba1075e 0x79e49e8e86806b 0xea631f87c70769)) (q (w 0x206c57e83250199 0x2064407881d003e 0x186c18180b50b9e 0x1c0e485cb0752) (w 0xd62c0828b006a 0xd400780db17c9 0xd62de80b50b9e 0x1afa181c0ff158d))))) (q (q (q (q (w 0x127c17f84bb1cee 0x110c53d80b90d1a 0x3cc05f828b101e 0x1c05a85cf0b02) (w 0x3f433040b9806a 0xab217fc0b50b9e 0x79c16d43a98516 0x1640cf80570b96)) (q (w 0x64c0f081db001e 0xa2c2c08171032e 0xea400380b50b9a 0x1fd412f80b905fe) (w 0x1bf429a872080af 0xb6c2dd81c90672 0xa2c259893d0d76 0x2d42e685d10b9e))) (q (q (w 0x79e2e888068173 0xd44068057016a 0x19542048e7280af 0x7242e5861b1ae6) (w 0x206c18d8747006e 0xbfe406825f0176 0x1a345d0842f1441 0x2e431f86f7076a)) (q (w 0xc9457e88431cba 0x7242e582db0c36 0x20dc18d881f138e 0xbfc41a8841017e) (w 0xd4003828b0b02 0x2ec05a85d10fea 0x3fc25b40b980ae 0x203405f880f1036)))) (q (q (q (w 0x206401a80570172 0x203202bc0b50b9e 0xd407e80318062 0x38bc5d040b980ae) (w 0x158429984b3076a 0x1a34247849f0d6e 0xc413a844314f6 0x173c00380350172)) (q (w 0x16041458057016a 0x172c74382da85ff 0x9d4512800f0392 0x1c01a80b90062) (w 0xa2c02b80b50b9a 0x1b5219cc2ff0b02 0x7fa1d4c6d10ace 0x16ec16d83a90c1e))) (q (q (w 0x123424786830516 0x2e401883390a66 0x2d4003803500ae 0x263c40081de8967) (w 0x2242108098896f 0x12ec25b88068977 0xab413b80290046 0x3c1d481970c1e)) (q (w 0x172c0cf81c50392 0x123c24686830966 0xd405c80310a66 0x2d42e685d1000e) (w 0xbfc2c0828b00ae 0x271c15640298672 0x1b4c007850b032e 0x2d1463185cb0392))))))) (q (q (q (q (q (q (w 0xebc014871f093e 0x2e401882750672 0x17342e78007006a 0x16041458057016a) (w 0x1be416d402985fe 0x289400781c90b96 0x2e401882750a8a 0xa2c02b8007006a)) (q (w 0xce601482ff0b02 0x24f451280df0e6d 0x223c720870912b2 0x1acc19c848d093e) (w 0xc413a82ff0052 0x1c01a80570172 0x160414580b50b9e 0xa617582d8800f))) (q (q (w 0x15ac6c283410709 0xa201ac4f507b6 0x127421d848f0df2 0x7242e58a71006a) (w 0x1c2c085a51b3e 0x1bdc16d40299b72 0x252401440358d1a 0xa600780f9076a)) (q (w 0x127c175894d1ced 0x1c07c80290936 0x3c0e48a711b72 0xa4417582d28053) (w 0xa43088207127a 0x36e453885cb0c82 0xed40e480070b02 0x5f41034029801e)))) (q (q (q (w 0x17443cb8e1f0312 0x15c17588fa80af 0x14c003849b1292 0x29fa05ac1c9071e) (w 0x33b401a86850586 0x1c342e78c9b088e 0x7242c080b5092e 0x3c0148053071e)) (q (w 0x254c68f8cda816b 0x126403d89490173 0xe3c00380b5093a 0xa6007802900a6) (w 0x2d602981c911f5 0x1c05a80b905d5 0x1ff420a8ac4816b 0x25e44268831108e))) (q (q (w 0x34f43828e370132 0x16041758d3b0b9e 0xf4c1e48351000e 0x72405a88fb07aa) (w 0x14c0248029076a 0x15a014c00f009e 0x6247f2404f9292 0xd41e982910b42)) (q (w 0x3aac2e8858100ae 0x14c014804f088e 0x3c1da81c9071e 0xd61ac89c28053) (w 0x13e1d783b10a99 0x18043568e351359 0x2d633b896a80af 0x3a05cc5cf1355))))) (q (q (q (q (w 0xabc0cb82a9051e 0x2b946c588ea81bf 0xb0e0b68d1482fb 0x3a542ad8e990ab9) (w 0xaf43e782be85ff 0xe1620783008673 0x1cc44ea83571795 0x18a4545878913a6)) (q (w 0x1aa42d582ba86af 0x14841ab846f050a 0xdf445a8b530fa2 0x10dc1ab43a99f12) (w 0xcc4370841d1152 0xcc61be8f890752 0xf8c2fd835d0739 0x37821abc7ad07de))) (q (q (w 0xd764e989d5077a 0xd5c1f18fdd0e55 0x11cc21b84390eaa 0x3a343ef8c6f08f2) (w 0xd5e3c4878b0f0a 0x4421d4c5371ed1 0x5ac82e4111852a 0xfbe3898596852b)) (q (w 0x368220ec44117a9 0x141c309446f8a8a 0x12ce3838aee8937 0x28ca25dc70509c5) (w 0x35c3bd44e38a96 0x15361c48c5e8a0f 0x2b2a2b3c5451b11 0x160457d459782ce)))) (q (q (q (w 0x16ae1ac8c328b4b 0x1ab22ddc1d11275 0x8e439145bd8bd2 0x2a922e8c66b0b8a) (w 0x2c02309c70f0d72 0x8e42e24661927a 0x36aa354c68113c2 0x1b862c08773031a)) (q (w 0x1fa41d685211351 0x10347b140e381c6 0x1f430583da8def 0x1dee2f580348df3) (w 0x1e5e005800d00d1 0xaf23e3c6a5149d 0x2e02178c2f105de 0x3b023e7c4f9092e))) (q (q (w 0x14d469f47d18612 0x3460688d628fa7 0x65c0c68de90ba1 0x17343568cd30b02) (w 0x1fd62ec8d488ba3 0x35c23fec15f1a69 0x32ac3e3480185c6 0x31c00f886c903f)) (q (w 0x13fc0b48cf89063 0x35fa41ac4950e26 0x20de34183af1abe 0x31ba420c3e51f79) (w 0x81a1f1c3e307c2 0x3fc16d43238646 0x1a2414883229087 0x8b411a85b68647)))))) (q (q (q (q (q (w 0x21362988b28908f 0x15da49dc46f0aed 0x2d1a1e5c5730796 0xe4412245778c3a) (w 0x231e0d488c692b3 0x12f608684ed0979 0x37fa276c1bf0db5 0x91463283af0012)) (q (w 0x40ac35846db8b02 0x1c2c3198abe9357 0x1ae42a186fe9443 0x28ce16f869e944b) (w 0x114421984351089 0xf9c1d14a4f88aa 0x2a9614582d694ff 0x2caa55fc50517c5))) (q (q (w 0xd6422a8f2d078a 0x3a02565c79f158b 0x10d41d68daf0eae 0x1862566c67d0866) (w 0x1f72110c22107b2 0x3d143f443d98a3a 0x15642d686588fbb 0xe561ca84728b5b)) (q (w 0x11ce2f58ab31681 0x2ace2fb84d90d8d 0x11aa11dc23b026d 0x2b3c6734aef86d2) (w 0x1a9e13886a6959f 0x156a57dcec10d8d 0x1a4c2dc4b298a2a 0x10d402e8e648b73)))) (q (q (q (w 0xebc1d9850896a7 0x2e062ec8c808a13 0x36e25e5c67b16e9 0x157a1aac3550902) (w 0x145c2ad4bd5880e 0xeb42fd8f1897c3 0x1d451c4be58fbe 0x2fae02289989473)) (q (w 0x272e10389e11395 0x170624785c10e05 0x88a619c6b30e41 0x58c2894c5f9d42) (w 0x89c11585b68a27 0x1b1a423c847069e 0x31962698559077a 0x16d2640c78b17c9))) (q (q (w 0x10bc33c82bf18b6 0xcac3974cab8cfa 0x5c00e81e099bb 0x9662f98258802f) (w 0x281c79683750be9 0x22e645c86e48beb 0x6a45d18c250581 0x13e42b84c25865a)) (q (w 0x103c2f88fd68ae3 0x33e61d98e4699cf 0x3caa479ce5311e5 0x1a3c7424d1187fa) (w 0x25c629c89709a2b 0x27ca68fcddd10f5 0x2d437249f38782 0x333a05ac32d0352))))) (q (q (q (q (w 0x2cc26b1c5810b9a 0x1ae437f4b318922 0x2b046d182ae9b0b 0x7c05f886a855f) (w 0x254638a89509b13 0x88a278c4f11499 0x33bc6d74a4d82e2 0x181c1ed4d8b9182)) (q (w 0x2a6c32c43db8852 0x381c0074a9b873a 0x2aa655488089b43 0x33e2689c2871a25) (w 0x133c2284da38a7e 0x36be31980b89b57 0x12f262ac51d18a9 0x273c11b44bd8a62))) (q (q (w 0x7c063886e846f 0x1e863d087029b83 0x356a6e5c3e10abd 0x14d43304dd78a8e) (w 0x37761eb86188cc3 0x378643f80bf10e9 0x21da30cc2010c31 0x20c443d486990d2)) (q (w 0x21e66c488789063 0xf4c4a982a50275 0x36266b2861707ae 0x247a6fac29905c9) (w 0x2cd4337405780ae 0x16840cb8db29bfb 0xebc4cb861706de 0x170c10081c70722)))) (q (q (q (w 0x71e2c087230b8a 0x15a703c05302b1 0xc8c27646478c8e 0x16042e78c0b05c2) (w 0x13b600389888647 0xf5c66d4e359036 0x160482786ef06da 0x28fc00786ef8b9e)) (q (w 0x39a403d4e378b02 0x150c34a8d8480f7 0x36ca6c2c34111f6 0x1a5437f4e478c2e) (w 0x1a2c23e847b05aa 0x387c4e589e1127a 0x170223dc5cf0b02 0x4fc24c8d850882))) (q (q (w 0xd042a1809f0d72 0x100409583b50c92 0x173c2c080b30a9e 0x4fe1fa842c8257) (w 0x2cc09f812b0131 0x4ae2a785cf0b02 0x1e724e5ce1f1395 0x3a6c6dc807b06aa)) (q (w 0x173c2c082e1037e 0x1e7665c879c86ab 0x1b24681847d204d 0x2f642d08a1f1b0b) (w 0x2a8424c845b19da 0x1c71e800b0a9e 0x16042e78e3506aa 0x336c3078d849b73))))))))) (q (q (q (q (q (q (q (q (w 0xebc1ff8dc31b72 0x12643ce85c7048a 0x2cc2a78aa119da 0xd5471a85cf0b02) (w 0xad420a86568f3b 0x94576812b8256 0x336c4a985e91b3e 0x1c71e80b30c36)) (q (w 0x16042e78e3506aa 0x17a413b812a856b 0x9c01685a1143e 0x38f422182b517b2) (w 0xebc63183ff091e 0x171c12281c5059a 0xd5471a80b30c36 0x160422d879d000e))) (q (q (w 0x12d42c4412b8b9e 0x279c34a847f02b6 0x18341da8275058e 0x3a1c10082491b66) (w 0x4ac1c48cb9150e 0x38d42e785810166 0x4ae3ce800706aa 0x23e423d860f1891)) (q (w 0x38d42e780310256 0x9de1668c628257 0x4ae405812b102d 0x1b3451f904f001d) (w 0x19241008db30d92 0x26e422d843b0a9a 0x173c00383550926 0x16c40742b58b02)))) (q (q (q (w 0x15360038e35058f 0x4ac2a68b390569 0x38d42e785810166 0x1c44323412b9016) (w 0x4ae4058e350256 0x2f6414984431a05 0xad62e7858108b6 0x2dea191c3231d35)) (q (w 0x244ac454d8a86 0x265c10f8199075e 0x173c2c08cdb12a6 0x191e24a88108b13) (w 0x206c2c0845b1391 0x1c4c3c646578b9e 0x18341da88110d93 0x195e32b838919b6))) (q (q (w 0x2a8437882cd0919 0x170c2e3847b1a76 0x2a8223dc5810b9e 0x11ec122864704ee) (w 0x87c32b85c70b86 0x173c2c08cdb12a6 0x9d463f871c84ef 0x195e1b583b488f7)) (q (w 0x36cc1018fc50d7d 0xdbc22183d30d1a 0x11ec4a48657001e 0x116c69d8aa1058a) (w 0x171407e8277000e 0x173c2e183891936 0x2a1a23dc6470b02 0xad41008b450dda))))) (q (q (q (q (w 0x173c2c085a11b66 0xed215acd3b000e 0x318c15a83d313ce 0x9dc07e847b0c8e) (w 0x56a13bc80b0256 0x100471b868d016e 0x338c16282c907fe 0x2a1c2d286490dea)) (q (w 0x391c05bc2010406 0x173c55085810e26 0x1c7215acd3b000e 0xad2164c87700b6) (w 0x2dc6d942b587a6 0x16041648713056a 0x1c2e78aa11a76 0x29c205bcd3b14ae))) (q (q (w 0x2a8405b82cd1f82 0x111c4e58588816f 0x16044cb86ef0762 0x87c0cc800b0b9e) (w 0xad64a9800719b6 0xb2602d871310ed 0x38dc223800b1bfd 0x391c10186bf0d1a)) (q (w 0xb141c883af0766 0x17142e18c9b0392 0x2a8416482b5016e 0x1c2e785811a76) (w 0x33b42b68158816f 0xad616282d1059e 0x80c22386bf0d1a 0xfe41b78e470016)))) (q (q (q (w 0x16241d783b307fa 0x170c00384971de2 0x16042e785c50392 0x340c10186be8593) (w 0xebc1d984591c8e 0x173c2c08a490b12 0x1c7446582c50932 0x2dc2c285a90592)) (q (w 0x17140e485c3000e 0x3bc2162c5810b9e 0xad468142c987f6 0x80c00586f5088e) (w 0xffc2008e471bfe 0x9140e283af0766 0x1c2e785810b8e 0xf4c72342b5892e))) (q (q (w 0xad454382011b66 0x1c2e785810b12 0xad605b82c51022 0x246ff83b10051) (w 0x326c4be82c9001a 0xa624b85cf0b02 0x20440148ce31391 0x206c13b80b7056a)) (q (w 0x9dc163880b0256 0x3852014c80b000e 0x18045e0891f10a2 0x38d42e785810e22) (w 0x1af42588d02816f 0x202c05b80288257 0xa419183548053 0x120403d40299016)))))) (q (q (q (q (q (w 0xb4c03dc6890fae 0x6fc1708e6d0de6 0x2de2eb8e271c0a 0xb84169807b05b1) (w 0x1ee2eb8e05037e 0x3a1c1ff81bf1e39 0x2dc03d8247150e 0xb1c38e427785c2)) (q (w 0x117c10b8fe6856b 0x1c7415a8913054e 0x85c0ff42c58932 0x2a1c3eb8689054e) (w 0xb8403d80b7048e 0x1c4c4bd42178bae 0x85c153c5d71c4e 0x381471382e1058a))) (q (q (w 0x1a243408e87075e 0x1ec1238a870fae 0x9dc2eb8029016e 0x3ae45f581f6842f) (w 0x1a246cb81bf042e 0x1ec1238a870fae 0x2de17085d7016e 0x8c15482a70569)) (q (w 0x389c07981f51ce2 0xb84702807b0902 0x3aa446683410bae 0x6fc03d80b71272) (w 0x3a03dc5d705c2 0x202a036cf0500da 0x248c254407b80f6 0x30f427340b785c6)))) (q (q (q (w 0x3cb421a873083eb 0x4fe1e7813e842f 0x9de31f83890acd 0xa2c8088cff12bd) (w 0xa9e4c4880b05be 0x1e2a15ac4451011 0x2ec4e042c58632 0x203418a8967056a)) (q (w 0xa4409880b054e 0x20e45aa8578854f 0x5e427f8e3f02da 0x204c40284950d92) (w 0xa44048031100e 0xa9c40d871300f6 0x208c06388248593 0xb7c6519045059b))) (q (q (w 0x202c03d80290592 0xb26153881b0e26 0x25bc16f8ca30061 0xa9c40d880b0592) (w 0x6cc58d880e8593 0xa4153881b0592 0x33fc00742a780f6 0xa2c16f8a111246)) (q (w 0xa9e15388168593 0x3414167cba71b41 0x2a72168c5051b6a 0xc8e5d382cf0526) (w 0x203c18a805b1035 0xd5640582df1012 0x20341c8c5051881 0x2f406083b1900a))))) (q (q (q (q (w 0x3241d840bd8176 0xd3a1d8c0bb0186 0x17a4624881d1ed6 0x1cc40468311117a) (w 0xec405e825f02f2 0x2032046c3151036 0xf3e1a88c3506b2 0x97c0bc805d03c1)) (q (w 0xd5404684479026 0xa440982df1012 0x1ec4058807102e 0x31240fe881c88b3) (w 0x2f439883490d62 0x205c18a881b0762 0x116416f880906aa 0x204a05ec6731016))) (q (q (w 0x2f42c941fd879e 0x2ec0bc81fd088e 0x201c40b80291026 0xb7c404835500f6) (w 0x151c24740bd9016 0x7f42ca43b18712 0xd5405d80bd0bd2 0x201c014881302f2)) (q (w 0x202c16f880900f6 0x204c4b2880c817b 0x3a7421d82d083fb 0x7f4168c46d0d1e) (w 0xc5440d80bd12ba 0x202403d8029100e 0x2f61aa880b05be 0x25320fec07b100d)))) (q (q (q (w 0xb3e167800f0392 0x23214dc29b1025 0xd64506408d80ba 0x201405d895f101a) (w 0x3f41648445158e 0x7821aac28b1026 0x97c0bc8965011a 0x34146968dc6811b)) (q (w 0x206c046880d0876 0xd5440481fd062a 0x205c05e80291026 0x23640580fd13ce) (w 0xb3e16784430645 0xc8e27084bf0b55 0x1fdc40689650176 0x2347f9816305a2))) (q (q (w 0xc5440d869f059e 0xd54404881302f2 0x409c10081fd0052 0x23605e880b01fa) (w 0x2ec3c38323131d 0x5e412f896503c2 0x8040468ea71012 0xd5440980fd204e)) (q (w 0x2f440b880b0052 0x203a046c1fd08da 0x2344bc880d0366 0x206a0fec02900f6) (w 0x204c45f82cf8062 0x205c04681fd0892 0x7f603d88070052 0x3fca168cf251039))))))) (q (q (q (q (q (q (w 0x202440782d10592 0xaa405d84508593 0x206c26784310516 0x203463d896285a3) (w 0x206c61782d10516 0x2024164880f185e 0xa405e808d03fa 0x204440b880b00f6)) (q (w 0x3524018407b854e 0x27646d8880912f2 0x1ec2e988110e2e 0x1864335408d9016) (w 0x17240f28a5c817b 0xa9e77f880a83fb 0xb26404857b078d 0x18d44b28ccd0f0d))) (q (q (w 0x204c16480b31816 0x2024153808d100e 0x1ec2e9880b13b2 0x124c40d880d0052) (w 0xb1a014c07b1a6e 0x202c03d85d313b2 0x2622014c0291036 0x1ec2e9880b13b2)) (q (w 0x24c468240298052 0x18d41c485c8854f 0xb261458c7a858f 0xb7c14583031391) (w 0xb46407880b1312 0xa603d89750051 0xc5401442d185a2 0x153c16484988607)))) (q (q (q (w 0x202c16f869f011a 0x20244b1807b0ba6 0xb4423680290606 0x1ee12f8ca68053) (w 0x4c2046cbed0ea9 0x1c4c34c4131861a 0x35dc01387cc8593 0x16044a286e10ee6)) (q (w 0x34c15642d18b9e 0x17ac50240d3851e 0x10ec249846285bf 0xa9e1538c288607) (w 0xc361da893115dd 0x1f409d813d0271 0x2245c2407d8a06 0xaa43448d6a8273))) (q (q (w 0x201417180d91226 0x203418a88090636 0x153c38e85be827b 0xc8e2eb86c10c9a) (w 0xc8a1aac18d055d 0x35c424b8811027a 0x36d4140413d901a 0xc8e70782818722)) (q (w 0x3a9c21d8313100a 0x2024406805b101e 0xf3e2a48b8e878f 0xb8c40483c712f1) (w 0x34cc27483b4878f 0x6ec3448b22888b 0x201406c89130552 0x203409e831b102e))))) (q (q (q (q (w 0xf1c2eb83151012 0x205c11f823c827b 0x16c40e881106aa 0x203c38284970e22) (w 0x297c56d8d711036 0x203409e83c70bae 0x3bb428a88ec80b7 0xac42e38b2306ea)) (q (w 0x203c062805a827b 0x8f601f8a2e818b 0xcb46a989b30542 0x58c594423f84fe) (w 0x3ec0e087f718ba 0x22cc007838f121e 0xd5618d8805169e 0xd5214dc29b102d))) (q (q (w 0x125440882e3099e 0x16c06285d71002 0x2dc7f9848486ab 0x205c5c587f7121e) (w 0xb8c1aa881b1b32 0x31440084951022 0x2b040b88cf486ab 0x201405b8ec70af6)) (q (w 0x2044409835509a2 0x2004171849505a2 0x31402d84490bae 0x12fc34086d4816f) (w 0x1a8c69c42d18bd2 0x2cc30d84bf0daa 0x17a4473881d05a2 0x133c40d80290bae)))) (q (q (q (w 0x163a168c05b097e 0x194c30d80b30af6 0x175c1ac82d1082a 0x267c1da42d180b6) (w 0x181c0dd82c705c7 0x175c38886d711c2 0x5dc36a4355818a 0x6ec171832d0c1a)) (q (w 0x276c53842e38c92 0x204c67582e30712 0x20741aa881705a2 0x134440d88051042) (w 0x31402d85d7099e 0x12fc01480b71012 0x1254164897a85a3 0xb4440885d7018a))) (q (q (w 0x8f415d42d1816e 0x262211ec27f057a 0xbe469842e3816e 0x336a13ac53f04ea) (w 0xed430688e707a2 0x175c4be8fe504ea 0x9d65708581018a 0x26bc17cc171047d)) (q (w 0x202423685d70052 0x3142c0805b016e 0xb8c40d8275103a 0x11b417c805a878f) (w 0x9d440e80c51012 0x48c2e242f98052 0x47a091c9fd040e 0x9c091820513b6)))))) (q (q (q (q (q (w 0xbe44a98f73001e 0x2b8413a881d078e 0x11242eb85811c02 0x2dc404805b018a) (w 0x47e171881b0052 0x39ba091c4950591 0x20844aa85450c7e 0x206c05b880912ba)) (q (w 0x281a13ac0c505c6 0x67c62e42c9882a 0x14546a989b301ce 0x105416483750ab2) (w 0x47c4098275103a 0x2dc404805b0c9a 0x48c40882d10052 0x175c06282e31036))) (q (q (w 0xa44ed82c680b7 0x16c40b80b71012 0xd5208fc5d7018a 0x202408f895d12aa) (w 0x205c171881b016e 0x7f41da40b780b6 0x30dc5cf847f0a7e 0x2f0405b881d0c66)) (q (w 0x16c40b8d8f0e22 0xb8c40d81231022 0x234202dc0c50bae 0xa41588dfd0aca) (w 0x34ec67685cf0b02 0x34ec6e782e4816f 0x1c4c27b884b1f96 0x31624b80290562)))) (q (q (q (w 0xc5440480d912c5 0x13e40b485fc823f 0xc54404831b100a 0x10842b8412380b6) (w 0x1cdc1c688c31a8a 0x2a046ae868b1292 0x4d4232813b08d6 0x201427c80d901a2)) (q (w 0xcb41a7831b02ba 0x2a8469e82e5103a 0x206c09185810b9e 0x24b440b825f018a) (w 0x201c01482b1092e 0x3f3c6ff40c580b6 0x16847508197054a 0x3462e7858119b6))) (q (q (w 0x3446c482011a41 0x160401482b10db6 0x193402d81238b9e 0xc6c76d41359542) (w 0x9242b08e0683fb 0x33b47ed8a87048e 0x125436d8123038e 0xac436c81fd026a)) (q (w 0x2044062805b0052 0x202432685cf0b02 0x206c18d8805062a 0x2d2c30880d08247) (w 0x37fc2e78df302d2 0x10443208fdb0012 0x2014091881d0172 0xac418a831b1012))))) (q (q (q (q (w 0x160440880c50052 0x206c02d864d0b9e 0x14c417e8cac8173 0x2ad4026815302a2) (w 0x3409e828d1a16 0x2dc31b8fdb040e 0x358c18d880502d2 0x380c537880f05ca)) (q (w 0x2e440b87171a92 0xa415885810b9e 0x2044062880d00b6 0x12f41da40b79036) (w 0x1c8c20f86810d0e 0x222473c822513a2 0x34e445a861b0a2a 0xcb43528ab302d2))) (q (q (w 0xc6c40288130562 0x88411d40b99036 0x13f42b186671316 0x1bf437d842514ba) (w 0x31c43098681076a 0x1c5c2e98e030c66 0x34405c881c81a3 0x20146a4892d101e)) (q (w 0x203402d80290636 0x174c05b881b018a 0x27ba05cc8110e2e 0x207a068c32d0656) (w 0x48e12f8ca70c4a 0x27ba09ac4091321 0xc642d481351192 0xd642c7867b0612)))) (q (q (q (w 0x16c40380290246 0x204c05c88170bd6 0x314406881b016e 0x1c3430d8f1b1022) (w 0x2e440b8123103a 0x203440d80b71026 0x204402d8807018a 0x204c05c881700f6)) (q (w 0x16c403881b016e 0xaf468982c0816f 0x123407383170173 0x48e27d83b50712) (w 0x15cc09ac15d069d 0x2e3c40280110246 0x1b2401485371c76 0x201c496881704be))) (q (q (w 0x48e389849500b6 0x4f63648e41206d 0xcb406281230061 0x204405b813d103a) (w 0x18fc68d40b78052 0x48e1c3839e818b 0x3452023c0470fd9 0x10ec25f84d711ae)) (q (w 0x309c403413d901e 0x2dc675861b00b6 0x8ee21e8c90838f 0x91e40985eb0a4d) (w 0x201c0e3c0b7038e 0x53c630427580b6 0x51451042c981b2 0x5162e980b7186e)))))))) (q (q (q (q (q (q (q (w 0x514168ca551039 0x51640b8029016e 0xb8e0148a55016d 0xb8c40e89ed077d) (w 0x2dc13a8817101e 0xbe4164880c85f3 0xb94344831b100a 0x33447018c371442)) (q (w 0x16140a282e3103a 0x16c01482b1016e 0x9d440b85d3101e 0xb2669583b4828b) (w 0xa42c08e0305a1 0x205c0a28813016e 0x20720a2c80f04ea 0xa4192832d1442))) (q (q (w 0x205a13ac5d3016e 0x71e02d8807038e 0x4f6267813d1019 0xb462f584731321) (w 0xaea171c4cf165d 0x6433e84350cba 0x27a414b83090632 0x201c13a80290b56)) (q (w 0x11b40e3813d00b6 0x2ad209ec0b7028a 0x34b46a689df017a 0xed431a82c70846) (w 0x1fdc06c8d330476 0x10ec18d8f97100a 0x4f4753880d0d3e 0xa402d82b1100e)))) (q (q (q (w 0x51423680b70d82 0x16140e382750ba6 0x2c7c67540bd9312 0x9d405b86a51026) (w 0x204a09ec0bd038e 0x2f409e881d1b5e 0x35bc2dc40bd838e 0xed209ecc970a7e)) (q (w 0x81c13c828d0256 0x19041728dd90da6 0x25f435987051282 0x206c2c085cf19d6) (w 0x16c01482b11026 0x26f2095c0bd016e 0x10041ff847d02ce 0xed4018850b0c86))) (q (q (w 0x56a0a2c4b108ae 0xc42a084b50902 0x92422e83b5048a 0xd1410389530c86) (w 0x514681828d0546 0xcb42a78f790fee 0x2adc40b8dd91a76 0x33b415882e50b02)) (q (w 0x20742e780bd1036 0x2dc675802900b6 0x51605e881b0da6 0x51435a86b71ca1) (w 0xb946ec80b719d6 0x16c01482b119da 0x16042e780bd1036 0x18347178cda828b))))) (q (q (q (q (w 0x51605e881b028a 0x71e35a84ef0da9 0x5143888c27102d 0x204c40d8ceb0c36) (w 0x2f402d80b7100e 0xdfc4d5412b8256 0x25940f080c10192 0x97c1a7414582f2)) (q (w 0x1e946574249865a 0xa8e1ac851f187e 0x1ba43128bc70f29 0x26fc2f785ed0546) (w 0x10544c885a9065a 0x201c0148c4f103a 0x4ac1ac80b700b6 0x2f440d880d018e))) (q (q (w 0x15ec6c088e08547 0x2dc4e1858f097e 0x174c095880d06b2 0x206c15188170e22) (w 0x2c7c05942f9817a 0x1b4440e86810d46 0x1c4417c85e91892 0xa8c40b85d304ea)) (q (w 0x2ce05e881b016e 0x205c0a2c25f0289 0x2cc14c82e51b32 0x206c01482b1101a) (w 0x4ac02d8807017a 0x9241918ff28167 0x10ec4038029016e 0x3a745e08817101e)))) (q (q (q (w 0x161405981b30d1e 0x2f440d805b0256 0x4f41da4029903a 0x1acc382827904ee) (w 0x203c0148d8d1672 0x206c05981b31d3a 0x161405e805b0d1e 0xd0c0ab40298256)) (q (w 0x2dcc5a5405b810e 0x33c084805b80b6 0x36c5cc8dd48167 0xc6c41240b796fa) (w 0x33e3558300817b 0x34e4095c3eb0601 0x270454182f2827b 0x15144c6415786b2))) (q (q (w 0xc3c3e342498c7e 0x2e42f98ed284eb 0x188c5494277857a 0xa8e7b2896a84f3) (w 0x15d203cc78f00f1 0xbdc6ab42e5884e 0xebc1fa8a8485ef 0xbe667c8d570df6)) (q (w 0x3d622180f50911 0x337217ec1a91841 0x1a9c64a430f864e 0x11042a081148647) (w 0xd564a48462868b 0xdfe014852f19f1 0xd962f585f106c9 0xe3670489490605)))))) (q (q (q (q (q (w 0x151446283fb1319 0x19b435189c4873f 0x185424643bf8df6 0xffe5938808878f) (w 0x1562200c54b20b5 0x1a2213c3e30a3e 0x29a2223c09d192a 0x1d451b80950092)) (q (w 0x300c4ea44579a22 0x147c28c84cf06ba 0xda409983b488b3 0x59c4988071179e) (w 0x11ce1968e8a8267 0x202223dc9051011 0x10944a8447d81b2 0x18044a486ac88ff))) (q (q (w 0x12a62a48c3a8903 0x120a258c4c317c1 0x287440444b58a36 0x149e51283b48a17) (w 0x353a297c6830c89 0x2022298c3b30a7e 0x2844404428f851e 0x36606c813a8a8b)) (q (w 0x158e3128b910cb1 0x31722b2cf7b069d 0x64440445678bce 0x6160c288088323) (w 0x2022155c2ab1011 0x22c44044571915e 0xaa615488088ae7 0x2022156c2ad1011)))) (q (q (q (w 0xa6406e457991c6 0x35606a880881bb 0x202206dc0db1011 0x62c40442a5854a) (w 0xb7616e88088317 0x2022145c28b1011 0x634404428d851a 0x64e0c98808831b)) (q (w 0xbaa0cbc1971011 0xa6417342eb8532 0x66614c819885cf 0x20220cec2990339) (w 0x2864404458993f6 0x16fe4e688088b4b 0x20222e3ca011011 0x299440445cf93b2))) (q (q (w 0x175e56888088ba7 0x20222fecac11011 0x2de440446159586 0x18d65a788088c33) (w 0x2022321cb2f1011 0x2e54404464797c6 0x1afe5c688088c93 0x2022072c0e51011)) (q (w 0x257c40446c998f6 0x1b6e57a88088d9b 0x2022370cc4b1011 0x27fc40446ed938e) (w 0x1bc667d88088ddf 0x202237ac8e51011 0x1ee440447239b4a 0x1e3e5b888088ee7))))) (q (q (q (q (w 0x20223ceca5b1011 0x3d4440447b99daa 0x1f5e56988088f9b 0x20223c3c2990f0d) (w 0x1eec40447478e8e 0x1fb65a588088f77 0x2022400c9231011 0x341c40441a7834e)) (q (w 0xa7614e8808903f 0x10a08dc11b1011 0x12ec40440438532 0x20e671988088977) (w 0x2022425c2991a19 0x6dc4044851924a 0x22be5408808836f 0x2022458cba11011))) (q (q (w 0x1cdc40448b3999e 0x22f614c88d48e6f 0x202214cc29918d9 0x11c440440df81be) (w 0x1e003880888e3 0x20222e8c5d11011 0x315c40448bf954a 0x232655f88089187)) (q (w 0x2022465cb111011 0xabc40448cd9466 0x34e0698808855f 0x2022468cd631011) (w 0xb8c40448d59f26 0x2ce059880885c7 0x202202dc05b1011 0x55c40440b7816e)))) (q (q (q (w 0x235e5bb880882af 0x388206cc0d91011 0x21b2404c36312ae 0x22d2471c8710052) (w 0x4ae35286e50256 0x2396326868f0b75 0x239e0ef8a990745 0x180c33883c90b4d)) (q (w 0x23b604489608793 0x3d2c1778b911ea5 0x31bc57e8ebf0caa 0x1c0247cc6a51ece) (w 0x21ea482c7031866 0x1a32487c8e3018e 0xb7a489c6bb051a 0x3c64760875506be))) (q (q (w 0x29cc3f642df8bd6 0x248e14682ac923f 0xd56248843b06a9 0x3a30ac6150b45) (w 0x3bcc57c80b11a7e 0x124457485350876 0xb1618482c48163 0x197632e84b90e61)) (q (w 0x17ac2f98f171f7d 0x34c0b88c1c924b 0x9744b4492d86a2 0x25160b48e789273) (w 0x253645a83191d19 0x39f24a8cbcb0575 0x1dc63b88ef31aaa 0x25224a9c0c71035))))))) (q (q (q (q (w 0x124473e8d2d18fe 0x14d449d49578876 0x25460d489509277 0x122e2458561091d) (w 0x15861ac8bdb0b55 0x114422a83c31599 0x354c178879492b3 0xbfe61e82fe92bf)) (q (w 0x1b924b0c25f1e0d 0x10fc61449699eee 0x25be0b08824887f 0x8d611882351361) (w 0x21f24bdc2510cb2 0xa3c520497d890a 0x10414380ee851f 0x6a44a8896b0582))) (q (q (w 0xcb43c287590ea2 0x1d46202855e8083 0xed23b4c2510ed1 0x14c3cc443d887a) (w 0x18140c985a680a7 0x26260c886488f33 0x1cd24c6c70f1a39 0x6441564997807a)) (q (w 0x1c8c0388bfa9357 0x1464261855a9373 0x26fe2818c72937b 0x12f21c6c39f0719) (w 0x40c21cfc6b90882 0x35409d44bd865e 0x10545b549c580e2 0x272e1f08be4938f)))) (q (q (w 0xe4a4e6c4090ca5 0x107624a8a79083a 0x18742b18e7b1eed 0xd4c206839c93a3) (w 0x15bc41b8832881b 0x3d52419c683090e 0xd7421a83a50702 0x17ec22a844f17da)) (w 0x367c9d50d9e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,127008962437172),(11,37936372719621),(15,139102516093015),(16,572019281996030039),(20,2040039),(24,16980295892),(26,59380406648917),(29,139104865656919),(32,21103766337809831973864869245690937385),(33,139095066730549),(35,8781690626611434561671),(39,1144037465621446861),(41,896320791733747847),(43,9445872508951670333652),(45,631416521322197805518631870516),(53,1044961022799651021),(54,8117526747124300128390),(55,140202431127709),(60,30226466282644251840389124),(61,563012083211083817),(62,7859236318338851512468),(63,66498447125093785481199760),(64,53332622876701),(65,3099179116718851145732),(69,102266125279367),(70,309512213788597724866498904108),(71,113260906021007),(82,85232664866591971570057243),(88,1148557008301646037),(89,77077212075463598836686900),(90,572017632728244265),(91,8117540287062052216884),(92,2287643987311497232388),(94,117658214178902),(95,8120885333),(98,9445881510652964102334),(99,16979255381),(102,1040435979809603719),(103,38387933104204405648506956),(104,33551454981412405790564396),(105,117108995416116),(106,86321663090740),(108,8117526747124300087348),(109,117107988668468),(110,702643465285042229),(111,1031425479670808628),(112,9445881522747860172957),(113,123315119578146137243762764),(114,1026939476591665204),(118,33852062992223840661471248),(122,122060287959187),(128,8855464076159572877366),(129,114906549289001),(131,508960089374457885),(135,75566055071188231870718099),(136,118210050556051),(137,986406528176259219),(138,9224371956933029675195),(141,1040435979809529908),(142,192968183365676),(143,14295408765),(145,807167736395668423811933470726),(148,9445872497398878314537),(149,38388006891177951707627582),(152,5111721884058794669215672335237260),(153,64987622045089563243847813),(154,10805035056),(156,62568405198181712555810952),(158,314473645758187589614835433527),(159,1080995317242536077),(161,8228238735114278961292),(162,4169419070953658687529),(165,52232909922324),(171,6788964831207721967668),(187,9261310487120478986302),(190,110621361578704934185582662),(194,95119098552372),(197,92919806599220),(198,125905424130100),(200,95118829854772),(201,125905692565556),(203,125905155432500),(204,774711505958502453),(206,1026913085091250229),(209,92914571714612),(211,125906363686964),(216,8781695141208057888974),(217,1139536064345866327),(218,1080933736470290519),(219,59243416400315122732539956),(227,139104060399829),(235,1121522215793655977),(241,1080995317645107374),(243,128108608659496),(244,314466089898005498941044801580),(245,633902377990552206066352316566),(246,9335178522157738754081),(247,68007870329103000978653317),(250,38387564173826530413551648),(253,69826572312617),(254,15100813437),(255,12819292332),(261,572019281996062765),(263,508967236401504301),(267,14942317609997687635972),(272,138554371768461),(276,56628540219439),(279,30239925592079),(282,61026586763311),(283,38387453335714109019439118),(285,986407079945412756),(286,3173222820734921252885),(287,4685860351023115575332),(290,76775645027646455489872070),(291,1026889442101305385),(292,9445881522747994726607),(300,563012081197359145),(306,139103723774005),(314,38388006967745192149762077),(315,309519165370229344977742381060),(316,314474553079813667132507897902),(317,55531042119757),(320,76473745542069733964357766),(321,76473782422015189952626721),(324,51131451834397),(325,12282388532),(326,12550823988),(327,7859020123015071555636),(330,1013423728363749521),(331,55531511914578),(332,85771907293237),(333,1080989263283888213),(334,626466576951911978840079106100),(337,2576118576963230112882884507664390),(338,101715899752500),(339,68916741670855888661094548),(340,101167016345652),(341,828760198978109492),(342,97867541938228),(343,70126147123832480584728628),(345,6375989316),(346,101167351889972),(347,37480427091741046554869788),(353,77077913344508114605678737),(354,27448549422),(355,8892375605649576943782),(356,8892371100950639321294),(358,1139528367697264668),(359,14363033724),(360,15053106176229601189929),(366,101717107875892),(367,309519165702374333741468598316),(369,55615199843208263807565876),(370,77379554490089513793355921),(371,136351858475061),(372,508962289739964424),(373,136351858360373),(376,3959873558),(377,563012082606833700),(378,1130504123529347222),(379,77380661420845722727334087),(380,348491517981192893463843736415967293112476),(382,508963386433019940),(383,8214690364031415881901383115702304),(384,3542202753600629358668),(385,1121517267924459716),(389,5132011720999380514724550693535892),(390,65894427121817113412665477),(391,213859239911468),(398,88255274419400942389723140),(399,1148550411634647238),(400,1085494519158989007),(401,72845455315073572302602373),(408,38388006958739093010702380),(410,855784546461073543),(412,88859811125191751070040070),(413,140204713058535),(418,1126020867820282043),(426,69219305198682468769243342),(427,2576175537620022149189554646925356),(430,69827377602630),(432,5111761501465224958596606862622853),(434,97927603583770077453484102),(443,1139548159443837101),(447,9445881520549575532763),(450,34155696606866874814832718),(454,42540468506039163069144051482558636242),(456,9335174015816043831444),(458,423386199232225349),(463,1148541614736203933),(468,123709488275639),(469,563009333827960917),(470,224306412503116),(472,1040449725517127830),(477,16643711061),(479,5192928280801425454344666702913628),(483,74961665957369359648735382),(484,77380144830940816575168676),(485,9445746397715736666272),(487,1148544913069760644),(492,572025878663061551),(493,76473450412173454421926028),(497,69827377635407),(500,38387453479846891496267846),(502,140754468946013),(503,1139547610292166869),(505,1153061706366836926),(507,7637744768020833730696),(511,101167016222772),(512,9408771827179080302737),(517,34155475169369097972744221),(518,53332018831430),(520,1148554809748234455),(521,563003284902903825),(526,9187514500331408646350),(531,572025878663102543),(542,117112150016204),(543,8412688192238989238404),(546,68010231787098102293971092),(547,62870636630567370907304070),(555,69520577224711166858862737),(556,314474553042870632792453718086),(557,8560329705974398378119),(567,9445881502405955821775),(568,8449568153646620778548),(569,69826370789398),(570,1085491219885859022),(571,3800421136335905292304),(573,1013428127953821748),(574,117108525670452),(575,9335137992517187469517),(576,76473450461726245939486926),(577,53332622827552),(578,62128917282848),(581,9482639882014462361750),(589,9445872489157440684189),(592,9445881505701805949078),(594,1787976884513071108),(596,1153061708514386092),(597,70126220505421030774784055),(600,563003285842878496),(601,9408979020803848446135),(602,53332153065504),(603,131951059345446),(604,26391030841351),(605,1148557009911996468),(606,69826572435503),(612,572025879736918045),(613,77380624486820780614983845),(624,990887586070429841),(625,9408807865323961450646),(627,1819524076029780000),(630,127008962437245),(632,986405427121201300),(633,1819516376025833504),(643,69218862224589580804358277),(644,1135030266232471759),(645,1121500773102043188),(646,1135030266232471708),(647,623994625845600194305648066696),(649,6510329873),(659,1153061706165485758),(663,140201894207663),(664,1148544363515281623),(674,136901479669812),(678,9408825870374608806038),(682,1013431976379195590),(688,68726255427620),(689,572024230469304367),(690,4685981953712290398240),(691,41210936219634483573806238585205342358),(696,828757449729155124),(697,855785096552300596),(699,4685981958111746252841),(700,720662261908209716),(703,222105577119788),(707,95669055627419),(708,101167352021044),(709,12819243040),(710,110621398472192531379150926),(715,8191178622027387027601),(716,14362288213),(718,534855083523314634201018392686),(722,136901479923764),(725,55531511914532),(726,631424984909541562621983588400),(728,463901001746030614),(729,56631627210784),(732,631424987086797864001653383302),(733,9150666050372171538449),(734,1085494519158833261),(735,828762947287294004),(736,5172633488774476053746941877870742),(739,1121496923536261172),(743,1153058409375260724),(744,596759038729724023150413791284),(745,9445872477611964604468),(747,828762948495392820),(762,67103315764159089451073556),(766,124806919127092),(767,37480722248663321169739820),(777,1148550411634614491),(778,70126147029240944149037108),(780,9335025395928627650612),(790,2751758353),(794,118208037281844),(801,6788856733270719103028),(802,140204511453359),(803,8117535783463230349364),(804,1116985077571682356),(807,4686036006805369921598),(808,216195324652363781),(811,1031444175261311109),(814,1002748963274900479873495744516),(816,77380661380305078736838828),(851,132503634845841),(852,77078282337941882249027756),(854,1085497268072390852),(855,9445881521099398504638),(856,27112415278),(863,68916889244808475250499636),(865,12483657775),(868,959367887646335028),(870,117107988676660),(871,65970322402396732443769887406282154028),(877,1121500773101920308),(878,495452590638030895),(879,2064540),(880,1148536114828992564),(885,4685968447312394502206),(886,86321663098932),(887,1031425482019938356),(888,8449437545957482864692),(890,828762947757178932),(891,53332018831392),(892,72845898136035275568423069),(913,9408924942419383951412),(914,436900846605959197),(915,216055242866692),(916,243207025469734916),(917,218254266122244),(918,9408839379524223475862),(919,213858904293420),(920,222652312633348),(921,3318039),(922,224851335888900),(923,1031422182813761588),(925,3318025),(926,3350793),(927,7674566190327542120583),(928,27112357917),(929,311994743623349231121865490508),(930,77078356133924276428005582),(931,81922609283100),(932,1769949291864244268),(933,3350805),(934,3186967),(936,114905475416096),(937,1153061708514443439),(938,3320765255823988736044),(939,3350807),(940,33854018585804027250196524),(941,3318043),(942,3350811),(943,139096341798996),(944,572019281996005463),(945,405366852517535790),(946,77380587498711402630520873),(947,3318049),(948,508963388110790697),(950,3219749),(951,3252517),(952,1139543211977138389),(953,100616656551988),(954,3350821),(956,3252519),(957,563012082607030357),(958,8597155632980245651604),(959,12819292286),(960,216057927548972),(961,14646976032994075500562),(962,217707194990636),(963,85767611654165),(964,222105241501740),(965,224854020571180),(966,140754468741339),(967,1153060607123234868),(968,216060075294796),(969,8117526740523471757348),(970,4575053767648745979932),(971,11275493513),(972,8892375604548789968948),(973,247617327813474943094565208134),(974,959367337286344756),(975,59380540940373),(976,77077802691065268636467366),(978,3252551),(979,3285319),(980,3318087),(982,222657145061452),(983,6383294111765882896517),(984,217709342736460),(985,224307217989731),(986,9335137992517187502225),(987,34155733477830424946540573),(988,8117526774614707970100),(989,1040432130579152948),(990,77380144848943670346965168),(991,8302021207809422663822),(992,3318109),(993,463926292795285545),(994,1148555359436914863),(995,572025879736918108),(997,3318111),(998,855784545856962612),(999,1148554809278374045),(1000,4612104899927212408876),(1001,9408852906269715611783),(1002,508962287793840169),(1003,76473819184913245789143092),(1005,9445881505701604622486),(1006,1652882090032988199),(1009,1319623416538112078),(1010,77380144857964065217847501),(1013,9445881522749202899157),(1014,1148513574035103796),(1015,57430765657770606170251351),(1016,68727060865041),(1017,1022439175701061830),(1018,1121528813736173783),(1020,37480131907821365579317276),(1021,1153060609002873059),(1022,34087612162065),(1024,101165607051316),(1025,140204713058524),(1028,454910295165534213),(1039,1139527816062410804),(1040,140204713124060),(1043,76774980719650129333895310),(1046,9445872497405791477956),(1047,508962289739964421),(1048,1139537163924217958),(1049,5192918373956085552022920720220375),(1050,1139547610023649437),(1052,1153058408301518900),(1053,572019281593229374),(1054,53331481591837),(1055,8781695141208057897167),(1056,69827377619015),(1057,7932955736241568268423),(1058,3320796782121629925382),(1059,56629546836000),(1060,9372080965826292457557),(1061,702644564997996597),(1062,9445746396066469290144),(1063,9408884439714182652111),(1064,117110337593396),(1065,614090803484090946724596883473),(1070,140204713058517),(1076,1008923978503233632),(1084,1139536064412590180),(1090,1040432131183337622),(1092,4686035996908288835630),(1095,1148557008301646014),(1108,56631157776466),(1109,495452589698506793),(1110,1148519072331612183),(1111,70126147164364874680680500),(1112,8449626711987856973876),(1113,8892375604550803234868),(1114,69827377741886),(1115,9335169525961855860956),(1116,4685968441264476553278),(1117,563009333223923780),(1118,1013398432549085205),(1119,828762947891413044),(1120,69825297276990),(1121,1130504672546816052),(1122,9408812373322977894598),(1123,463909248217456662),(1124,9335020892328060756020),(1125,824251650474549300),(1126,1121523865061089332),(1127,572024230469492798),(1128,1085494519158644788),(1129,1153061708313116883),(1130,828717862948085812),(1131,8117540287063797243956),(1132,1148550411634647175),(1133,121502545084448),(1134,34088551882774),(1135,9261238420729274294334),(1136,1153060609002799278),(1137,116556286443604),(1138,1031390842704961553),(1139,71939609680689989180268552),(1140,8744711522236567945300),(1141,60480052568134),(1142,62568405139633267327172741),(1143,26391299301414),(1144,4649007398023202455628),(1145,1153061709319774414),(1146,140204712927452),(1147,17114325164),(1148,572025879736991852),(1149,1148519072331514006),(1150,55531042136100),(1151,1148519072331612310),(1152,101167016476724),(1153,15053106167432971141196),(1154,77078171666487937311948990),(1155,633898146676441616215547707565),(1156,140754603188460),(1157,3320765255823988793390),(1158,69827176415287),(1159,9335088446873300566118),(1160,563012082606932016),(1161,1148542163887808564),(1162,387322213545590788),(1163,30240126828564),(1164,139104999932013),(1165,76473781971622239651889184),(1166,1148536666665304214),(1167,631415917375810344716061515828),(1168,7932928714643804070023),(1169,102815344263220),(1170,309519165997400627436425879556),(1171,999917878962077875),(1172,3025504733163744821267),(1173,1153060607593160878),(1174,7859200265347878658100),(1175,1139532216055480524),(1176,121510330744989),(1177,105015844151461),(1178,1153060609002799309),(1179,1153060609002676381),(1180,571987391997542417),(1181,77380661308242536896782496),(1182,140200551833772),(1183,125352715100269),(1184,1148557009912398008),(1185,138544975421525),(1186,9445818456959444689053),(1187,140754468700269),(1188,1031444175731146949),(1189,6494042131851214160008),(1190,38388006850637856869138478),(1191,1139534415481462938),(1192,463909248687333417),(1193,8322211925),(1194,139103053660317),(1195,9335083949321189236886),(1196,2576135918400793430707230954848276),(1197,8043753310768959438996),(1198,1278005),(1199,38387969813018027491557398),(1200,572019281996029993),(1201,1278077),(1202,454910295165706260),(1203,136901613240372),(1204,572017632728301606),(1205,69822679760934),(1206,136901614182452),(1207,963856088674517025),(1208,77380661380305079072579744),(1209,1017933926738911410),(1210,141303956250748),(1211,9187478466036428349572),(1212,2064437),(1213,4169324478868675223593),(1214,8855400979033330728992),(1215,201766424133708),(1216,33854018585810625662386222),(1217,90712930852902),(1218,4685936918815998140457),(1219,572010484829143110),(1220,9150364275664382631988),(1221,9445818464106941382829),(1222,1148550411231813822),(1223,9664012297),(1224,62129655382057),(1225,77078356079871730688172084),(1226,7010591510958058078358),(1227,1842011281465352196),(1228,100615448477828),(1229,140202699579596),(1230,77380661150554418940788774),(1231,139102919516317),(1232,130299711848496),(1233,13221101638),(1234,101166076821556),(1235,279801652587444636142385905670),(1236,110621398517234025747955790),(1237,801735851360952372),(1238,1139543212379906212),(1239,9335097462319832735908),(1240,34088551882790),(1241,69822679785510),(1242,30240126844950),(1243,495452588020785190),(1244,631422265453848430383857705012),(1245,454917442998018089),(1246,572025878663094304),(1247,7859236301295347466385),(1248,563012082606972948),(1249,486444291267928132),(1250,8117288054693976645684),(1251,563012082338611285),(1252,136901479678077),(1253,8275532637153315603952261388664876),(1254,62129789829199),(1255,69822679752751),(1256,572019281995890735),(1257,6241755206),(1258,69827377856604),(1259,62128917299292),(1262,54431530385428),(1264,140204578291884),(1265,62125158744072),(1266,62128917102600),(1267,120411020517526),(1268,55531511914516),(1269,70126147164337935236415580),(1271,38085258954455229361668140),(1272,1026920776303419446),(1273,68727664648261),(1274,309515538740493089512981381196),(1275,125358554259621),(1276,81919790981188),(1281,62128917102660),(1283,55531042111558),(1284,1148557009174143191),(1285,4649007398023202439236),(1287,56631426146372),(1289,92370050818182),(1290,8707655931444088512657),(1291,76473450434700800018735264),(1293,76473782494107423305220253),(1297,69825297104947),(1299,53332018872397),(1300,69822142816288),(1301,1148555359906676919),(1302,1153061709319979213),(1304,8560320698775009263749),(1306,1787975784867209222),(1307,62870636653085369849487502),(1308,72845455256526777952116878),(1309,60480052191239),(1310,117107988004892),(1311,1126024165952250003),(1313,117110270566547),(1314,30239724216352),(1315,140203706269883),(1317,50583239294995),(1318,1062946280693661733),(1319,414377900196921350),(1320,1013431976379195542),(1321,69827377741879),(1322,572025878663061559),(1324,972895731307806868),(1326,9445818464106941358256),(1327,1121523864994226360),(1328,495452589698629654),(1329,67102135280663800793243798),(1331,7674638264415596716168),(1332,126457864577158),(1333,1153058408905744568),(1334,779215654804922503),(1338,77077544414117043620905126),(1339,8523409190731657134287),(1341,972895730301067411),(1342,55531041751060),(1343,61028264697864),(1348,567044850418962585529831628948),(1349,38387490413869084560539692),(1350,633902378027517761154866208951),(1351,1139548160517644493),(1352,67627347927110),(1353,37783101318059662709833774),(1354,77380144799411771631329440),(1355,77380144799408473029337248),(1357,69823804758725817476350000),(1359,69826370822199),(1361,77380144848951916751347888),(1363,8781474434586324025489),(1364,138001058529332),(1365,68727060734029),(1366,463918595072901142),(1367,56631157776406),(1368,1153061708514320556),(1369,563017030409297997),(1371,1153060609606951141),(1372,8855473099851636269140),(1373,56630687973398),(1374,1044962122310688903),(1378,32946955209650384962371588),(1380,60480052453414),(1381,31133566480228441200312324),(1382,314462765019928638537383469100),(1383,72241804080033096134967464),(1386,60480052568102),(1387,55617339886213690410459230),(1388,572019282331623472),(1390,37480722248671019093557285),(1391,62129655119889),(1393,8117310574342186369157),(1394,56631627399206),(1395,56631627538470),(1396,1148541614467752086),(1397,139102985871469),(1400,6494006103054195196039),(1401,116558702747783),(1403,16107307089),(1405,309521886043722883689045409836),(1406,69827377872958),(1407,138550680191030),(1408,9445881516150320775340),(1409,138553901416550),(1410,9445881516150925017260),(1411,1130533264211607716),(1412,69826572550191),(1413,1153061707238981804),(1414,1135032458745126981),(1415,125355601207437),(1417,63777626210742464689619076),(1418,77380144799411771899838671),(1419,9408924968811891458255),(1420,1153060608667197597),(1422,4361173682034490242070852326752391),(1423,131400163344446),(1424,9261305965378909757502),(1425,8892375605650314879142),(1426,1153061709319880919),(1429,3136320334185749331972),(1430,62128917086216),(1432,9445746396066402181280),(1433,4685981961960171225126),(1434,71939646596776408280121521),(1435,8191322743263783526545),(1436,9408979025202364735701),(1437,91812442480676),(1438,495452590436704297),(1439,69825498669118),(1440,1837530776884428881),(1441,139104060407987),(1442,1130522268155822230),(1443,495452590638030889),(1444,9335178463332792606752),(1446,7674638256168252833927),(1448,37480722248671019093557292),(1449,210474893807917696933313978372),(1451,53332421550148),(1452,572010485097168925),(1453,572010485097603104),(1454,1153061709319692478),(1455,68916889244785385506316340),(1456,1080994217999442092),(1457,7584202797),(1458,1148557009912258743),(1459,1148555358362910831),(1460,1121514519010779269),(1462,1026918033095172228),(1463,108313439338637),(1466,463924642386993193),(1471,572019281996062790),(1472,1148554810352247000),(1473,1148550411634647206),(1474,53199119357155448965939336),(1475,123709890871453),(1476,508960089911697440),(1477,6510313489),(1479,1040453574210543748),(1480,69827176046639),(1481,69825296998447),(1483,37480832969667857997201452),(1485,1148554809278374072),(1486,123710025187532),(1487,1148557009375387855),(1489,572013782222954537),(1490,968374535333134468),(1491,118209782145156),(1492,9335137992517053178016),(1493,68726255427661),(1494,563009333156831302),(1495,9187564042126802657476),(1496,59380540940324),(1497,463924644199129120),(1498,1148557009912258735),(1499,1135029716073300092),(1500,105007051849766),(1501,77077913376038260135559344),(1502,59380540940356),(1503,55531578957860),(1505,37480832969669508069965873),(1506,33853944789819433645621292),(1507,8523595835),(1508,508960090381574231),(1510,56631627014151),(1511,990910129817288852),(1512,1148557009375387838),(1513,30829748429673169972142086),(1514,53332488609824),(1515,572024229395554336),(1516,108312969494662),(1518,22542538678277),(1519,631425591586668718407550746814),(1523,968378385771675814),(1524,972895727079120967),(1527,56631157809239),(1528,572024229395554366),(1529,50583374045252),(1530,623989487689483388551901184148),(1531,1148557009375469775),(1532,140204713058519),(1533,8892262985418631422092),(1534,1085494518219399313),(1535,454893802491289620),(1536,33853944789827131569438764),(1538,572025879736737840),(1539,222105241526313),(1540,69822209974304),(1542,140204713058477),(1543,4648863265240792809516),(1544,1148548762098712766),(1545,1148557009375445175),(1546,999917329072046230),(1547,38386863166017186210103340),(1548,50583642480708),(1549,1139540462862188716),(1550,56631627382820),(1551,463926292258414633),(1553,67103352950408152362049574),(1554,67103352950395507508174889),(1556,8412688192243149996164),(1557,1837521980522930254),(1558,1153060609002873019),(1560,9445872513900143394990),(1562,1121514519011033236),(1564,77380661366798129219485894),(1566,1824027674583752780),(1567,1783495277937418316),(1568,1121517267924459668),(1569,9408961006405808742613),(1570,1139547611097309341),(1571,1148536114828992690),(1574,828762948696719399),(1575,9408979025193572409412),(1576,9408965495159814340742),(1577,1080987069898653895),(1578,4686035998007800537120),(1580,999917328870326343),(1581,999917328869679127),(1583,8707818074225618821284),(1585,1076479072627450006),(1586,563017030140936269),(1587,1080995317645164735),(1588,77380144799408472895103136),(1589,463926291520200745),(1592,77078319244940828349309135),(1594,1148557009375371469),(1595,8892267488468502978700),(1596,1153061709118578863),(1598,6493974569610130817159),(1599,1013430327178879126),(1600,2535578529251540516355800075452460),(1601,53331616104480),(1602,130306960736462),(1603,68726255534157),(1604,75264524615086170844102863),(1605,8449613206687674122437),(1606,311990209856328229287444906016),(1607,56628540227631),(1609,563003285440143392),(1610,7674638256168252850309),(1612,88255311515560969450618884),(1614,131407076188294),(1615,314466089824155459604892164128),(1616,572019282331623504),(1617,1139547610023649464),(1618,1153061707440439407),(1620,9335178533710866424028),(1621,8191322699277344890918),(1624,9445872513900143747292),(1625,55531042029576),(1626,130298906689604),(1627,7010591510958125006983),(1629,62128917299232),(1630,1139547611097399480),(1631,62129655521297),(1632,69521204589670402033369222),(1633,8486475169637499846790),(1634,62129319985231),(1635,572019281996005438),(1636,62870636653085369849487496),(1637,1130507972356915350),(1641,1085497268072390820),(1642,1247550429136035916),(1643,1153058409979617464),(1644,1148554810352246968),(1647,12282159236),(1648,972895731307823254),(1650,1139547611097505976),(1651,68727060668449),(1652,55617339985305522233745444),(1655,572019281391935567),(1656,37480832969667857997201445),(1657,222852783928990245327164710916),(1658,55531914567716),(1659,1035925232349929606),(1662,7969961830873688367239),(1664,224857711657009),(1666,990910679573217413),(1668,8523368657785120546951),(1671,9445881516150320775343),(1672,15436669071),(1675,76473450434700800018350225),(1676,9445881521099398504670),(1679,77078356138419077612617814),(1681,1153061708313141438),(1682,842261101785809036),(1683,1139548160517644445),(1684,140204712927389),(1686,972895731106570390),(1687,1121518367436087446),(1689,972894631594926228),(1690,34087612186641),(1692,69827176546359),(1695,999917878962176135),(1696,999917878962151559),(1697,1121518367436087431),(1699,1040453574143393927),(1700,1121528813937500375),(1701,9335137996365948010660),(1704,69822679760918),(1705,69822679785494),(1707,77380661420845722727334094),(1708,999917328870793351),(1709,999917328870719671),(1711,1130525566757953671),(1712,77380661308244735987212496),(1714,138554573168781),(1715,222855504344242878904793227270),(1716,77380587534781988810170577),(1718,7584202769),(1721,62129789599785),(1722,131399223476265),(1724,72845344589573134576918664),(1725,76473819383094722090934476),(1726,77380661380308926557970608),(1727,69521425955105635693084806),(1729,9408924972111030304974),(1731,1139543212245655772),(1733,314470925601283958557255327788),(1734,1148557009912266936),(1735,1139547611097530552),(1736,1148554810352271544),(1737,970583076095590595141503926313),(1738,9335065929974743187652),(1741,139105000063069),(1742,1819484488779169821),(1745,9445881515601102069975),(1747,255032272667680624427061526532),(1748,1121518367436087494),(1749,563003285440184340),(1750,1837528577726980174),(1752,1153058409375604949),(1755,623997044287548752973023338705),(1757,563012082607079492),(1758,572019281995808830),(1759,1139548160853401820),(1760,1139542655241158743),(1761,8191322751510859112615),(1762,981889732597473426),(1764,9408979025202901713068),(1765,436901396831920160),(1766,131957436235919),(1768,56630687997974),(1769,572024229395554372),(1771,968389382498730167),(1773,136351858475049),(1774,1135037413527888044),(1775,1139548152262303761),(1776,1144031967324389497),(1777,12027736550504988786756),(1778,62129789739056),(1779,8560320698774942154901),(1780,116562259910788),(1781,1130525566690705558),(1782,77077802650529023699435670),(1783,1130525566757953686),(1784,1148554809278390456),(1786,101717040758837),(1787,62129655373872),(1788,1121523865665077374),(1789,69825498677327),(1796,139103053717710),(1797,968375087236694163),(1798,1153060609606721589),(1800,79168058761252),(1801,1013431426824708302),(1802,1139547611097506004),(1803,13429788191944442880044),(1804,1139534415213011092),(1805,1139543212245655709),(1806,125350500278292),(1807,9408884439714383716527),(1808,454892702778163205),(1809,4161118240),(1810,1148557009174143198),(1812,1022421581367271574),(1813,140754468692125),(1814,1126026365982359730),(1815,140754468577477),(1816,572024230469533743),(1820,34156250045217882449068076),(1824,1148557008704381135),(1825,34088820334630),(1826,3959873574),(1828,8449599695888791535749),(1829,60480052568151),(1831,1153060609002799277),(1833,139103322218702),(1834,54432000286740),(1835,1121518367771648213),(1836,123709890928846),(1837,62129185644621),(1838,1148538315932745878),(1839,572019281996062807),(1840,563017029335531597),(1841,572010482681323537),(1842,1918587496001439842308),(1843,631424986754742959875395158166),(1845,14315123789751604518916),(1848,7342632904285098229892),(1849,37783101318056913930452998),(1850,9335174030110769291477),(1851,9408852905719624155286),(1852,77380144799411770892746909),(1853,62127776063527),(1855,307043285955912527111399260236),(1856,10256777048639016419346),(1857,999917878961578119),(1860,8302034716959037333646),(1862,38386900045993434027507756),(1863,123709689569425),(1864,1148557008301703351),(1865,572013783833829431),(1866,53332622811168),(1867,1139547611097530584),(1870,119311306784854),(1871,9482747966750479745108),(1872,14228693133),(1873,34155475182879897056297004),(1874,1121528813937164412),(1875,136903760986196),(1879,3800470684180291043351),(1880,53332153065540),(1881,999917878961954963),(1883,7231929911395786563693),(1885,1153060608667254963),(1886,8744747577974843482260),(1887,572024230469533775),(1888,37782363340203724858834988),(1889,69824827506767),(1892,1918587497101152796676),(1893,1783478785128718412),(1894,62871189996858036395802760),(1895,9408965508355497320620),(1896,824256600089084054),(1897,68726725247027),(1900,178674532204588),(1902,463904850171043881),(1903,572025879736934462),(1905,463901001410486280),(1906,28715419661567709145317420),(1907,56630687957060),(1908,4827785482278566801817606686490711),(1913,1139534415213011077),(1915,572013781216305193),(1918,572013783363805225),(1920,10773132750418941878293),(1921,6778798125),(1924,27447959598),(1925,572013783833829438),(1926,179771359150084),(1927,8818584112558756855958),(1928,562999436679675950),(1929,463926292661051433),(1932,68726725238869),(1935,1004372540053184550),(1937,1148555358832615535),(1940,34156176249234388490338350),(1942,55531042127892),(1943,77380661294669605875671081),(1944,572024229798355023),(1945,68725584339012),(1946,68726255476821),(1947,69825901322327),(1948,88859811120687052333850660),(1949,454917444138770437),(1951,53331481591816),(1953,8523726907),(1955,855785096552529959),(1957,68726725271643),(1964,572025879736934494),(1965,563012082741321813),(1967,62129789599789),(1970,30829748429675369062522886),(1971,563017031214809165),(1973,222109872152620),(1975,37480242601799905253621788),(1976,508967237542346769),(1978,15053115172981817532478),(1979,67627347927078),(1980,62128917037073),(1982,1148550411231920273),(1983,463922444504588329),(1984,68725986926624),(1985,240189082819664412155060797484),(1986,30239724142609),(1990,7748456756011550802067),(1991,50583239294981),(1992,62127776071725),(1994,414377900465774601),(1995,53330475032593),(1996,8191322758105713942663),(1998,62128782958640),(1999,1153060608197492909),(2000,2619671861042086060036),(2001,1035923583082487951),(2002,2400521),(2004,140204712927415),(2005,140202833535100),(2006,34088081924117),(2007,9261094287949012394078),(2010,52232909922372),(2011,72846340961463739788607638),(2012,69521425837986203972141206),(2021,1139547610023633080),(2022,140754468700379),(2024,495452588557656105),(2025,37480722248671019093557301),(2026,53330877685777),(2028,1153061709319626942),(2031,8818399452329718177942),(2032,77380587498685011130130452),(2036,77379554490089513927573649),(2037,62129655382033),(2039,7305658333200229924999),(2040,1085498917339480236),(2041,10469777441),(2043,140202833051676),(2044,69277554835484),(2047,8892267488468502978696),(2048,382836208453361669),(2049,9445818463007429484711),(2050,4612091385279905382444),(2052,1139534415614607388),(2053,140754603188317),(2058,26391030702085),(2059,140204713058533),(2060,140754468757724),(2064,8191178622027588354190),(2065,136901614297140),(2066,62129655373895),(2067,1040432681274671254),(2068,238716070226083844),(2070,83021651173429),(2074,77380586962747861326274601),(2076,571987392802971689),(2078,9298239945237286486057),(2080,1153061709319807201),(2084,8781695141208057848015),(2088,139104932823166),(2091,69827176570927),(2095,9335083949870810767524),(2099,9335178526562966872196),(2101,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89e5c882271eed 0x83e1f0820f1f39 0xece01483b30839 0x7aa20ecd1102b1) (w 0x64c330893d174e 0x18a457e4837832e 0x276e7b5878913b3 0x277e22180f7091d)) (q (w 0x27b64d8803f11b9 0x143475083d10261 0xf40648f0c8263 0x11545968de3086a) (w 0x10541a98a27081a 0x27ee51a8a4e8a1b 0xab24fec9cf0e81 0x3afc16f49f993f2))) (q (q (w 0x1a9418c83091612 0x144c03142df8bd6 0x1c9c3d887390566 0x196239cc0c1146a) (w 0x2b141f38c83069a 0x2d5c39c8415073a 0x10541ce803d0bda 0x202606488088e73)) (q (w 0x1a8c3398cb50da9 0x2e5c3398dd293ff 0x32ca500c5950b26 0x32640008015070e) (w 0xeb43c887750f46 0xe1e33c8cf50866 0xf7e1d283df1965 0x33ba502c7150dad)))) (q (q (q (w 0x13ec49a42b38566 0x14ee29d8fe8926b 0x41223c3c7871019 0x45c7444a0d87ea) (w 0x2742238797008a 0x197632e8788888f 0x28464b68fcb0061 0x2844018803b101d)) (q (w 0x286600f80309423 0x205c3b0853d1039 0x35a42b780430a2a 0x1c4c24b86990bbe) (w 0x2844407881909ee 0xcac3a447618062 0x28c19c88dd0eee 0xed2002c27f000a))) (q (q (w 0x1c545d489370f1a 0x392c47a8de11572 0x40240b482651062 0x31c00f8313059a) (w 0x28443b08879101e 0x1b4c7178d7a859b 0x197219cc4f7105a 0xf7a3a4c32b064e)) (q (w 0x6cc01841d983b2 0x1b4a0d9c2cd101e 0x3a166c6d116c2 0xa2c400876187fe) (w 0x4ce06b81328eef 0x20b60e8868f10a5 0x3a32429c9211749 0x3d647b38f43065e))))) (q (q (q (q (w 0x1a9418c861d1dbe 0xb440b4881090f3 0x1dcc58788070276 0x201425f847d055a) (w 0x13243e38b09058a 0x205400388130bd6 0x207405f880d10f2 0x3b0c07142d18516)) (q (w 0xb1425f8bbf0f26 0x25341a38f3881c7 0x1de407189d50bee 0x1dcc3c28171100e) (w 0xa2c1588309055a 0x20342d4847d0632 0x258c0038813017e 0x13e43b98b5e81c7))) (q (q (w 0xc6c0ae880508fa 0xf645c88811069e 0x2fc40680e3065e 0x2532071c0070d4a) (w 0x1326184824f068e 0x1dcc0b888071c22 0xdf41ae828b055a 0x2eb23c9c0e3102a)) (q (w 0x76c3d681a506ae 0x201c1da84c907ba 0x13c44df89db02e2 0xc2418c82ad0ee6) (w 0x11f41be835d0516 0x205423e879302ce 0x148c1f440e381c6 0x258a0d2c3e30c4e)))) (q (q (q (w 0x2032071c81b01c6 0xb440718357817e 0x11b450c881d1036 0x1eec3ce885281c7) (w 0x1722168c28b05ba 0x1b546df86d30cc6 0xe3c22f83251642 0x1b340e48d091086)) (q (w 0x2a3c1da43e38516 0x2ff40ff85410c12 0x2c844088f970fee 0xe3c2488325091e) (w 0x72407f8d091086 0xb44403843b0516 0xed45fe87f687d3 0x2f3c25f85011716))) (q (q (w 0x20f40b88a0106a2 0x3fcc156820916b2 0x290c0898207100a 0x12444088111110a) (w 0xf8c00780f71852 0x204c21d86c10516 0x44640b83e9000e 0xbb441e8317193d)) (q (w 0x81c4028ff3097e 0x2f640c888c9179e 0x204407e8885055a 0x444366800b1de6) (w 0xa2c168880707d2 0x1b2c5e7400b902e 0x178c496868d0996 0x1cdc00788130b06)))))) (q (q (q (q (q (w 0x205421d868f0322 0x2012088c6cd055a 0x28452187310e82 0x3fcc25f87508143) (w 0xac4648bcf0132 0x17c050800f17b2 0x774112898f00ba 0x67c0e78cf70486)) (q (w 0x2c08881ff17ce 0x2044509880702e2 0x203c40e88170ee2 0x1b34156877301c6) (w 0x70c76840a18516 0x166c2f1411181fe 0x181c280866b179e 0x263c32583b50852))) (q (q (w 0x7742a38541049a 0x14c0cf848f03b6 0x201c07f843b17ce 0x3cc2089c11102e2) (w 0x164c1e18b970d46 0x160c2be8bb10d1a 0x2cfc10487371026 0x5c4089832503fe)) (q (w 0x1b04145868f055a 0x2c40a88170876 0xb7470c8811103a 0x38c40780a1056a) (w 0x135454586ea8227 0x156c18b8307098a 0xc943b888111fe6 0x34fc1ba80530a2a)))) (q (q (q (w 0x201421d828b19fa 0x1a8c37242ed88fa 0x182418386d51516 0x2d6419281ff1c46) (w 0x14540f4855c8787 0x201c2478a29062e 0x20f41e187cd00a6 0x12444088ff316b2)) (q (w 0x11f440282ed08be 0x205405080ff0226 0xa2c40e88170016 0x2e071880f0876) (w 0x96c12a83070f15 0x2d6428f8565075a 0x10547f9855d020e 0x28640284911022))) (q (q (w 0x14c40a83251b79 0x28467e8d0906ea 0x44e14586cd08fa 0x34b45d380330559) (w 0x28452c84651c12 0x44c70c871f0f1e 0x1a3c21d800b0c9a 0x38c407828b103a)) (q (w 0x5c43a382ac8017 0x67c0ac81db009a 0x3f45f381690a6e 0x286402828b064a) (w 0x19cc15b80071025 0x2f1c66386e7102a 0x7242b34113897a 0xa743a380ff071e))))) (q (q (q (q (w 0x233a0e4c805000e 0x72440a8ad915d6 0xd3c0ae81130a2a 0x1a3c0e8825f0142) (w 0x201427f864d0d82 0x44e30e8b328143 0x27d20e4c02314b1 0x2bf44ea83eb0bee)) (q (w 0x1a9c50a41e9817e 0x3e5c0ed87f702e2 0x1d644038b910462 0xc2407e85e90f76) (w 0x275457e8805062a 0x147418d851f101e 0x16a440b86a503d2 0x7fc19b88b50412))) (q (q (w 0x29c22841e9864a 0x2a2c253867f0f06 0x17e418a83090f0a 0x2bf44ea86290bee) (w 0x7a440a857d116a 0x29e35282b1064a 0x136426380bf0255 0x29e19280a7099e)) (q (w 0x1b3a0f4c30915f5 0x1b1416287850fbe 0x189c31481e90612 0x205435283190dca) (w 0xc94053881309da 0xdd41ae8c3c814f 0x1454165848f1022 0x22d4154843b08f6)))) (q (q (q (w 0xa2c071847d101e 0x1e2418d8315100a 0x203436c83250612 0x2bf43148319014e) (w 0x260c40341e9864a 0x2e4411882d10c92 0x20143ac880f08fa 0xc6c184831901c6)) (q (w 0x22d457e83eb062a 0x205435286d90d1e 0xc94053880d03d2 0x1d542698810814f) (w 0xc247a5880d08f6 0x17ac16f87c7100a 0xc64407881304ea 0xc5440a80e3000e))) (q (q (w 0x2bf41f5861d0c4a 0xc9436c80a7116a 0x194c12a8ea2814f 0x201a0f4ce390caa) (w 0x29c3bf41a7834e 0xe740098996814f 0xf47324275874a 0xf61d2839d0026)) (q (w 0x3b2214ec4d11009 0x114c227803f024e 0x34e433b867512d6 0x133c47142b788e6) (w 0xb2e2d480291146 0xb4643a80c710fd 0x215a098c1310275 0xd8216fc855017e))))))) (q (q (q (q (q (q (w 0x266428542ed8cae 0x10647f543c38db6 0xfa658f866c87c7 0xeb41628b911811) (w 0x1a940b18413137a 0x7e60fc8806897b 0xaa2262ce611901 0x63440344c98d12)) (q (w 0x109e2138acc831b 0x16aa265c393124d 0x33243f644d582e2 0x201a276cfff0e46) (w 0x162c52e41d783ae 0x28a478445658dfa 0x162e1f587588acf 0x164e33b8a231a72))) (q (q (w 0x32122cdc3bd0bfd 0x17c465044af895e 0x178e3a382a88b93 0xd0414590230db6) (w 0x23fc07c85e28c97 0x2140e745e38516 0x152459b81590402 0x140c06c468d8682)) (q (w 0x1a3440780bf101a 0x153420083b500ee 0x20641a0828b05b6 0x1a3624e830c8a9b) (w 0x50e2a589310285 0xfcc1568025012d 0x51c34689b90e42 0x7c037814300b6)))) (q (q (q (w 0x3c05f8071101a 0x3e4079880f0e8e 0x178c16e854d01fa 0x3fcc1a0864b1032) (w 0x153c0b081630fee 0x1ee2012c15d0516 0x203455d84f9085e 0x7bc40c8027017e)) (q (w 0x39c29e805b0c96 0x35408c80fd101e 0x51e07980f9001e 0x10bc1d083510f71) (w 0x201c4c78abb06fa 0x3c07384f90f3a 0x3f440780f301f2 0x232c5678d2283df))) (q (q (w 0x2fc40c90230e1a 0x3540a381ef101a 0x203c1a088150516 0x3cc07c800f01fa) (w 0x7be8118b9a828f 0x206c0ae814712c5 0x51e01288111f52 0x51c3e68fb905b5)) (q (w 0x574145853d0682 0x77a012c0251022 0x21c7d1414784ba 0x15367d486de87e7) (w 0x2fc40684f916bd 0x81a2f1c819101e 0x27bc52382251312 0x1ec1848df70c36))))) (q (q (q (q (w 0x201c12f86d90bd6 0x178c2a6407b8632 0x5741a080fd0236 0x178e01280070052) (w 0x1ec40b89b90d19 0x7c03781431036 0x2fc3fb880d00e2 0x3c3a3881102c6)) (q (w 0x46c40c8813101e 0xa2c1a080cd01e6 0x1c2d4802902ba 0x4642f180fd004a) (w 0x46e7f9881080f7 0x46a03dc5e300f6 0x26ac00741438a9a 0x298c37681090a9b))) (q (q (w 0x334442853d02aa 0x5742f1c28b0682 0x192e0a1802500f6 0x1fdc03a85790a99) (w 0x464408874702c6 0x33444287ed02ba 0xa2c0a1864b0682 0x38c012c02500f6)) (q (w 0x38c407407b901e 0x2c744c781dc81c7 0x201c0b88933043a 0x356c589800f0b12) (w 0x7fc19b85711ce2 0x18d445f8573033e 0xa2c03d80fd0a6e 0x58c408407b82ba)))) (q (q (q (w 0x9c438f85d28287 0x3c0538b1d1036 0x15c403a868f0516 0x3f431a857303fe) (w 0x50c3fb802502ba 0x1ee01280e300f6 0x29b45788b6d0b49 0x3543a386ef00ea)) (q (w 0x142c15a82d703fe 0x4640ae828b1032 0x7760a187f700f6 0x7742a6c0f90eed) (w 0x5c412e81da83bb 0x67c0de85a5100e 0x1fdc15a82d70e8e 0x1ec08c828b1032))) (q (q (w 0x2004007407b8a9a 0x15e62b981ff0ae2 0x29b451b8b6d1201 0x3a3c2b981ff0dde) (w 0x15e400480850f7e 0xa2c0ee854d00f6 0x2bcc154407b82ba 0x9414580e30752)) (q (w 0x1b7a0eec07b0236 0x206415a8af31f96 0x77603d811b03ba 0x5c40c98a7d1025) (w 0x7fc15485890176 0x3f41d48573101a 0x46c012828b01c6 0x272440d454d80f6)))))) (q (q (q (q (q (w 0x68c40645739946 0xb5c2eb86cd039e 0x68e014828b056a 0x203c0d180f30ec1) (w 0x77408d828b0ae6 0x1ee03d854d1032 0x3f416d83f302b1 0x37143cb80968347)) (q (w 0x22422381530432 0x269a0eec4210a6e 0x10cc21a84090732 0xab405d8f2d0bea) (w 0x12e40ed81df02e2 0x1ed440b825f06b2 0x204c729880d0a6e 0xa540d1819f000e))) (q (q (w 0x201c0ae828b05b6 0xea429b80fd05ba 0x1ec811881901c6 0x57c3fb811b004a) (w 0x7741da41a3900a 0x1d520eec4fb09d6 0x10cc46090571f3a 0x115422883530cea)) (q (w 0x97c7d68125060e 0x8240ee87b5102e 0x68c19281ff066e 0x207416e880702ba) (w 0x57c3fb853701fa 0x38c1d4880d100a 0x408c40c811b004a 0xc6c40d412580f6)))) (q (q (q (w 0x298a092c805024a 0x90c3a3800f1356 0x46429b8159009a 0x3f414582db0c6a) (w 0x88c04981b682bf 0x4ec0c883d707a2 0x1d43a3800f076a 0x2cdc0268089021a)) (q (w 0x18d408c815902aa 0x24e07e828b05b6 0x24c28a83491169 0x29c0af81430fee) (w 0x2064071881d02ba 0x494012807b2046 0x14c5a283768347 0x42c0a7849f040e))) (q (q (w 0x1dc00781370222 0x151c4aa83b5138a 0x267c31a80fd0516 0x22dc1388222829f) (w 0x205c0818a36836f 0x6dc2f486090436 0x138409b82a5029a 0x40e03a8201100e)) (q (w 0x1cdc32484d51025 0x25540448153025e 0x2cdc0498103097e 0xa2c0a187f7029e) (w 0x38c07e82dd02ba 0x206c005880d024a 0x408c40c80250346 0x1824502400b80f6))))) (q (q (q (q (w 0x28440b409389fe 0x2c0af81ff0126 0x207407181a31036 0x408c012815d1032) (w 0x46403d82dd100e 0x193c4ea400b824a 0x10142ba84bf0692 0xdcc1ed402582ba)) (q (w 0x24247ec84ae80f7 0x24f440187071826 0x1c5449a4093981a 0x38e3598a2c8143) (w 0xe7481283050ea9 0x194c11584c1099a 0x40e20a865b04b6 0x293a092cb070da9))) (q (q (w 0x3582097c23d13da 0x26f460b414f8e1e 0x141406e415f97ae 0xd1206ec46708c6) (w 0x1c341bf41a38d7a 0x8662a38d4083bb 0x1fda12dc831121d 0x1c3c4b842a58286)) (q (w 0xd160798f8c866f 0xc321b9cc5512a5 0x13fc502430d81ae 0xdfe0b5853a86ef) (w 0x19821ccc0291aad 0xa45ef43d78e1e 0xfce384904087b7 0x1b2210c6290db9)))) (q (q (q (w 0x8ac113406d82ce 0x111e0148904844f 0x16a13cc62504f1 0x59c48f405b82ce) (w 0x6961c181a488cf 0x201a1c1c5df100d 0x9bc403426d84da 0x61e0c3880684df)) (q (w 0x201a0c2c185100d 0x176c40344af8bba 0x13ae2ea880689ab 0x201a170c2e1100d) (w 0x9a4403427384e6 0x99e133880684d3 0x201a0f2c1e5100d 0x194403406780ce))) (q (q (w 0x62e0c5880680cb 0x201a16ec2dd100d 0x6ec40341b98372 0x7060e088068377) (w 0x201a0dfc1bf100d 0x63c40341898312 0x6f60de8806831f 0x201a27dc96d100d)) (q (w 0x7dc40341f183e2 0x7ce0f9880683ef 0x72a0e6c1d10399 0x7440e741cb83a2) (w 0x66e0e8819a839f 0x6720ccc1d10331 0x7442f3419d83a2 0x15360e885e48a77)))))))) (q (q (q (q (q (q (q (w 0x1a22b9c1d10bc1 0x744175406983a2 0x7460e88df485d7 0x20b22bcc64d0b75) (w 0x6342d145a58c9a 0x174e12081ca8b77 0xf22eac4d50b75 0x2a418d80cb19aa)) (q (w 0x3cd44f4829702f6 0x2eac26783590b56 0x176e38b8a6a8153 0x164a076cb9101d9) (w 0xaf416082850462 0x1a941968d390632 0x9b4033809e8b27 0x72c275407380e6))) (q (q (w 0x18cc34085c30b96 0x3544d545c39a32 0x190422345dd8d0a 0x5243d745df8686) (w 0x52606a814111ee 0x15c446186450fd9 0x158c3aa45e181aa 0x1a94269851f0aa2)) (q (w 0x9bc13482068ac7 0x1dac00181808bcb 0xc44399872f01de 0x6bc15086b1060a) (w 0x9fc15d823d057a 0x2a5c1d983b48303 0x6be24a87170796 0xa8630183670b4d)))) (q (q (q (w 0x27321e5c085039d 0xac0cc45e78c3e 0x8e01180688057 0x306a2fac75f1035) (w 0x192630689af0312 0x11aa325c0d712ed 0xe32327c50306ce 0x2ee4381438d8876)) (q (w 0x3f445ba861b0cf6 0x330467046618352 0x16040c78a308d1b 0xa641c9418f83ce) (w 0x296235ec3af1a66 0x67c61146cf86da 0x187456b859d0a2a 0x107620e848c8b3b))) (q (q (w 0x1b766638be91b79 0x1b967388cfd001d 0x171e06d8b690b8d 0x1bae670837516fd) (w 0xe0a2cec0fd0b39 0x1bf674b8cbd03a2 0xf4c4708ebb0221 0x2406e837107a2)) (q (w 0x3a5c2ec843b001a 0x10ec34640dd8e22 0x72601381c88223 0x382c16a8241039d) (w 0x7e2120c29301ee 0xe0c6c841f984de 0x42c045800e8527 0x22e0aa81590212))))) (q (q (q (q (w 0x8240b9825719d1 0x1bd60c686f48d1b 0x6e00e801b122d 0x95c603857f1c85) (w 0x6a45c18882803b 0xe0c6c74731833e 0x1d460328c7c8e8f 0x1ef23afc32f13b1)) (q (w 0x2a8c247476187e2 0x305424f848c8ee7 0x283c67843938726 0x1dde2be879f183a) (w 0x1dfe4a48503179d 0x1e0e0bc88fd2069 0x2c8a3b9c7610ee5 0x26da3c9c4eb0376))) (q (q (w 0x14cc58a47978352 0x15ec65a86688f3b 0x13ac31b879304d2 0x92612488f28cd3) (w 0x13540c687fb1a95 0xce01981988f5f 0x1c2e841999f3e 0x9bc33847b98c02)) (q (w 0x169a338c4d50c0a 0x35fa3ddc4d5031a 0x1eea3dec5350fa6 0x5f23dfc9490c06) (w 0x1f1e57288eb0fba 0x1aa23e6c5cd0fc9 0x1f763198bbb1316 0x18440ca836b160d)))) (q (q (q (w 0x1c041fd87bc86d7 0x14d421d84910aaa 0x1b3422284648fcb 0x204c2f4879e8ff7) (w 0x1bfc35c83b4900f 0x234c73b482d931a 0xdd430d80e71063 0x6a479787970582)) (q (w 0x22ac40a48438a6a 0x172c0288e7690a7 0x1a0431988d30b86 0x19b22e1c5351a32) (w 0xed442ac4250c16 0xed2442c5c30712 0x21c1e548ab98d2 0x2a5c59888aa8797))) (q (q (w 0x21345ce48ab8922 0x6243028cd29197 0x27409f809491c7 0x186c6e68659049a) (w 0x1d41368222827f 0x6242d048f58312 0x6142c448fd8c1e 0x243e0c582aa920b)) (q (w 0x247e2a483411ccd 0x24863fc837513a5 0xe4a493c0fd123d 0x123434583fb00a6) (w 0x15241a084891456 0x1a3c24f86b3125b 0x202c347872101fa 0x24d634787210062)))))) (q (q (q (q (q (w 0xb740de80ff117d 0x241616e890481ff 0xb3648281a70599 0x24f605f84cf12f9) (w 0x15241a080fd03d5 0x2536405893503d7 0x25344b6c03112f1 0xb3635982cc92e3)) (q (w 0x1b824becd010759 0x67c55646e185ba 0x219c16980e706fa 0x24f41a088ff10da) (w 0x253440d800b10d2 0x25c416e828b059a 0x17fa166c9351016 0x179c107857d060a))) (q (q (w 0x128c3b18bb30c3e 0x1bdc20a8cbb0abe 0x281a107c27f191e 0x37944d881810b5e) (w 0x323c20a834d0692 0x283c565476384fe 0x6042be83591012 0x219e11e827f191e)) (q (w 0x9d6060844d04e9 0x22da434c20d1f21 0x23c41f586530bd2 0x32ec2af84a3097e) (w 0x105405f868f0dee 0xd2c5b38de4926b 0x23da1a5c6b3064a 0x83c40a493d84da)))) (q (q (q (w 0x1d8c40a420f902e 0xc54236820f102e 0x2044166896d101a 0x1b6449a881a841f) (w 0x399c22b88f68ec7 0xab24a6c549091a 0x1bb4007827d0316 0x18d407380fb057a)) (q (w 0x399c49e894c92db 0x1acc1a5854912da 0x46c152881b101e 0x1a3c24f876302ba) (w 0x205c05f82cd041e 0x355c4b68c628697 0x25b424447638df6 0x46c1a487630d06))) (q (q (w 0x271c2af880f0a2a 0x1c8440b84cf082a 0x1a3c24f834b0d82 0x83e05f82cd041e) (w 0x17fc3aa83e511d5 0x186c3298f5f078a 0xc94193832b0e06 0x2032166c4a30a2a)) (q (w 0x3274243420f841e 0x1bfc38086831abe 0x83e10788108697 0xf162f483510f75) (w 0x14c4071c0e30769 0x83c4078707173e 0x1d8e05f868f093e 0x3f42a48def1259))))) (q (q (q (q (w 0x24b63b1897891d7 0x204a49ec00b1015 0x3cd47998f19078a 0xf8464980bf11e2) (w 0xf16267855f0ab6 0x12a447b865f0e05 0x16ec3dd87990d02 0x4c232fc4d50a92)) (q (w 0xd4475084550176 0x646794131899e 0x27a42fc8a0f0f77 0x3cd41d5857d19ea) (w 0x197c40983591756 0x57408d88150262 0x1b6440d84cf078a 0x2fc3b1892d101e))) (q (q (w 0x83e408880d041e 0x282427f83f50ae9 0xf1629a87090e8a 0xc5410783131fed) (w 0x179c3628e548e8b 0xfcc4034763998a 0x206c38486b30da2 0x39da403c20f102a)) (q (w 0x399c0ac86831a22 0x3c640f4492d8a6a 0x1d8c01b8e7283d3 0x33123b1c0bb0dda) (w 0x3ccc22787ad0cf2 0x3adc64783510f12 0x1b143b182ad04fa 0xc6c184880503d2)))) (q (q (q (w 0x2aac0d3880b0632 0x20547ad8813031a 0x3ec49641e9902e 0x201c3a281e88ec7) (w 0x201e1cd845283d3 0x1b5a0f4c1e91019 0x1c3c5cf86091ca6 0x81c17d894e929b)) (q (w 0x2844a6863b076a 0x18ee4478a09173e 0x2634293494d9036 0x2fe440d45278e1e) (w 0xed24b8c1e9129f 0x107c6be49898112 0x13540c683c9076a 0x317c32f43c98e1e))) (q (q (w 0x265e0c2826f0c0a 0x38724ccc6e11015 0x158450786c50f76 0x2eac79a857d0f3e) (w 0x12a2362c81306b2 0x205418c86c5132e 0x1d1410781e90e1e 0x203405f880f12e2)) (q (w 0x54009891683d3 0x3dc2009c01b165a 0x59c48f401b84c6 0x83e40587f701fa) (w 0x1b1639081eb1015 0x23d23a2c72103d5 0x6140fc47bb8c1e 0x37dc046865a83f3))))))) (q (q (q (q (q (q (w 0x1a244fc408d9e32 0x23d62d385a106a2 0x40c01a49718bd2 0x202459681038e72) (w 0x217c42c885b13e2 0x88c1e6842c8e73 0xf3603a809f07ee 0x10b67ce832701a1)) (q (w 0x10541ac81030749 0x205c40888130026 0xe960f387390207 0x267c3e286490769) (w 0x20144aa86b30a92 0x213c18a83131036 0x40c0f483a50b02 0x254c40741039016))) (q (q (w 0x40e08183a5862a 0x206c35989551435 0x213c18a8313100a 0x19262c081e71c3e) (w 0x281c1ba80fd1239 0x127c40b8813082a 0x20440f4868f0c92 0x922081c5990206)) (q (w 0x34a44bc42498e12 0x40e0818313100a 0x18cc40d87071649 0x40c18a81e90c93) (w 0x213c23a41038b32 0x14d468c86810fba 0x266239cc6130e1e 0x29c169485f8206)))) (q (q (q (w 0x22ea4cbc1bf123b 0x16842d185e906a2 0x26ae2c0818d1333 0x379c103828d0555) (w 0x1604468818d0f26 0xa3448049b189d6 0x5fc7d28062936f 0xdec1f385ef1ada)) (q (w 0x102400a8a07204a 0x18c21bdc35907be 0x194c812825512fe 0x133445b85e90cb6) (w 0xe1a2f7c68f097e 0xa5c2d58e5b06f6 0x281c5ab85ef06b2 0x16a42f7c41506b2))) (q (q (w 0x1b640f3881308da 0x18c640d8811102e 0x110448985df040d 0x213c4d783b50a7e) (w 0x14fe2c0818d11fa 0x11b42d486d90bdd 0x14fc4088813102e 0x206c0f481030c62)) (q (w 0x2046e5840a8a7f 0x27a040cb8909a2 0x27e0b3807504da 0xa6c205c1e71355) (w 0x14fc267810303d2 0x1a043e2453f9022 0x101c01e45ef8f26 0x27a421a83870636))))) (q (q (q (q (w 0x204c1ac8bab052e 0x102c23685a9099e 0x14fc0818649099e 0x6ec0fb403d83d2) (w 0x20420fbc4eb04d2 0xd04169403d807a 0xf42cc4269837e 0xe1e38488f2807b)) (q (w 0x70403280fb1fdd 0x92440d453f871e 0x1702318c1e9007a 0xaec15f832501ce) (w 0x9f4342868b033e 0xdbc01382ad03e6 0x379c1e986170436 0x79c0c685a10b46))) (q (q (w 0x204a324c1e90b02 0x5fa0abc81702ae 0xc641bd80190fc6 0x17ac4e082f31176) (w 0x192440b881306b2 0x14d4124863110be 0x203c01e810303d2 0x2fdc0714019817e)) (q (w 0x7944d840e38e1e 0x7963098b830792 0x15940ae81370179 0x88417d870f017e) (w 0x199c2f28ddd0d5e 0x109452e898b0fba 0x206c0f28c71076a 0x184c387873901c6)))) (q (q (q (w 0x7a400c863309d6 0x66406803d0206 0x3de4289842d0035 0x9b409c403d84c6) (w 0xc9c10a80d081c7 0x32fc00d855d1f3a 0x58c131841b1ef2 0x30e42f289068207)) (q (w 0x18cc29e8a47160a 0x4e6387861309d6 0x796376895509c1 0xd0c04382670495) (w 0x3b3a0ddc6410376 0x7a6100833f1fbe 0xb5438181e31b85 0x23ac40541e385b2))) (q (q (w 0x78a125c68f093e 0x13347e941e383d2 0x16b430f81e98982 0x10547898de50cb6) (w 0xb7c1a082fb84be 0x6436086b310f6 0x92c43b80c710fa 0xbea125c979018e)) (q (w 0x1acc3608edd064a 0x17fc1d389ee85f7 0x8f41888bff060a 0x25ec30d8703064a) (w 0xbec20a8de50cb6 0x1acc36086d90a92 0x64125825f018e 0x31e40888170062)))))) (q (q (q (q (q (w 0x39c1ba8deb0dfd 0x3b742d88f2f064a 0x31e06389788497 0x23a0f1c68503c5) (w 0x138c0ac8ccb0796 0x1982047c0fd123e 0x1224246868306ea 0x3060608a4a85f7)) (q (w 0x14c3818c630725 0x122424686830d16 0x23e1a0808e867f 0x202c40d85351d21) (w 0x24b21bdc315018e 0xc9407382fb0ada 0xdec76e85b10496 0x205400c80c70a6a))) (q (q (w 0x92e12181ce818f 0x3a063c0c70b31 0xed40878e5d071e 0x28aa087c3b50d72) (w 0x3794405861b0a92 0x202a17dc01904be 0x1acc17d437b81fa 0x170217dc68f0d8a)) (q (w 0xd0462388fb0d16 0x1acc175854901fa 0x216400c80c70d1e 0xbec42c874505f6) (w 0xe244aa42fb8d1e 0x72c2f485cb0daa 0x379400489910c36 0x1a3c24f83cf082a)))) (q (q (q (w 0x160400c825f0d66 0x152440288130f8a 0x640638313028a 0x206c35982fb0562) (w 0x51640b8811062a 0x186c12f89470ca9 0x1c247208a091ca6 0x206c00c8145018e)) (q (w 0x31e2cc8817062a 0x6a43308cab1f29 0x20bc5a941459dc6 0x222c17489e9052e) (w 0x10540f684bf028a 0x7b60b0825f0d66 0x51432d84c115b9 0x19841bc841503b6))) (q (q (w 0x16140d48cab144e 0x202c49a81ed102a 0x1b646f2861b1456 0x6406386b304be) (w 0x51640d85491022 0x7b63598b490031 0x1fb42b8849f079d 0x2c08d8ddb0bbe)) (q (w 0x31c00c868f03da 0x206c4088549028a 0x7b62678484828b 0x232174cec91b55) (w 0x3b8c3108015124a 0xc6412f879705fa 0xd24405881505f7 0x5140f6800b0612))))) (q (q (q (q (w 0x5121d3c0c70032 0xe476443c983da 0x52c5ee81df0582 0x27bc2f888f10342) (w 0x35cc4c8855907d6 0xc6420a825f099e 0x1b640b083090692 0x24f41e443cb88da)) (q (w 0x16a41e543cf818e 0xf241e78019028a 0xbea0a2c0c7074e 0x1a3c3a242fb8612) (w 0x2b8c15643a78d82 0x51440840d581aa 0x18fc1c48830828b 0x1dec40943c98a6a))) (q (q (w 0x206c402800709ba 0x17f46f343cb9016 0x195a20dc467079f 0x1bb400786150bc2) (w 0x14d40478018885b 0x178a047c80b028a 0x514047880b01fa 0x9241e544e3818e)) (q (w 0x138c0638145011e 0xc943b1842c811f 0xbec1cf863502e2 0x205440d815705fa) (w 0x15340a283c5018e 0x6404782b11bb6 0xc9442142fb8d1e 0xc6c40d8709111e)))) (q (q (q (w 0x5140478815100a 0x78217dc2fb0032 0x5c405d8d73100e 0x1c0c48082a90c36) (w 0x97c341868b085e 0x37e37680de83c3 0x1bcc0b88b3b0b95 0x97c34581e11202)) (q (w 0x29d403a809683c3 0x12c02880450ad6 0x784489848b090e 0x43a022c38f0a6a) (w 0x14d41e48b8705ca 0x160402280de8097 0x2407d804a808b 0x15e43fb80df008a))) (q (q (w 0x31c36c8ff902ae 0x46417d81450a9e 0x6404782b11bb6 0xa344b940458d1e) (w 0x2b7c472893e8097 0x92436f405184c2 0x1160a282fb008a 0xc9444781fd1035)) (q (w 0x1140ae825f069e 0x2852022c019028a 0x205a047c1930c1e 0x11605f880f008a) (w 0xcfa063d0151f1d 0x114406410f893e 0x150c086805a808b 0x55e026824a828b))))))))) (q (q (q (q (q (q (q (q (w 0x12940f0c65103bd 0x2c1a741fd8572 0x206a125c3150493 0x2f4440d42619a3e) (w 0xb96022880f0573 0xc5417dc953064a 0xdae1b5800e867f 0x23c40ef839b16ad)) (q (w 0x156c60783e1045a 0x2c2af83191926 0x6436c83091016 0xbec19f846d099e) (w 0x3f4217dc8110b32 0xe6c1cb855d07d6 0x3041a484531856 0x1e2c6d38915086a))) (q (q (w 0x6a401c81db02e6 0xcac1938ee30b62 0x1120b9c27f2002 0xcfe19282b98572) (w 0x157a187c30f1cd5 0xe3e649855b1396 0xcac193878b0692 0xcfc18c8397899e)) (q (w 0x2a4022864d05f6 0xcfe00c833f062a 0xc9c3c08d93061d 0x540b982110656) (w 0x98477181a903b6 0x11432686d912a6 0xcfc17d8019064a 0xc54054839682e7)))) (q (q (q (w 0x193417d81730632 0xafa0b9c019008a 0x21da108c2870146 0x1144a9888717a2) (w 0x186c59e888284c3 0x1a8c339870307b6 0x76c00a830e857f 0x220418a873103be)) (q (w 0x84219fc019008a 0x10d422983df03aa 0xcfc3a483590ac2 0x640b9832504c2) (w 0x294256421185f6 0x14a476087550866 0xc9c36c831b0422 0x15fc3e5875b0656))) (q (q (w 0x152415f833f1756 0x5cc13088770d82 0x29617d8019064a 0x5c79d901513b9) (w 0x98400c833f014a 0x2fc0b982fb064a 0x29418c8260814b 0x206a052c32502e6)) (q (w 0x8461928173911e 0x3eac42b4261814a 0x98605280bf04c2 0x1b1c25f8f7d131d) (w 0x60c3ba87df0bf6 0x8b40ed81df002a 0x1b6418a8309181e 0x1a8c13080190c9a))))) (q (q (q (q (w 0x1bfc35c83b5076e 0xc944c6870f0a6a 0x2c0a0c1c045014a 0x8b456a82bf928a) (w 0x60c3608309181e 0x1ae430d8633076a 0x1b6429a86ff0e02 0x114052898d0e1e)) (q (w 0x2f20c1c261064a 0xc9429e8527128a 0x294022870f017e 0x20a205ec2610306) (w 0x24040c989f70df2 0x2f1436384bf1bb6 0x10941db864d0d1e 0x60c5a382be8307))) (q (q (w 0x206c15883150636 0x1a1435186b9076a 0x1c0437f861b0c66 0x1c3c44785351602) (w 0x203c00c8045131a 0x2f419283270656 0x2c0205ec0a5017e 0x824407870f0a6a)) (q (w 0xc9405280bf017a 0xc5449e40a5808a 0x2941a782e5017b 0x32ac1744183817e) (w 0x31c77181a90072 0x127c2444261899e 0x98440a83db0d06 0x133c06380b901ce)))) (q (q (q (w 0xc6c18a86c10d1e 0x60c05280190572 0xdd40738dec857f 0x1e5c4a882c10c36) (w 0x1cc444042e58352 0x2402174c1db0ac2 0x1a1417481711bb6 0xafc172888307b6)) (q (w 0x1b0415880450d1e 0x29400c82b9062a 0x218a0c1c5490306 0x23dc60682b98682) (w 0xd3a15fc183008a 0x2f605282bf017a 0x174a15fcbf90089 0x204a172cb8311b2))) (q (q (w 0x98440a82e50152 0xc540b082b1008a 0x641a782bf1036 0x31c05c8549014a) (w 0x60c15f881b099e 0x2f605e80a50032 0x76c13e81710559 0x2f605e88108307)) (q (w 0x30347158ab10769 0x9860228707126e 0x2f605f80bd101d 0xafe02287070951) (w 0x206c15f82611049 0x82405f8319062e 0x18ec15c40bd817a 0xb3c05e804502e6)))))) (q (q (q (q (q (w 0x14d4387882c82e7 0x376c499890084c3 0x12fc34286bb077e 0x107c31c83370df6) (w 0x39e4130839f076a 0xd3c0ae800b15fe 0x64022870f0d1e 0x5cc18a85350d82)) (q (w 0xb7a15fc0a5017a 0x5cc18a82bf0492 0x25340224173814a 0x39e44154249817a) (w 0x1c3c38082610c66 0x1d841da42bf8a6a 0x80442a821f0b86 0xffc48089330336))) (q (q (w 0x346434286bb1bb6 0x1c3c319861305ca 0xc6c15f88150a6a 0x1a3c4218249062a) (w 0x57415880450e1e 0x6405e8173069e 0x2f12052c599014a 0xe3a05eced31cc2)) (q (w 0x133c184878b069a 0x3f42a4810e82e7 0x253c022410f8d1e 0x5cc18a80a8843f) (w 0x92612b824f0153 0x92442c8341021d 0x1143268019043e 0x24c40d410f814a)))) (q (q (q (w 0x93c12b80a9008a 0x2fc08782df10ee 0x294022864d0032 0x2a610f85988127) (w 0x11432682490149 0xa1405e410f8032 0xa1476086770cfa 0x1e5c4a882bb07ce)) (q (w 0x95c11481a9068e 0x307c79a87ac817b 0x6a400e80bd1756 0x1934054810f1106) (w 0x6404980a5008a 0x8341278172803b 0x11419d881a8127 0x76408810f003a))) (q (q (w 0x16ac79a81d91e21 0x2f65d5824f06b2 0x1c3c31986131109 0xc54054410f8402) (w 0x88c03a87f682e7 0x181429a883712c6 0x9740b9880b07ae 0x294126870f0152)) (q (w 0x204c00c801d008a 0x1fdc161880482e7 0x11405e84bf09ba 0x7405480a504ba) (w 0x5cc00e85350032 0x20541a38842817b 0x6405e80450e1e 0x66a0b9c01d014a))))) (q (q (q (q (w 0xc546ed890107fe 0x346408785cd0d0a 0x93434781730e72 0x6405480450e1e) (w 0xac400e8535014a 0x664068599017a 0x1c3c30987cd0769 0xf4c547401d8c66)) (q (w 0x1392052c50108c6 0x1cec3e080631e7e 0xb344f684f30626 0x4c3608449102a) (w 0x128c00c86b31bbe 0x2a620a855f1976 0x105405482830235 0x2a640b80190d66))) (q (q (w 0x141421d8d5900d9 0x202c0548810817b 0x274c2d78e448153 0x194c3db87f90f2a) (w 0x95445b85e90bce 0x128c1668e23069e 0x1a3c65d855f097e 0x6435986c10892)) (q (w 0x2f44a4410f882a 0x46c4c988c900de 0x377c3fb810f02ba 0x643598817102a) (w 0x1a3c390880b0152 0x43a05ec8110a92 0x64054878f1fe6 0x202c40a8817017a)))) (q (q (q (w 0x320c1a886468153 0x130c26b88f1100a 0x32ec2af8f81097e 0x11b400c86d9062a) (w 0x9b451b410f882a 0x2241fa88f702e7 0x7666ab86ff0df6 0x8360328067001d)) (q (w 0x23dc0a6826d1709 0x16c106813f0e02 0xa9418a847d0c6a 0x1524087815d0236) (w 0x205c20a80a91036 0x323202dc0bd0032 0x1d02054c64706a2 0x16c40840bd8452))) (q (q (w 0x2e9c62c89d280b7 0x112408c80d70ff2 0x2ef2087c95d0876 0x18c409873d1b5a) (w 0x123c5d380111c92 0x2cb41ce83750702 0x10ec0878bcf06a2 0x157c25f8cbb0946)) (q (w 0xe4a031c817082a 0x3f41078bcf0532 0x18c1ee8c8306a2 0xac4347855f097e) (w 0x377c20a88150d82 0x1b843598019102e 0x18c0ae892680c7 0x1a3c39085490d66))))))) (q (q (q (q (q (q (w 0x204402d81eb00b6 0x2e7c497880280b7 0x16c4bc806398ea 0xdd43e3410f8032) (w 0x17e407d848f0612 0xda42c78bb3001e 0x204c323857d06a2 0x18d41da87bf0a06)) (q (w 0x6421d86d900de 0x1db43f0413f8c9a 0xd442be817d1932 0x1b6472486471026) (w 0x536008801908fa 0xc6432f87c71025 0x3c0a6845d0612 0x122424783750716))) (q (q (w 0x206c326843b0db2 0xf7431a801900c6 0x1c0c34282ac829b 0x3ec007818b0292) (w 0x18d409f8639029a 0x206c18d880508fa 0x1d4209fc01900c6 0x4cc1da800f00ee)) (q (w 0x100c1c5800e829b 0x18e421180891372 0x2cc0378273029a 0x4fc0ae811b054a) (w 0x6402d810f102a 0x59c0a6410f9022 0xfec7128978827f 0x10ec3de80190aaa)))) (q (q (q (w 0x258a0bec0190922 0x6440d81eb88f6 0xa2c16e890e841f 0x5f4107421f974e) (w 0x1ef42aa83fb1c4a 0x6421d805b0922 0x5f603388ec80b7 0x20120f1c1e305a9)) (q (w 0x157a107c31300da 0x83c25f85050236 0x10546ef87f70a7e 0x643598811102e) (w 0x1e82111c97900b6 0x23744da8325033e 0x18fc1c4848f01ce 0x25e2127c0190876))) (q (q (w 0x10ec2488a77070e 0x88e00c822300b6 0x41c1a884a31415 0x20145e78cbb0abe) (w 0x351c0f286cd0236 0x10546ef87f70bbe 0x1acc7048811102e 0x16c21d86d908da)) (q (w 0x1fda083c0190446 0x201401e893100da 0x204440582090636 0x10ec2ef8d471616) (w 0x1c8400c805b0b52 0x205c083881b0d1e 0x1b340c282ac807b 0xaf413e8d5911ee))))) (q (q (q (q (w 0x111c247832501ce 0x202c01e863f0712 0x64111805b0876 0x3c06d821e807b) (w 0xb7407f8e0b117e 0x29dc3fd4107837e 0xf421d84910fa6 0x6402d8223020e)) (q (w 0x16e1ee83b4807b 0x64083c0631035 0x27820f2c03d062a 0x18cc1ed8c110f26) (w 0x213c03e83b4843f 0xab42ee868907b6 0x201431a806f001e 0x10ec6a386cd0636))) (q (q (w 0x291c10381850032 0x18c27585ef0c66 0x43c40d8019007a 0x6401e806303ca) (w 0x43e06b8e4880c7 0x1ce20f2c1410fc9 0x2ba445581e509d6 0x6401e80630e1e)) (q (w 0x16c462d8660807b 0x206c359880b102a 0xc5401e80190876 0x1fdc6a3820e80c7) (w 0x3824359843b1bbe 0x206c00c8063049e 0xc5440888171016 0x10547918d7280c7)))) (q (q (q (w 0x79601e881b0d66 0x205a0f1c0fd03c5 0xe9c408806303ca 0xc5400c810700c6) (w 0x79622b8d5a80c7 0x97c40f811b1235 0x1acc40b8ddb082a 0xf400c80631036)) (q (w 0x83e00c81070d1e 0x105412f800b1235 0xf440d88170d66 0x18c1078019020e) (w 0x11f455486fa820f 0xc6c6b988050c36 0x646ed8817082a 0x41c360872100c6))) (q (q (w 0x2a2107c68f007a 0x157c2ae84bf0986 0x3e0400c86d908da 0x59c4dc81328153) (w 0x3c07d8f988447 0x1fdc0b384ed0446 0x18d421d8405082e 0xed40248d78849f)) (q (w 0x3c07d8d59091e 0x57415287230446 0x18d4037824f0152 0x6421d831b100a) (w 0x83e107810700c6 0x1c8420a8d750e01 0x2a2111c68f102e 0xc6c4028223049e)))))) (q (q (q (q (q (w 0x83c053803d0016 0x41c00c80630d82 0x84446e40639022 0x18c57480e71016) (w 0x1982054c3150032 0x1a3c6ed88151552 0xed41ba8a771016 0x1b3423284e91a66)) (q (w 0x10ec24885550fa6 0x6401e80630152 0x152403180190752 0x18e61e8cba807b) (w 0x32ec2af84cd03e9 0xf420a880d103a 0xd3c1138f088153 0x205a083c3111ed6))) (q (q (w 0xa7440640a98152 0x84601e881c841f 0x94c18e867701d9 0x1ac41ad8359069e) (w 0xc446f18f6b060a 0x2d6c1d68275020e 0x4ba076c55f0dee 0x1cc0074107865a)) (q (w 0xdc4058b371d66 0x1fdc4fd810702ce 0x3b420284170aa2 0x30f428f851508da) (w 0x1bdc61f87a50ede 0x19342a7868f093e 0xd3a039c2110152 0x1eb460b8f6b1726)))) (q (q (q (w 0x2d6c2ae84070622 0x84403980a98dee 0x1cac051831c80e7 0x2764c4809c81db) (w 0x272039c0731019 0x257204ec1671af2 0x108c1da407380e6 0x9cc6bc809d025f)) (q (w 0xd344d086d6813b 0x219c11a8bd28447 0x26cc196803f0dd2 0x2f1c13f8d51047e) (w 0x205c38f8222807f 0xc5440d854f0d1e 0x29ea113c557097e 0x19c1d1800f06ea))) (q (q (w 0x89c04e805900ca 0x155c2a9803f1016 0xa94236815d007a 0x153c18a881b133e) (w 0x27c24d8c52807f 0x123410682010406 0x156428a8eb3166e 0x1a3c40b871f082a)) (q (w 0x1be2101c54f007a 0xe842148fb706a2 0x25541da84eb037e 0x29ec6968cc306ea) (w 0x194033800f0886 0xdec101809d00b2 0xfc6fd81071016 0x127c152881b133e))))) (q (q (q (q (w 0x153c236868f062a 0xfe039821102ba 0x80e19982350dd1 0x2032113c3111ec9) (w 0xd24374403f807e 0x1cc01f8ff2849f 0x76c2d7839c807f 0x16842cf817106a2)) (q (w 0x94e2a38b3680e7 0x17a403986810da1 0x26446b9871f114e 0x15342a7825f062a) (w 0x228420a889b0d1e 0x2052039c03f007a 0xfc40b825592c2 0x94c1da407380e6))) (q (q (w 0x94e306860f133e 0xa0e44d8f131125 0x2584445871f0f05 0xa7601e854f0d1e) (w 0xc5444c8f131121 0x2254789888c8577 0x1cc14182bb053a 0x3f4a039c03d007e)) (q (w 0x16144c88d730c46 0x1b0420a84c1099a 0x17412f88e68507 0x30fc73f89fb0c36) (w 0x37ec2ac850d0a32 0x10542c085850b52 0x1b042368283053b 0xa0e039803f0422)))) (q (q (q (w 0x264431181e90539 0xc5420a8585207a 0x1cc236803f0506 0x1a0c36840738422) (w 0x1ce039881683d3 0x9d43398dd31855 0x5e44b289bb0b56 0x1c7c3c188128507)) (q (w 0x1cc2a7803d0d1e 0x2c34141429d807e 0x105414e83151122 0xa0e0398211007e) (w 0x16545ab82151401 0x5e41ac85ab177e 0xfc141888d062a 0x1d52039c0730422))) (q (q (w 0xe8c0a583e50466 0x24414f83050622 0x18420b85130dee 0x58c12e8f970c5a) (w 0x28e42a390208123 0x59c07e84230112 0x73c02a8d5a842b 0xb5416b8515067a)) (q (w 0x15634186851f5e 0x147c2a985671855 0x13041888a8a8467 0x2a45e3824f099a) (w 0xac09242838466 0x4ec3408ea11512 0x5e42d5402b8daa 0x211407880ae824b)))))))) (q (q (q (q (q (q (w 0x1d5411886770972 0x93c4d4858d1bc6 0x301c3d181050622 0x1d743ab82750fce) (w 0x130461587ad0f22 0x2a42ab8bc7099a 0x41449440af8466 0x1ccc3ad872b01e2)) (q (w 0x1e141ad844b00ba 0x18ac1ce83a30f12 0x3c6188824f07ce 0x9d41ce83491ee9) (w 0x155c05780f1089a 0x133411980a9178e 0xde454840af8982 0x2ba078cf310c4e))) (q (q (w 0x2be08c864d0506 0x85402a89550da9 0x1fdc40d88130c02 0x1a3c18a809105d6) (w 0x1a46bc410581fa 0x9c41da845b032a 0x17344d68167133e 0x1fdc81385810642)) (q (w 0x3f4082881b1026 0x1a3c18a809105d6 0x84440580af024a 0x2574039846d007e) (w 0x228409488a680e7 0x1a3c38f84cf097e 0x155c1d140918a9e 0x74c784834f1eea)))) (q (q (q (w 0x26cc119823f03aa 0x11b40489039065a 0x29fa048c4cd007a 0x75405489810aae) (w 0x8cc11f82830dd2 0x84481c832d1366 0xfc23680910c9a 0x24626684c100e6)) (q (w 0x11b41088dfb020d 0x40a2039c0730122 0x24681c832d13da 0x2a631282511bc9) (w 0x2062057c8211031 0x12fc057410585c2 0x2edc0f140af903a 0xb8443188a70572))) (q (q (w 0x2bc45188630596 0x242a083c4cf0892 0x4964be8de50c4a 0x17a43aa86230ca5) (w 0x6e410386d50412 0xb5416c86850522 0x4a61978329064a 0x130441d83050249)) (q (w 0xa440a4125899a 0x12fc0948124832b 0x3f420a84cd0982 0x205c08282b1020e) (w 0x4a625f9050820f 0x1c403a88f70115 0x494196880a8117 0x2be40b8107015e))))) (q (q (q (q (w 0xc4449b805b0ea9 0x2760b3809c80b7 0x8941828fcd00b5 0x2bc40c871111c2) (w 0x16e25f84c1099a 0x290c1398215027d 0x41e1158758815f 0x1c441c18ea70d31)) (q (w 0x49640c805b08da 0x1baa02dc05b1019 0x124c1b3881301f6 0x1ba209fc029102a) (w 0x297c170880b065a 0x187409f8371095e 0x4fe28a8029102a 0x3414140881720a2))) (q (q (w 0x10ec72b83030926 0x12fc40c812500b6 0x3a5a092c20f00b7 0xa6408841d38706) (w 0x124c6208d051096 0xa409281d58876 0x16e25f805b1032 0x25e2092c1e70b41)) (q (w 0x12bc34d405b80b6 0x83e0ff899483c7 0x2062115c5471915 0x3740884231832a) (w 0xcc2cf411181fa 0x180465886811a96 0x12fc01481d48067 0x754189882283ab)))) (q (q (q (w 0x2584094881a83ab 0x8e40e64129902e 0xc54094805a8467 0x31aa094c2311032) (w 0x8fe439830306a2 0x93e14080dd0df9 0x203206ec0dd0501 0x8fc2368ea7049e)) (q (w 0xc5440c8129097e 0xc0a11fc23100b6 0x21cc4488e570456 0x124c06e424f897e) (w 0x124c672886a81bb 0xbd2128c6fd03a2 0x1764658900301fa 0x94406e886b11d2))) (q (q (w 0x1934127871111c2 0x16c18a88190252 0x3a5a06ec23f097e 0x3740ea423f8bb2) (w 0x176401940dd9032 0x238410088130e22 0xce40d84bf0e22 0xcc4b2844d18d5)) (q (w 0x2064118812901ba 0x11d2019c05b062a 0x20cc1cc405b8766 0x77429a856f08de) (w 0x40b436e40dd8e1a 0xbc1e64129865a 0x1d44084820d001e 0x8040b384e1026e)))))) (q (q (q (q (w 0x2042017c07504da 0x20cc36940338066 0xce41a80328213 0x36014800d0481) (w 0x11042a081e5166d 0xcc4bc41d582ce 0x125401480dc8067 0x23f40dc820e81bb)) (q (w 0x16a0dcce2905b2 0x14d406e856f1912 0x257202dc4950e1a 0xed2019c8190066) (w 0x14dc0b48945142e 0x79635a80dd8e2a 0x27c22b89df0419 0x3a04fcb3704da))) (q (q (w 0x25141da420f80ca 0x9060b483370e1e 0x11fc3c6879d0769 0x184c298424f8e2a) (w 0x53c58b8425076a 0x34445348096829f 0x9d6133894a84a3 0xa0e44f84cf10dd)) (q (w 0x21d2148c9431019 0x63c00742999092 0xd520c7c43b1a8e 0x149214ec52d0a66) (w 0x39ec11b429f86f2 0x1fa117c333045e 0x99c495407f8b0e 0xbc59b8547029a)))) (w 0xbe0b38505133e 0xed2057c99f015d 0x14d8efe 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,30829637780736124196659219),(3,127008962437172),(5,12281348129),(6,9187446923794593243177),(9,508960087898234885),(11,37936372719621),(12,17114497145),(13,62129789739025),(14,9408924972111030395086),(15,139102516093015),(16,572019281996030039),(17,81922811281449),(18,633893310382394418246206496801),(20,2040039),(21,42041622582407463009726069855901622313),(23,348491185430740651552598874525678810832936),(24,16980295892),(25,118205553811509),(26,59380406648917),(29,139104865656919),(30,17114521721),(31,7933054781343073214504),(32,21103766337809831973864869245690937385),(33,139095066730549),(34,140203840405625),(35,8781690626611434561671),(37,1017933926738911284),(39,1144037465621446861),(40,563016481458429969),(41,896320791733747847),(42,621515420888817453818830643241),(43,9445872508951670333652),(45,1148554809278431447),(49,14942434718986330013728),(50,79723788034088),(51,79723788017704),(52,75325540171817),(53,1044961022799651021),(54,990909026547146886),(55,140202431127709),(57,7933054781343073476661),(60,30226466282644251840389124),(61,5132046385739697410853281790525572),(62,7859236318338851512468),(63,66498447134107582007058576),(64,34155733477834273237237789),(65,3099179116718851145732),(69,77077212075463599038013581),(70,309519165960628739777614954540),(71,76473007492139706985095220),(72,4685720721841541234692),(73,37783064384042967404781609),(78,8892312514568165326888),(79,4665503919204764380417607597170728),(80,139104395993293),(82,9335178519965427450061),(83,105015642398841),(84,572019281592967209),(87,626470505592093519538321236008),(88,1148557008301646037),(89,77077212075463598836686900),(90,572017632728244265),(91,8117540287062052216884),(92,2287643987311497232388),(94,1819510877997899805),(95,8120885333),(96,50583239565331),(98,9445881510652964102334),(99,414377898183827461),(102,1040435979809603719),(103,38387933104204405648506956),(104,33551454981412405790564396),(105,117108995416116),(106,8117369121137342062644),(108,8117526747124300087348),(109,117107988668468),(110,76473450434699700372955293),(111,1031425480274788404),(112,9445881522747860172957),(113,62568294459168825069862952),(114,1026939476591665204),(118,8052839599857756890827115573854212),(120,69825901371471),(122,122060287959187),(127,968374534258720808),(128,8855464076159572877366),(129,508962839495893009),(130,101717107474472),(131,33854018585804027250221100),(132,5192923325716242693544020316717271),(135,8449599695888791609477),(136,5132066196709703843586599816716341),(137,572019281995743270),(138,9224371956933029675195),(141,15033663521),(142,192968183365676),(143,14295408765),(145,807167736395668423811933470726),(146,8707903660214080274472),(148,65289926931160952537014325),(149,38388006891177951707627582),(151,1085487370991141009),(152,5111721881338157974600510385954901),(153,7933059331675972051077),(154,10805035056),(156,1148550411634614312),(158,314473645758187589614835433527),(159,41376744878525720327868755765988565032),(161,15032655889),(162,9408825852231861542964),(163,22542538645512),(164,9408699751442496397364),(165,52232909922324),(166,69219046921744689315160212),(167,9408924968811891458263),(171,126455045546025),(175,2576175541549400078886664677982240),(185,62870525914072482363588648),(187,9261310487120478986302),(190,62568405139633267327148072),(192,2089335803179020477182021611143208),(193,5460470461039418613798),(194,95118829191208),(195,95118829854760),(196,125905692565544),(197,90718635196456),(198,125905154768936),(199,69823915691447922885541928),(200,95118829854772),(201,125905692565556),(202,2039910),(203,125905155432500),(204,633901773121805012033616650281),(205,1026915284114505769),(206,1026911433608568873),(209,120960977658043),(210,572025879065714767),(211,125906362728488),(215,9187564039927511048352),(216,8781695141208057888974),(217,139103523578070),(218,1080933736470290519),(219,5132063719318246655370184512118924),(220,626467786025404638446616756264),(221,1148544910317723688),(222,100616522227752),(223,127005875298344),(224,127004801294376),(227,139104060399829),(228,972895731307323525),(229,819750800901324841),(230,1035927981531652137),(231,1035923583015108649),(232,101717039816745),(233,1139547611097399336),(234,69521315270119999340257425),(235,1121522215793655848),(236,42540468498608802787249108673230938152),(238,1148554810285105371),(240,26391030841349),(241,1153058409173942312),(242,76473819441641517515202717),(243,128108608659496),(244,140754468831443),(245,1013428127953559604),(246,563012082338537504),(247,9408960997608440389684),(248,8560118009300832780328),(249,8560081975006121230376),(250,38387564173826530413551648),(251,8892371076208741384232),(252,72846340749789057327202344),(253,69826572312617),(254,119989097613977787367235607),(255,12819292332),(257,572008833413980207),(261,572019281996062765),(262,80274080735272),(263,657605269384101928),(264,14429438073),(266,8892299031259624218769),(267,14942317609997687635972),(268,118761685901447),(271,5172638443557279826236934899204136),(272,138554371768461),(273,9445872497398878175265),(275,30829748461201665965744134),(276,56628540219439),(277,1031446924644491461),(279,38387564232365077822849071),(280,983142),(281,1035927981732978729),(282,61026586763311),(285,986407079945412756),(286,3173222820734921252885),(287,1139547611097506008),(288,77077913344508114606178461),(290,76775645027646455489872070),(291,1026889442101305385),(292,4612190474917672001577),(293,100613703057456),(295,76473450434700800018809047),(296,69520577152638178315796614),(297,76473302878758758077669521),(298,1035897740867674153),(300,563012081197359145),(301,1139537163924963430),(304,9408924968811555815614),(306,139103723774005),(307,97318524297256),(308,9408879910273146044456),(310,97318390079528),(311,132503030833192),(313,132503030603816),(314,6457081081462711713832),(315,309519165370229344977742381060),(316,38388006967750691788636218),(317,55531042119757),(320,76473745542069733964357766),(321,9298239993615932465245),(324,51131451834397),(325,12282388532),(326,12550823988),(327,7859020123015071555636),(328,138552692973661),(329,1148554810351878184),(330,1013423728363749521),(331,55531511914578),(332,9372081013107238641757),(333,1080989263283888213),(334,8449622218285445210325),(335,105784809677957034024812615),(336,8892375604549931081892),(337,2576118576963230112882884507664390),(338,15033565217),(339,68916741670855888661094548),(340,101167016345652),(341,828760198978109492),(342,97867541938228),(343,70126147123832480584728628),(345,572019280653705284),(346,101167351889972),(347,38387453439304047811526660),(353,77077913344508114605678737),(354,27448549422),(355,8892375605649576943782),(356,8892371100950639321294),(360,1144053407936053374),(366,101717106917416),(367,963886880704634934),(368,136901614297128),(369,55615199843208263807565876),(370,77077913371533558714646569),(371,136351858475061),(373,136351857418281),(374,41875550220003123672669302643074596997),(376,3959873558),(377,563012082606833700),(379,77380661420845722727334087),(380,348491517981192893463843736415967293112476),(382,508963386433019940),(383,8214690364031415881901383115702304),(384,3542202753600629358668),(385,1121517267924459716),(389,5132011720999380514724550693535892),(390,8043753310768690602117),(391,30225470027845586531950596),(399,1148550411634647238),(400,1085494519158989007),(401,72845455315073572302602373),(408,38388006958739093010702380),(410,855784546461073543),(412,9445872501804441993429),(418,945856537599049875),(421,77380661330763833635692734),(427,14228070487),(430,69827377602630),(432,5111761501465224958596606862622853),(434,97927603583770077453484102),(437,9261296962028415631494),(441,572010484829167648),(443,1139543212715417757),(447,1153045214430617745),(449,136905372803112),(450,34155696606866874814832718),(454,5192928284428608773088873471992021),(456,9335174015816043831444),(458,423386199232225349),(460,77380661420850671200747726),(466,14361993269),(468,123709488275639),(469,563009333827960917),(470,224306412503116),(472,1040449725517127830),(473,136904298946775),(477,16643711061),(481,1121500773101895732),(483,74961665957369359648735382),(486,4868332955213120127281992664490120),(487,70126147101298538186973236),(492,572025878663061551),(497,7584186385),(500,633898146602546530435076145214),(502,140754468946013),(503,1139547610292166869),(505,140204712960225),(507,7637744768020833730696),(511,101167016222772),(512,9408771827179080302737),(517,69823915254531130474790952),(518,53332018831430),(520,1148554809748234455),(521,563003284902903825),(525,347126566516451552226332029501004892479540),(526,69521425955105634350530710),(528,572013784303329327),(531,21104029974474172029588672571012210732),(542,117112150016204),(543,8412688192238989238404),(546,68010231787098102293971092),(555,69520577224711166858862737),(556,314474553042870632792453718086),(557,8560329705974398378119),(563,77077138351537698848776244),(568,8449568153646620778548),(569,69826370789398),(571,3800421136335905292304),(573,1013428127953821748),(574,117108525670452),(576,76473450461726245939486926),(577,53332622827552),(578,62128917282848),(592,9445881505701805949078),(594,1787976884513071108),(596,1153061708514386092),(597,70126220505421030774784055),(599,136904835899432),(600,563003285842878496),(601,9408979020803848446135),(602,53332153065504),(603,131951059345446),(604,26391030841351),(605,1148557009911996468),(606,572025878662987793),(610,20771662165439751099645084773223088172),(612,124806918996020),(613,69521425955105635424428166),(618,132506789388328),(624,990887586070429841),(627,1819524076029780000),(629,132506789404712),(630,631422265490741918531276832820),(632,986405427121201300),(637,136901613223976),(643,69218862224589580804358277),(644,1135030266232471759),(645,1121500773102043188),(647,623994625845600194305648066696),(649,6510329873),(663,140201894207663),(664,1148544363515281623),(669,1117024664621449257),(674,136901479669812),(689,2576175538829316989266697464004652),(696,828757449729155124),(697,1080992019110461481),(699,4685981958111746252841),(700,1117018609252900881),(703,222105577119788),(708,101167352021044),(709,33854018585813373099032620),(713,4686036006255144132630),(715,8191178622027387027601),(717,37480722248666069948809260),(718,65289927187904615815192679),(722,8449153783441662484497),(725,55531511914532),(729,56631627210784),(732,631424987086797864001653383302),(733,8560320698773867495464),(734,1085494519158833261),(735,828762947287294004),(739,9187446939737511731252),(740,4686036006804967260237),(743,1153058409375260724),(744,596759038729724023150413791284),(746,8892362092100639424552),(747,828762948495392820),(749,1121528813467639992),(750,1130498624762978356),(752,77076658781231627568717876),(754,132503634845736),(762,68177841807444),(766,124806919127092),(767,37480722248663321169739820),(777,1148550411634614491),(780,9335025395928627650612),(790,2751758353),(794,118208037281844),(797,1148557009375469783),(801,6788856733270719103028),(802,140204511453359),(803,8117535783463230349364),(805,9187478466036428415125),(807,8449581680390233628820),(811,1031444175261311109),(814,143617669058218433890434039812),(820,77380144826407523153641512),(824,9445818459157528158248),(838,6789226060323853017129),(851,132503634845841),(852,77078282337941882249027756),(854,1085497268072390852),(855,9445881521099398504638),(856,27112415278),(862,569517707924792960464345858101),(863,68916889244808475250499636),(865,12483657775),(868,959367887646335028),(870,117107988676660),(871,8449581681490282053765),(877,1121500773101920308),(878,65289927034751441219412030),(879,2064540),(882,534855084593230303423527796868),(885,534855084593077150245509193829),(886,86321663098932),(887,1031425482019938356),(888,8449437545957482864692),(890,8449437548705657290792),(891,53332018831392),(894,9335174030109896523829),(913,9408924942419383951412),(914,436900846605959197),(915,216055242866692),(916,243207025469734916),(918,9408839379524223475862),(919,213858904293420),(922,224851335888900),(923,1031422182813761588),(927,7674566190327542120583),(928,27112357917),(929,311994743623349231121865490508),(931,1139547611097137192),(933,3350805),(934,3186967),(937,1153061708514443439),(938,3320765255823988736044),(940,33854018585804027250196524),(943,69827377815599),(946,77380587498711402630520873),(947,3318049),(948,508963388110790697),(951,3252517),(952,1139543211977138389),(953,5192893616968319584908098972024982),(955,307042983466207710022134759492),(956,3252519),(958,8597155632980245651604),(960,216057927548972),(961,9445872431976057053225),(962,217707194990636),(963,116558701961237),(964,222105241501740),(965,224854020571180),(967,1153060607123234868),(969,1085494518957334568),(970,4575053767648745979932),(972,8892375604548789968948),(973,247617327813474943094565208134),(975,59380540940373),(979,3285319),(980,3318087),(982,222657145061452),(983,9445872508951534665768),(984,217709342736460),(985,224307217989731),(986,9335137992517187502225),(987,34155733477830424946540573),(988,76473450493252543580897332),(989,9335083920729994043432),(993,463926292795285545),(994,1148555359436914863),(997,3318111),(999,1148554809278374045),(1000,4612104899927212408876),(1002,508962287793840169),(1003,76473819184913245789143092),(1005,9445881505701604622486),(1006,633902378396466153429483135184),(1013,9445881522749202899157),(1014,1148513574035103796),(1015,57430765657770606170251351),(1016,68727060865041),(1017,1022439175701061830),(1018,1121528813736173783),(1020,37480131907821365579317276),(1022,34087612162065),(1024,101165607051316),(1025,140204713058524),(1028,55531041890309),(1039,1139527816062410804),(1040,140204713124060),(1043,76774980719650129333895310),(1052,1153058408301518900),(1053,572019281593229374),(1054,53331481591837),(1055,8781695141208057897167),(1056,69827377619015),(1059,56629546836000),(1062,9445746396066469290144),(1064,117110337593396),(1065,1035888393273663529),(1066,77380144857960215316136109),(1070,140204713058517),(1076,7583957037),(1084,572025879736934487),(1092,4686035996908288835630),(1108,56631157776466),(1109,9445818456958974992544),(1110,1148519072331612183),(1111,70126147164364874680680500),(1112,8449626711987856973876),(1113,8892375604550803234868),(1114,69827377741886),(1116,4685968441264476553278),(1118,1013398432549085205),(1119,828762947891413044),(1120,69825297276990),(1121,1130504672546816052),(1122,9408812373322977894598),(1123,463909248217456662),(1124,9335020892328060756020),(1125,77379554494590914934702240),(1126,1121523865061089332),(1127,572024230469492798),(1128,1085494519158644788),(1129,1153061708313116883),(1130,828717862948085812),(1131,8117540287063797243956),(1132,1148550411634647175),(1133,121502545084448),(1135,9261238420729274294334),(1136,1153060609002799278),(1137,1085494519158644776),(1138,1031390842704961553),(1139,71939609680689989180268552),(1143,26391299301414),(1144,4649007398023202455628),(1146,71335183677927803335647284),(1147,17114325164),(1148,572025879736991852),(1150,9335097462319832473640),(1151,1148519072331612310),(1152,101167016476724),(1153,15053106167432971141196),(1154,100616924201000),(1156,140754603188460),(1158,69827176415287),(1160,563012082606932016),(1163,30240126828564),(1164,139104999932013),(1166,6789226075724599763065),(1168,60148634737242330416922652),(1169,102815344263220),(1170,309519165997400627436425879556),(1176,121510330744989),(1177,105015844151461),(1180,571987391997542417),(1181,77380661308242536896782496),(1182,3624304673),(1184,1148557009912398008),(1187,140754468700269),(1188,1031444175731146949),(1192,463909248687333417),(1193,8322211925),(1194,139103053660317),(1195,9335083949321189236886),(1196,2576135918400793430707230954848276),(1197,8043753310768959438996),(1198,1278005),(1199,38387969813018027491557398),(1200,572019281996029993),(1201,1278077),(1202,454910295165706260),(1203,136901613240372),(1204,572017632728301606),(1205,69822679760934),(1206,64985555762003095224483880),(1207,963856088674517025),(1208,70126146885084519554785332),(1210,141303956250748),(1211,9187478466036428349572),(1212,2064437),(1214,4169369527510876241969),(1216,33854018585810625662386222),(1217,90712930852902),(1218,4685936918815998140457),(1219,572010484829143110),(1222,1148550411231813822),(1223,9664012297),(1224,62129655382057),(1227,69822255308820556687548456),(1228,70126147164337935236169813),(1229,140202699579596),(1230,77380661150554418940788774),(1231,139102919516317),(1233,13221101638),(1234,101166076821556),(1235,279801652587444636142385905670),(1238,1139543212379906212),(1239,9335097462319832735908),(1241,69822679785510),(1243,102816686571572),(1244,631422265453848430383857705012),(1245,454917442998018089),(1247,7859236301295347466385),(1249,486444291267928132),(1250,8117288054693976645684),(1251,563012082338611285),(1255,69822679752751),(1256,572019281995890735),(1258,69827377856604),(1259,62128917299292),(1264,140204578291884),(1265,62125158744072),(1266,62128917102600),(1267,120411020517526),(1268,55531511914516),(1269,70126147164337935236415580),(1270,34088551882759),(1271,38085258954455229361668140),(1273,68727664648261),(1278,1819524072137433117),(1279,1139531660259008580),(1281,62128917102660),(1286,1044962122311278799),(1287,56631426146372),(1290,8707655931444088512657),(1293,76473782494107423305220253),(1300,69822142816288),(1306,1787975784867209222),(1307,62870636653085369849487502),(1309,60480052191239),(1310,117107988004892),(1311,1126024165952250003),(1313,117110270566547),(1314,30239724216352),(1317,50583239294995),(1318,1062946280693661733),(1320,1013431976379195542),(1321,69827377741879),(1322,572025878663061559),(1327,1121523864994226360),(1328,495452589698629654),(1331,7674638264415596716168),(1332,126457864577158),(1339,8523409190731657134287),(1342,55531041751060),(1349,38387490413869084560539692),(1350,633902378027517761154866208951),(1351,1139548160517644493),(1353,37783101318059662709833774),(1354,77380144799411771631329440),(1357,69823804758725817476350000),(1359,69826370822199),(1363,8781474434586324025489),(1364,138001058529332),(1365,68727060734029),(1367,56631157776406),(1368,1153061708514320556),(1369,563017030409297997),(1371,1153060609606951141),(1373,56630687973398),(1374,1044962122310688903),(1378,32946955209650384962371588),(1380,60480052453414),(1388,572019282331623472),(1395,56631627538470),(1396,1148541614467752086),(1401,116558702747783),(1403,16107307089),(1406,69827377872958),(1407,138550680191030),(1411,1130533264211607716),(1413,1153061707238981804),(1420,1153060608667197597),(1426,1153061709319880919),(1429,3136320334185749331972),(1430,62128917086216),(1434,71939646596776408280121521),(1435,8191322743263783526545),(1436,9408979025202364735701),(1437,91812442480676),(1439,69825498669118),(1440,1837530776884428881),(1441,139104060407987),(1443,495452590638030889),(1446,7674638256168252833927),(1448,37480722248671019093557292),(1452,572010485097168925),(1453,572010485097603104),(1454,1153061709319692478),(1457,7584202797),(1458,1148557009912258743),(1463,108313439338637),(1466,463924642386993193),(1472,1148554810352247000),(1473,1148550411634647206),(1475,123709890871453),(1477,6510313489),(1479,1040453574210543748),(1487,1148557009375387855),(1489,572013782222954537),(1491,118209782145156),(1493,68726255427661),(1495,9187564042126802657476),(1496,59380540940324),(1497,463924644199129120),(1498,1148557009912258735),(1502,59380540940356),(1503,55531578957860),(1505,37480832969669508069965873),(1506,33853944789819433645621292),(1508,508960090381574231),(1510,56631627014151),(1511,990910129817288852),(1514,53332488609824),(1515,572024229395554336),(1523,968378385771675814),(1527,56631157809239),(1528,572024229395554366),(1529,50583374045252),(1530,623989487689483388551901184148),(1532,140204713058519),(1533,8892262985418631422092),(1534,1085494518219399313),(1535,454893802491289620),(1536,33853944789827131569438764),(1538,572025879736737840),(1539,222105241526313),(1543,4648863265240792809516),(1547,38386863166017186210103340),(1548,50583642480708),(1549,1139540462862188716),(1550,56631627382820),(1554,67103352950395507508174889),(1556,8412688192243149996164),(1558,1153060609002873019),(1560,9445872513900143394990),(1562,1121514519011033236),(1564,77380661366798129219485894),(1566,1824027674583752780),(1568,1121517267924459668),(1569,9408961006405808742613),(1570,1139547611097309341),(1571,1148536114828992690),(1574,828762948696719399),(1575,9408979025193572409412),(1576,9408965495159814340742),(1577,1080987069898653895),(1586,563017030140936269),(1587,1080995317645164735),(1588,77380144799408472895103136),(1595,8892267488468502978700),(1596,1153061709118578863),(1599,1013430327178879126),(1601,53331616104480),(1603,68726255534157),(1607,56628540227631),(1610,7674638256168252850309),(1618,1153061707440439407),(1620,9335178533710866424028),(1626,130298906689604),(1627,7010591510958125006983),(1629,62128917299232),(1630,1139547611097399480),(1635,572019281996005438),(1637,1130507972356915350),(1643,1153058409979617464),(1644,1148554810352246968),(1647,12282159236),(1648,972895731307823254),(1650,1139547611097505976),(1651,68727060668449),(1666,990910679573217413),(1671,9445881516150320775343),(1672,15436669071),(1675,76473450434700800018350225),(1676,9445881521099398504670),(1682,842261101785809036),(1683,1139548160517644445),(1686,972895731106570390),(1687,1121518367436087446),(1690,34087612186641),(1692,69827176546359),(1695,999917878962176135),(1697,1121518367436087431),(1699,1040453574143393927),(1700,1121528813937500375),(1701,9335137996365948010660),(1704,69822679760918),(1705,69822679785494),(1708,999917328870793351),(1709,999917328870719671),(1711,1130525566757953671),(1714,138554573168781),(1715,222855504344242878904793227270),(1718,7584202769),(1721,62129789599785),(1724,72845344589573134576918664),(1729,9408924972111030304974),(1731,1139543212245655772),(1733,314470925601283958557255327788),(1734,1148557009912266936),(1738,9335065929974743187652),(1741,139105000063069),(1742,1819484488779169821),(1745,9445881515601102069975),(1748,1121518367436087494),(1752,1153058409375604949),(1755,623997044287548752973023338705),(1757,563012082607079492),(1758,572019281995808830),(1760,1139542655241158743),(1764,9408979025202901713068),(1766,131957436235919),(1768,56630687997974),(1771,968389382498730167),(1773,136351858475049),(1777,12027736550504988786756),(1778,62129789739056),(1779,8560320698774942154901),(1780,116562259910788),(1784,1148554809278390456),(1788,1121523865665077374),(1796,139103053717710),(1797,968375087236694163),(1798,1153060609606721589),(1801,1013431426824708302),(1802,1139547611097506004),(1803,13429788191944442880044),(1804,1139534415213011092),(1805,1139543212245655709),(1808,454892702778163205),(1809,4161118240),(1813,140754468692125),(1814,1126026365982359730),(1815,140754468577477),(1816,572024230469533743),(1825,34088820334630),(1829,60480052568151),(1831,1153060609002799277),(1833,139103322218702),(1836,123709890928846),(1837,62129185644621),(1838,1148538315932745878),(1839,572019281996062807),(1840,563017029335531597),(1841,572010482681323537),(1850,9335174030110769291477),(1856,10256777048639016419346),(1857,999917878961578119),(1862,38386900045993434027507756),(1863,123709689569425),(1865,572013783833829431),(1866,53332622811168),(1870,119311306784854),(1871,9482747966750479745108),(1874,1121528813937164412),(1875,136903760986196),(1879,3800470684180291043351),(1880,53332153065540),(1886,8744747577974843482260),(1887,572024230469533775),(1892,1918587497101152796676),(1893,1783478785128718412),(1894,62871189996858036395802760),(1900,178674532204588),(1903,572025879736934462),(1905,463901001410486280),(1906,28715419661567709145317420),(1907,56630687957060),(1908,4827785482278566801817606686490711),(1913,1139534415213011077),(1915,572013781216305193),(1918,572013783363805225),(1920,10773132750418941878293),(1921,6778798125),(1924,27447959598),(1925,572013783833829438),(1927,8818584112558756855958),(1928,562999436679675950),(1929,463926292661051433),(1932,68726725238869),(1935,1004372540053184550),(1940,34156176249234388490338350),(1942,55531042127892),(1944,572024229798355023),(1946,68726255476821),(1947,69825901322327),(1948,88859811120687052333850660),(1953,8523726907),(1955,855785096552529959),(1964,572025879736934494),(1965,563012082741321813),(1967,62129789599789),(1970,30829748429675369062522886),(1973,222109872152620),(1975,37480242601799905253621788),(1980,62128917037073),(1983,463922444504588329),(1984,68725986926624),(1985,240189082819664412155060797484),(1986,30239724142609),(1995,53330475032593),(1998,62128782958640),(2000,2619671861042086060036),(2006,34088081924117),(2010,52232909922372),(2011,72846340961463739788607638),(2021,1139547610023633080),(2026,53330877685777),(2032,77380587498685011130130452),(2039,7305658333200229924999),(2040,1085498917339480236),(2041,10469777441),(2048,382836208453361669),(2050,4612091385279905382444),(2053,140754603188317),(2058,26391030702085),(2059,140204713058533),(2060,140754468757724),(2065,136901614297140),(2067,1040432681274671254),(2076,571987392802971689),(2088,139104932823166),(2091,69827176570927),(2095,9335083949870810767524),(2099,9335178526562966872196),(2101,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c21983531801 0xb6a11bc45108aa 0x34446ad868b02ae 0xae629b8b3682af) (w 0x124427b829d049d 0xaee0ab8158849f 0xaf613a8d25040d 0xaf413681870799)) (q (w 0x7a4247418780e2 0x1b5c4aa83890a8e 0x121440b41e984a6 0x2032129c11b1022) (w 0x6e2136c8190926 0x6e60ff82e101fa 0xcb44d981ad0301 0x6e625781b88303))) (q (q (w 0x1eec0dc81811015 0x11b44098485054a 0x6060148815092a 0x3a0dcc32d0479) (w 0x2cac1068037030e 0x19d42178f31068a 0x6e44058297092a 0xa944f480bb0192)) (q (w 0x163c2f6848502ba 0x20540c083590afa 0x205c24a802908da 0x204440c803304da) (w 0x94c40e8819092a 0x25e440c84950066 0x3260148254806f 0x205a0c0c0fd0575)))) (q (q (q (w 0x125440881878192 0xde40c8037103a 0x205c20a80330abd 0xa942a481d884a7) (w 0xa435987050236 0x2064129897902ba 0xdc40c849503b3 0x94e40c84951022)) (q (w 0x46c070cbb501c1 0x1c144b288130abe 0x86c51b426d882a 0x23dc6338dcd07ea) (w 0x5745ae8b251212 0x1fdc13687870abe 0x205c75384151716 0x1254249846d0e0a))) (q (q (w 0x94c40889790052 0x20640198495006e 0x414094880a806f 0x205c40e803703ae) (w 0x41640c8029102a 0x192c06b813f08c5 0xdc1c882810a0a 0x257421d8819102e)) (q (w 0x202c170859c8253 0x4a440689e90372 0xdc23681051026 0xa440a8817103a) (w 0x4164bc80331032 0x416082854f03b1 0xe32094c219001d 0x1af209fc5310e0a))))) (q (q (q (q (w 0x7661da83030a06 0x20746c68b6503a1 0x20640828979030e 0xa744bb4105806e) (w 0xa720c3cef309ee 0x2572129c5331c26 0x1c4c29b810909fe 0xdc08288110766)) (q (w 0xde4bc88190052 0x1722082c0f5001d 0x42628c8c3d1682 0x74e24981d312f1) (w 0x9b618a8e151035 0x8ac0ec428183a6 0x34bc67089e71a5a 0x124c52f81d101fa))) (q (q (w 0x7462ec80290876 0x15040ea82710b2d 0xa040e8826c83ab 0x76628c875483a3) (w 0x202c196823d13d1 0x2034236874705c2 0x2074409897903a6 0x44437e41d383a2)) (q (w 0x206424980370052 0x3c4c406411192f2 0x74c40a88130222 0x2064014803303a2) (w 0x25544ae4033806e 0xcc4bc8b9f1042 0x492019c0371032 0x79c2e240378b02)))) (q (q (q (w 0x902088c581037e 0x3eda092c4f900de 0x9d410341d1837e 0x8f625280b883a7) (w 0x2052120c5051005 0x4142136c029036a 0x203c0ca85050042 0xcc408881912ba)) (q (w 0xc443942719036 0xcc407895304e2 0xfbc19c4271902e 0xc440d84970e26) (w 0x206401982711036 0xb8434d4271862a 0x232c54a83b484eb 0xa0624b8c69109a))) (q (q (w 0xaee1da8949175d 0x180440c87111631 0x18e454642bd84e2 0x147474942bf931a) (w 0x207413a880b0597 0x8c440c82710706 0x2062118c033101e 0x8c418a827112ea)) (q (w 0x9d615e895c8463 0x10e439480c31c41 0x261c23c8bcd0cfa 0x203c4c2837d0a3a) (w 0x206401488150066 0x18f40cf8aa68187 0x13c08683b515ce 0x2abc073859702a2)))))) (q (q (q (q (q (w 0x80419e826b010e 0x2014282816711c2 0x1c4413a88130186 0x2614405854f04e2) (w 0xa440a85130fee 0xcc407851d1032 0x13e118880d12f2 0x2072043c5510f35)) (q (w 0x1c2c3f5404f809e 0x169a061c81904e2 0x62430284051346 0x25e20a8c37d0ce2) (w 0x13e406804f0186 0x1d0a061c43f001d 0xce20c4c5170a36 0x125c13887171cea))) (q (q (w 0xc54408881b1032 0xe92027c80d009e 0x18a019c04f0066 0x8d4117404f907a) (w 0x27b4113406384fe 0xcb418289b300c6 0x205c408881d082a 0x8d41148de4844f)) (q (w 0x4260848f588453 0x2cfc41d8f2901d9 0x1e143b7832d1aa2 0x3d7c3298a3b153e) (w 0x1054009861d0452 0x89c40b8811103a 0xf046f1422784fe 0x7d60fa851f0f52)))) (q (q (q (w 0x7a2017ca43005d 0x14740fa41e981fa 0x105465d84e70abe 0x203c017803e83eb) (w 0x25e4408803304ca 0x1c7c0fa8ff3054a 0x204440b868f102a 0xcc40e82271016)) (q (w 0x3fcc02788048453 0x1fdc084881b005e 0x6c38f87890f16 0x203c7af803f1e86) (w 0x8a4010861d13a2 0x204440e880b082a 0xcc3478227102e 0x3f41e38d5a8037))) (q (q (w 0xcc039880c805f 0x1b42a38d58809f 0x20144cf8505076a 0x169482f87f70626) (w 0x245c40981710b02 0x10ec40a841517fe 0x10c4078033009e 0x354a036c80b1036)) (q (w 0x2cb402e80830146 0x20142828bcf06a2 0x112403680bb0242 0x206c021880f009e) (w 0x4e405801303ea 0x16943fb871f03d1 0x204440b84150d1e 0x3f82036c0330036))))) (q (q (q (q (w 0x141403688130e3e 0x206c3478313100a 0xcc00d8811009e 0x15ec6eb824480e7) (w 0xd4450189bb06ea 0x1b45e7853b1026 0x2ec18988050a0a 0x206c40b868f00e6)) (q (w 0x6c408804f0876 0x10c40780130066 0x6c408881d1036 0x258418a8815102e) (w 0x205c00d8811103a 0x6e18a85f48027 0xf440780450892 0x2f22009c0130066))) (q (q (w 0x33c66340458986 0xcbc82b8409081e 0x1aac14f406d93a2 0x18741968d391b7a) (w 0x27c4cf8e8e80e7 0xe1204fc16d0a6e 0x18c1018f9d0d56 0x3d92031c9cf20ae)) (q (w 0xc444f68063060a 0x18e13f896b065a 0x1fdc18982b91009 0x44447e861b1ada) (w 0x206c40b858103ce 0x3dba067c013102a 0x10cc18984550566 0x204c79683591cb6)))) (q (q (q (w 0x207440b854f019e 0xea44068033007a 0xae43fb40cf8026 0x44447e861b1ada) (w 0x205440b858103ce 0x80415c41098026 0x2a6a088c4ff09c2 0x44457b87f704c6)) (q (w 0x205c0b480fd0616 0x424409835909fe 0x203406787870176 0x18c40581bf0752) (w 0x2054009854f1036 0x203c01e881d102e 0x25e2031c3150066 0x18e03180438086))) (q (q (w 0x1e2466387cb00e5 0x9fc647832d0622 0x18740098f430a9e 0xcc407803d103a) (w 0x255a067c063102e 0x2012084cef3174e 0x206c2d48313013e 0x35b43fb80cf1016)) (q (w 0xf440e861d0026 0xcc40b8063101e 0x2fc00d4063862a 0x18c04fc0330037) (w 0x237c052837080c7 0x39c6ca8ef312ae 0xc541968d511036 0xf440e843b04fe))))))) (q (q (q (q (q (q (w 0xf8a052c4910066 0x2ffc06081651c2e 0x20348008a350122 0x1e143b387df014a) (w 0xc1418986b11e12 0xcb418889ed069e 0xf440e854f2072 0x18c009825f0066)) (q (w 0x8c7664091902e 0x1ad46a382d51d1e 0x5ac29b86830d0a 0xac03a81370daa) (w 0x5ac189880509fe 0x204c472860f0fee 0xcc031881712ca 0x409c00983a9101a))) (q (q (w 0x313425b402381fa 0x13fc0888ebd1686 0x8c05d8787117a 0x18c17580fd204e) (w 0xea440680330d1e 0x206c048880b0026 0x10c4078315102a 0x203478985fe8047)) (q (w 0x1b407e83a90d1a 0x2b6434782eb0a9e 0x3d0c77b880b04be 0x207430e8d73081e) (w 0x4c011880f007a 0x4e40b803300c6 0x4c011c0bf0be9 0x372009c3150066)))) (q (q (q (w 0xf4432402b933e 0x1f4665406390ae 0x3f44cf8d27076a 0x81c0d182c880fb) (w 0x15a048c7931262 0x238c04840578e2a 0x602048c3210b02 0x120c3d640a58a6e)) (q (w 0x30641e8b59187a 0x57415280a100fd 0x25541378273069e 0xb1c0f88225139e) (w 0x67c0b888051eca 0xc4c40d89ed060a 0xcb44d9891705ce 0x13ac34782b1062a))) (q (q (w 0xf440e8013102a 0x584060407f8066 0x1a0422d800e8143 0x290c03e8d2701ae) (w 0x3f40e8860912ba 0x13ac0df82c7009e 0x251c2c740c18026 0x204c79683590cf2)) (q (w 0x394c1d4880d00ae 0x13ac0df82c70e2a 0x30440840cf8026 0x202c18a881b019e) (w 0xc44407881500fe 0x448338bce80ff 0xb1c0bb89550122 0x27b40cf88050106))))) (q (q (q (q (w 0xcb44d980050626 0x1124009881509d6 0x2ec407803d103a 0x2572002c03300fe) (w 0xb1c0e8860900fa 0x1440581bf01fa 0x203c009881509d6 0x2382002c07f0176)) (q (w 0x13fc40983590cd2 0x1e1c40880570e2a 0x4c002880d007e 0xcc407807f102a) (w 0x16021831112f2 0x1b54331866503e1 0x5c433f86a31c1a 0x2b407689170afa))) (q (q (w 0x1dbc74080030146 0x4c3c087850e9e 0xb9c6a9827f191e 0xcb44f6868f0562) (w 0x201428289b3033e 0xf440e80050626 0xe1828033101e 0xd6450781b91589)) (q (w 0x204c2be879f1012 0xc4c40888051c36 0x27b4001880d007e 0xf440e8013065a) (w 0xe0198005101e 0x146428f8921005d 0x1fdc2898b8b0a2a 0x20441898805015e)))) (q (q (q (w 0xf440e80130d1e 0x1dc4224881b0066 0x1e7a021c81b0026 0x386c27f8813128e) (w 0x204438a8313100a 0x202c021880d007e 0x203c009881b0006 0xc4418a8033000a)) (q (w 0xc842404003813e 0x6dc63b8206800b 0x10a454780770d6e 0x59c1da819d0c0e) (w 0x18b43fb8bfd0266 0x267c002881302f2 0x13c18988050a0a 0xc009868f0a9e))) (q (q (w 0x394c0cc403f8066 0xc844d686010d5a 0x1d9470c40438e2a 0x204c3c1880d09ee) (w 0xc00987150086 0x10c01f88108087 0xfe40a83151036 0x286c007833d196d)) (q (w 0x10e5218505021e 0x204c0bc89191761 0x3f428280550086 0x16a40278313100a) (w 0x207401f8ef71016 0x10e0018033007a 0x180427f81e51951 0x3c4c1898813100a)))))) (q (q (q (q (q (w 0x10c4088771101a 0xbac001803f0026 0xcc001868f1036 0xb92001c315101e) (w 0x173420f80c5057e 0xa009c70f1b06 0x2672001c0330036 0x7fc5f3401b86fa)) (q (w 0xfe1338a668067 0x2752021c01905a1 0x22d459f82790ac6 0x6443a404f95fa) (w 0x15e269890280ab 0x346203ec53d0249 0x19d482b407f8fba 0x107c29c807e8107))) (q (q (w 0x87a00ec70f003a 0x360c47183f911ee 0x26fc1da407f863e 0x3cdc545409189e2) (w 0x784393409f9c96 0x3bc020874f04ae 0xb041c082850156 0x6a45d1862912d6)) (q (w 0x2ae19680b50c4e 0x1c7c1a7878f12dd 0xc2a786d9065a 0x128c7ce852a815b) (w 0x367465d855f0f96 0x1acc693882502c2 0x26442f480ad10fe 0x21f412f868f082a)))) (q (q (q (w 0xc02540ad803e 0x17544a482070097 0x160446883210f26 0x7540a640af8006) (w 0xc07e8007042a 0x28405e834e816b 0x349c402832d0236 0x352c40888150d02)) (q (w 0x93c30084d5015e 0x203c01e881d031a 0x1b7205ec003003e 0x1874196847301ce) (w 0x201408d87b68183 0x1c7c41d8b3f0f1e 0xcb440b868f1022 0x7c407803d103a))) (q (q (w 0xa7469f40c58006 0x386427b84910d9a 0x7c407843b018a 0x206c05e80cf8006) (w 0x3fc36686f4817b 0x203c05e880b05ba 0x2f6001881b003e 0x1630081c70009)) (q (w 0x8e45b7809902dd 0x3c03481cf0c6a 0x6040ab805314d2 0x10ec1b6822b1ab6) (w 0xa2c01981ff01fa 0x1b2c51f40538006 0x8e42bd81170ee6 0x73c2da815b040a))))) (q (q (q (q (w 0x356420283751a22 0x38242af8dd70a8e 0x23245e784bf09de 0x7fc019819f00a6) (w 0x1804145843b0e6e 0x2052029c00301fa 0x7c32680050156 0x16067803d103a)) (q (w 0x201404cc0a10e81 0x2c514805308fa 0x20542a7803d103a 0xc002880b000e) (w 0x14c4b0881680a7 0x144058007102a 0xf440e80bd1036 0x33c40540058006))) (q (q (w 0x144088109049e 0x11f405a40059036 0x1440740538006 0x75a002c81b003e) (w 0x3a7405ac00309f6 0x2f623680051032 0x4fa067c0db0d9d 0x61c70c40d78052)) (q (w 0x35c40e80c91022 0x206474e823f102e 0x2f440d846d000a 0x160028818817b) (w 0x3392064c4610f31 0x20740da800309f6 0x12bc7e589411022 0xc014881509f6)))) (q (q (q (w 0x20444c2896681af 0x20543888e7519ae 0x9b400180d70052 0x141f78811101e) (w 0x157a05ec0bd1036 0x405c40b84152016 0x2074382878f1fe6 0x141f78811017a)) (q (w 0x78a002c0031036 0x24205ec00309f6 0x1fdc33781670846 0x11f449184bd0bca) (w 0x2bf4402861b0c4e 0x135400188150636 0xc0c68005015e 0x145431a818e815f))) (q (q (w 0xc6c45a8815100a 0xcb400288171dbe 0x1c6c19680af0006 0x1b6400286c10a9e) (w 0x35e0f58810815f 0xc002880f015e 0x2bc52a8004815f 0x11f4491820681bb)) (q (w 0xc6c3ac8805044a 0x148c40a88e30612 0x2bf418c88b50662 0xcb4002818d0c9a) (w 0x5a406c40ed8006 0x275425f831b100a 0x205401b85e91aca 0xcb407688171dbe)))))))) (q (q (q (q (q (q (q (w 0x1436080dd1022 0x2be00180af031a 0x254206cc61d1a71 0xc14740dd864a) (w 0xc0cb850681db 0x6840c1896a81df 0xc6418481070eb2 0xc1968afd1dfa)) (q (w 0x351c099800e820f 0x20543fb863517fa 0xc6c0558f97100a 0x1454326880f0876) (w 0x426001832d116a 0xc407800501ae 0x11ec61e881081af 0xc2467388050f12))) (q (q (w 0x189418c834f0636 0x205c12f88b515fa 0xcb4002880f01ae 0x28f408340d78006) (w 0x193445a85230636 0xc06b832d000a 0xd3c6738888821f 0x97c45a8afd0c4a)) (q (w 0xcb406b810f102e 0x390a057c0af000a 0x3b8c00a8925061e 0x97c0d482fd0ed2) (w 0xb143f440158006 0x146c4a8832b0c5e 0x6a47bf837d1592 0x43e162805681af)))) (q (q (q (w 0x89433585e90d8e 0x31440e586a30d52 0xb9431983dd07e2 0x360c18f8b8311b2) (w 0x44600185cd11a2 0x1eb402f857f0479 0x45e7588b2d0f62 0x3b8a08dc37d118d)) (q (w 0x3fba090c06104ba 0x3e04043412598a6 0x21e0a18b8b0a26 0x2cc2118c95041d) (w 0x1fdc04e81670112 0x179440a837d010e 0x1b04224858500fe 0xf44078811000a))) (q (q (w 0x63423e892300de 0x11da03fc0030a96 0x21e408837d010e 0x185c1fe816702e5) (w 0x18fc61c87f7141a 0x40c2c081e7006e 0x1c8420a8087102a 0xed42a5807f102e)) (q (w 0x201423e806f0c9e 0x1b0422485850636 0x204424e8005031a 0x2bc40e803d101e) (w 0x81a03fc0031032 0xed421e89e1022a 0x2ac429e8d0f1cb2 0x7440a815111ee))))) (q (q (q (q (w 0x63426a870f0542 0x21e001803d101e 0x17cc1b283091db1 0x10646b683e30c42) (w 0x119c106803e8207 0x14f423e84f90166 0x10144b1800302d6 0xdf408187f708ee)) (q (w 0x207401e880f0892 0x1940f9403f902e 0x86c45787f70382 0xf4c30b80d307c6) (w 0x79c01b85bb0bd2 0x205c01f88150b02 0x20740c686c1010e 0x2bc03f8003000a))) (q (q (w 0x44440a40379032 0x203c158864d01ae 0x27ca03fc81d007a 0x3b9c5ba879b0ce6) (w 0x21e20a837d1efe 0x24402f83dd00f1 0x11f40b388e7022e 0x2644402861b0be2)) (q (w 0x11418d825f1ae6 0x15e43fb841504b2 0x205c04388150b02 0x203c01b881100fe) (w 0x11240028819007a 0xc057881d0b0a 0xdf406e801a808b 0x4c38788150352)))) (q (q (q (w 0x7f43c24013901e 0x188412f83270632 0xdf408d885312a2 0x1e601e880f0b52) (w 0x13e42338aa90f89 0x258c001853d08fa 0x1e440a82b11bb6 0x15e43fb8819103a)) (q (w 0xdc0228013102e 0x1440c881d007a 0xcb476f4013815e 0x11634488b2806f) (w 0x300203cc003019d 0x31fc129407f877a 0x202a043c49114a2 0x1fda057c003034e))) (q (q (w 0x205c25e880500a6 0x20444b080f10636 0xf40028815103a 0x202c003880f015e) (w 0x2e9c04340538006 0x14c24880791016 0x2642029c013101e 0x4c40540879526)) (q (w 0x211c2588f108167 0xed449e83dd1f02 0x1423e864f0476 0xc003881506fa) (w 0x11b4408849d12c6 0x1402980130166 0x3cdc1ae9004819f 0x34e1be8847034a)))))) (q (q (q (q (q (w 0x97c1848c0f0495 0x67c00d870f102e 0x211c069881d05b6 0x29c145800b0632) (w 0x1c40a800306fa 0xb0c40e401b8006 0x269c069898f102e 0x2c1a883190742)) (q (w 0xdf423e84f908d2 0x16d40d589630006 0x10bc33c84370872 0x2aec530851507d6) (w 0xdf400d80e7155e 0x2cc00380cf102a 0x14c00980af000a 0x70c19a40138006))) (q (q (w 0x206200dc0030516 0x11f439b40138026 0x350c08240538006 0x259c19688b50a2a) (w 0x3a057c00314be 0x193c4cd8d430c6a 0xc009807908fa 0x142ec80ae8167)) (q (w 0x205a03cc01300f2 0x2be405881501b2 0xa400286a500f2 0x2e0440e40798026) (w 0x20740598962819f 0x3a9c4078079000a 0x24c203cc0130892 0x10ec46b86350252)))) (q (q (q (w 0x2d400940b38006 0x17640228052816b 0xaea022c0030026 0x1fb45588c790d02) (w 0x4c385806f008a 0x63415740458006 0x4c05a84fb095e 0x261440a40538006)) (q (w 0x24e43fb40b58052 0x1c5c140815d02d6 0x14c03c80b51022 0xa405740b58026) (w 0x2d400286a50026 0x33e0678012816b 0xfdc04b82330249 0x59c2a580290116))) (q (q (w 0x3bc00781038112 0x1fdc4f280ed00b2 0x8ec1da8817103a 0xdf42a7847d0c9e) (w 0x33c08d80e70242 0x1e40098053016a 0x33e00289630006 0x20744b187cf0025)) (q (w 0x2d400280cf1022 0x33e0098029102a 0x2d440e804512c5 0x40c1da4045800a) (w 0x15c4eb8ecb076e 0x11f403780ed001e 0x201407784a50e6a 0xc6c02c805f0c3e))))) (q (q (q (q (w 0x205c12f89e51bca 0x39c07580e9008a 0xdf4090811b0fee 0x125c40a881d1022) (w 0xa403c8005019e 0xc05a80530026 0xc0d340059016 0x3cc36d800e808b)) (q (w 0x408c145834111fe 0x3240ff40538006 0x233466f850b056a 0x408c14584710bb2) (w 0x15e00180050026 0x2c1a783250785 0x11c440b825f0006 0x4c02b90230516))) (q (q (w 0x160018005008a 0x1a040018d9b11e9 0x2752009c6011a96 0x206c148805792e2) (w 0x203400c881d0026 0x13540c680051032 0x20440240138006 0x3c3c41f40799fe6)) (q (w 0x20544aa858103ce 0x127c46f80c10da6 0xcb438f881712da 0x1440c8019103a) (w 0x20600181671016 0xa442058edf1029 0x1fdc03c80811036 0x20741968f79167e)))) (q (q (q (w 0x202c40688170032 0xc02b40819032 0x203c009808080af 0x4e001854f000a) (w 0x25aa040cfa10171 0x2d600182ad04fa 0x1a94730867d12d5 0xc2418c86c7178a)) (q (w 0x16140d48d390c52 0x2e640d86a5099e 0xcb40d48f1f1849 0x5840508d9c8183) (w 0x28451487408193 0x16f44ea40cf82c2 0x1440d8131099e 0xee445c40e98a9e))) (q (q (w 0x157c28f8c3d0082 0x1c946ce8317060e 0x3fcc4028a2909a2 0x18dc60d4041865a) (w 0x3a44aa86010f72 0x30440a832111a2 0x1fdc0208167093e 0x203c00c881d1cc6)) (q (w 0x193440c880b101a 0xc009854f000a 0x2bf418482788183 0x8da074c4cf13aa) (w 0x24c06384590102 0xc24027886f0506 0x1a945298bf10632 0x206c18d8585065a))))))) (q (q (q (q (q (q (w 0x3b22040c003000a 0x3440d082770972 0x23c400a814b13de 0x31c1f5899104b2) (w 0xc2420a89c71556 0x228414c825f1bca 0x206c18d808110ea 0xc00280190b0a)) (q (w 0x31c7d08958802b 0x1e5425f840d05e2 0x2644434822316a2 0x97c36084150152) (w 0x20ec064834f0006 0x2cfc406881704be 0x6438f8585065a 0x30400a80050a9e))) (q (q (w 0x1400c881d0026 0x8a009c8191016 0x64405881d14aa 0x359a009c013000a) (w 0x2fcc28d851700ba 0x10c44548ee30236 0x206200ac953099e 0x146403f40138026)) (q (w 0x1765eb855b0abe 0x13b203fc5fd13d5 0x1fa040c00302ce 0x14406407f8006) (w 0x205c0028e148127 0x1fa054c0131036 0x1764352818d09f6 0x1b0400282910026)))) (q (q (q (w 0x205440580b90006 0x203436080130052 0x285203fc0a9000a 0x12a439181930c0a) (w 0x141488b8b0fee 0x12644b180030d82 0x1fc40e8b810e16 0x2a4009854f000a)) (q (w 0xc4db407f902e 0x141e789a48153 0x63427d84af0006 0x6a408940b98006) (w 0x95405c40c1865a 0x326009807f0052 0x207420a88db1041 0x1fc009881b0192))) (q (q (w 0x326049807f03da 0x258440e870501c1 0x203c40a8ff30172 0x4c014881b12a6) (w 0x346064809300fe 0xed4343806b0e7d 0x3ec10c8d3f0116 0x14bc233406b8a92)) (q (w 0x195c1288509118a 0x3c0cb836100e2 0x18d4002806b0dda 0x168a035c0030a62) (w 0x65c01383750fe6 0x164741806913ca 0x1524326854f00d6 0x1a0417b40278006))))) (q (q (q (q (w 0x64c0e689991fde 0xa407d87db0942 0x133c03f864d0026 0x4ea035c0030a92) (w 0xd8403886570a12 0x1ac376800f032e 0x1b040ae854f000a 0x4c0148da30c6a)) (q (w 0x1ae001807f0c9a 0x1aa070c1a913c5 0x57401480270d2a 0x3fcc15280b90d82) (w 0x9e2a7801300fe 0x152410c8d5f0731 0x9440a4848c80d7 0x23dc03a806b001e))) (q (q (w 0x9c34b86930696 0x1fc32680130052 0x3fcc31a82a502ba 0x9e001854f0a92) (w 0xd0c4998db70835 0x22c0ac8095012e 0x1407d80850e5a 0xbb204ac0030a92)) (q (w 0x3c0a281970bc2 0xc31a80950dda 0x37a445888f6812b 0x10741da8687012e) (w 0x86469f80850116 0x1524002800901f6 0x22e00180290a62 0x65c37885e10995)))) (q (q (q (w 0x18d4014808b001e 0xbda045c0030a92 0x7344808fef0d0a 0x3ec3ed84a10326) (w 0x1fc32680130052 0xe6204bc0030a92 0x3c0cb85e11186 0x22c34880970dda)) (q (w 0x38402c8027012a 0x203c40e86350a92 0x2e412f801512c2 0x1b0440a8ff3054a) (w 0x153c064815d01a2 0x1fc32680130052 0x4e40580030126 0x4c40887150f5d))) (q (q (w 0xc0c840158006 0x16600182aa804f 0xaa203fc0030ae1 0xc156408b8006) (w 0x25e00189a4812b 0x36a05cc00308f9 0xc06540c98006 0x346001817e8197)) (q (w 0xa3206dc0030515 0xc0c940e18006 0x3b600182b481d7 0x142a077c0030b11) (w 0xc4b341038006 0x44600185be820b 0x173a08ac0030a89 0xc2eb41178006)))))) (q (q (q (q (q (w 0x49600186188243 0x190a094c0030c69 0xc55441318006 0x4fe0018646826f) (w 0x3920a1c0030d7d 0xc3ca40e58006 0x52e00186c88293 0xffa0a6c0030db5)) (q (w 0xc37741518006 0x56e00186f082af 0x3b220b2c0030e45 0xc3eb416f8006) (w 0x5de00187ec82e7 0x12ea0bcc0031001 0xc23d417f8006 0x60e00188388303))) (q (q (w 0x22ca0c3c00310a1 0xc366418f8006 0x1e00180068323 0x22fa0c9c0030ba1) (w 0xc46441978006 0x67600188d08333 0x207a0d1c00311ad 0xc46a41a58006)) (q (w 0x6ae00182e2834f 0x2da0dac0032045 0xc37640b78006 0x6e600189b8836f) (w 0x119a0e0c0031389 0xc2dd41c38006 0x72e00184fa838f 0xada0c6c0030319)))) (q (q (q (w 0xc26441cd8006 0x62e001818a83a3 0x7ba005c0030015 0xc16e41d58006) (w 0x616001818483af 0x24120f0c00312d9 0xc0fc41e38006 0x7a60018f0083cb)) (q (w 0x3fa0f5c0030bc1 0xc2e340ff8006 0x7be00185dc83db 0x23a06fc00301bd) (w 0xc06a408f8006 0xe001814481ab 0x205a0a2c32d0511 0x2aa00ac81b002a))) (q (q (w 0x5600a809312a6 0x2044018863b1039 0x5440d8013000a 0x1f4402b4015902e) (w 0x2bf431486270632 0xcb40028019103a 0x206400c881d031a 0x135400988111a92)) (q (w 0x15e0498015000a 0x2fc40c87170179 0x4c4088057101e 0xa1426240578126) (w 0x1d7c42083190cfa 0x1a940d48ba312d6 0x1fd440c8019103a 0x24c00a80050b0a))))) (q (q (q (q (w 0x5602b80131022 0x2c2c0c7857b16e9 0x1c5c2ec853d0ea6 0x3bf440e40bd86fa) (w 0x203c05f8819017a 0x4c02b8811002a 0x1b0a00ac8170126 0x4c408404b8096)) (q (w 0x6747f8819280af 0x1c546168815000a 0x162a05ec81b0c02 0x22d457e83090632) (w 0x13640258754831f 0x275478c8309076a 0x294c2f4860307d6 0x2bf430d81930632))) (q (q (w 0x6742c08005065a 0x2fc40e880f0642 0xa42e68819003a 0x5404980bd102a) (w 0x1b9a00ac81700ae 0x98200ec6ab0946 0x54405404b8282 0x194c70b844e802b)) (q (w 0x1cbc20783530fb2 0x1aac1bc81ad0eaa 0x233c6de81130cea 0x187454f832d16c6) (w 0x205404980150b0a 0x17140cf80b4817b 0xdbc00881cd0c36 0x71c6f389af06a2)))) (q (q (q (w 0x1405e858103ce 0x46049881b031a 0x5400880371029 0x82431287d0816b) (w 0x185c47c89d51d7e 0x168440685e907a6 0x2d42c081e7038e 0x1400886c10d4a)) (q (w 0x460c680150c9a 0x197205ac0e1040d 0x31c52584510106 0x4406080148107) (w 0xc5c04140bd902a 0x20e7d68145060e 0x209c04d812d0115 0x21407d868b02a6))) (q (q (w 0x267c06f8e8f1a8e 0x20c402409b8a6e 0xd3c3fb815d0136 0x144068ddb11ca) (w 0x15c36c80bd0052 0x4400a825f065a 0x2f401488191036 0x17c00b81228107)) (q (w 0x19fc143865d0002 0x1ecc4c88279094e 0xc2416280250f56 0x189428a8319069e) (w 0x2bf438c88b5180a 0x1b6432685850d1e 0xcb4360805708da 0x1a9400880d904be))))))))) (q (q (q (q (q (q (q (q (w 0x206200bc0150106 0x5e00b80bd0052 0x5c407800506ad 0x30412d405f9032) (w 0x4402f80291036 0x460028015002e 0x1a94014864d015d 0x46008801500be)) (q (w 0x207200bc05510e1 0x4400280558032 0x37e4408405f9032 0x17c0e584af0026) (w 0x15440c40838022 0x1860308ee280ab 0x24ea008c0111039 0x26e12f8b87026a))) (q (q (w 0x23dc17c836b0a21 0x26c1f9806b01ea 0x16c29a834b064a 0x14008870d03ba) (w 0xa404180150c9a 0x15e02f8057092a 0x1ae5c380dd0529 0x18441e88b070731)) (q (w 0x3ac0358511075e 0x5ac74787db0aea 0x14f412f80610fee 0xc41be811b01ce) (w 0x4438681dd102a 0x4c0028811101e 0xa404180150c9a 0x46405805700be)))) (q (q (q (w 0x2d8c2cd4013808a 0x28a47a1865915b2 0x4412f800b0b0a 0x165a00ac61d0026) (w 0x305c3fb808f0a2a 0xd3c7118f97049a 0x4c008800b1452 0x301c0cf88ee8063)) (q (w 0xc941948f6b17ce 0x33c3d688050062 0x20445ad80f10dee 0x4400580db01fa) (w 0x205440d80930026 0x152018c011000e 0xc60188045800a 0x30c202bc6a307d1))) (q (q (w 0x394c31e87730d06 0x1fdc21587b50cda 0x14dc38a824d04ba 0x1a0c2b48d2c80bf) (w 0x361c55b80a51ca6 0x3f402f834f064a 0x4400380130016 0x206c38a8c2d0c02)) (q (w 0x2052018c031102e 0xc40088007002a 0x1744ea4015808a 0x161440886a5099e) (w 0x4400580930632 0x2a4c5ad88108063 0xc412f8c05011a 0x24c51483090632))))) (q (q (q (q (w 0xc600980110016 0xc6c40281690149 0x4c0088007014e 0x5400280550062) (w 0x55c0ff40159032 0x3f4018c1030022 0x560088015036a 0xc600881b50061)) (q (w 0x24a00ac015101d 0x208a022c0150776 0x3cc007815b0636 0x335c0188e9f01f2) (w 0x6d406d800510de 0x2042002c011008a 0x2c66b871706e6 0x140088045036a))) (q (q (w 0x2072002c817002a 0x11400881b519b2 0x4540294031800a 0x1401888a100a7) (w 0x16da002c011008a 0xd3c1be83251e8e 0x1c06d88150c3a 0x1140da801304be)) (q (w 0x440058015000a 0x114029881c800b 0x272002c0050022 0x2140328153021a) (w 0x4ca003c16701f6 0x59c003800f02fa 0x145425e87f704e6 0x20140948a5317e2)))) (q (q (q (w 0x1a94196831b102e 0xd3a008cddb1036 0x3fcc009c0a113fa 0x205200ac32d100a) (w 0xedc5de83b50762 0x257c3fc8bc301ce 0xd3c3fb89cf1716 0x5740b38c831c46)) (q (w 0x267c0cc814306a2 0x2cfc00a81190a0a 0x10ec00886c11026 0x52008c005065a) (w 0x2a40e94015834a 0x62c03f806700e2 0x1fdc0b38007001e 0x42428a851f097a))) (q (q (w 0xc6c4028129116a 0x4440b80151036 0x4a003c80b065a 0x2032008c32d02c2) (w 0x1e22003c80f000e 0x50a009cf8105fe 0x204200ac0050a0a 0x5440074007800e)) (q (w 0x6440764031830e 0x1fda022c1d701fe 0x541a881671faa 0x5621d8505027e) (w 0x5600a80cf1009 0x206c18c83090025 0x2c0228a29002a 0x16200ac80d0027)))))) (q (q (q (q (q (w 0x1a022c0c90316 0x1e408880f002a 0x5618c8309009d 0xcb400a80c51035) (w 0x2064003864d1016 0x2042003c811101a 0x203c40680070026 0x5244c08a9e800f)) (q (w 0x154c4ff86e68027 0x1ddc0094015897e 0x388c37b8c83139e 0x441968b3f069e) (w 0x28c065401386b2 0x113c2c9874b06c6 0x25642138a8b075a 0xc2457e8bab17e2))) (q (q (w 0xa4435283190d8e 0xcb459f84491036 0x13e00288130022 0x4c152820d0139) (w 0x4a402786c1133e 0x205c4098011100a 0x464058005000e 0xb040ef803902dd)) (q (w 0x2fc44ac81a1202a 0xc643638249031e 0xcb435284cf0636 0xcb400a40138156) (w 0x1dc0e0807a802b 0x59c5fe83b512aa 0x1043fb8815133e 0x2ac009881b102e)))) (q (q (q (w 0x4400384491cc6 0x2302008c80b000a 0x49c7968675027a 0x4e19684db003a) (w 0x7a4740874d0ed5 0x16ac33e84350426 0xd6422784551386 0x3cd45d5812a8073)) (q (w 0x9ec3d38de28083 0xfac2928f6f0f92 0x744ff890d1a72 0x761ac832d097e) (w 0xe2008c0111021 0x78424f88df07da 0x14409832d0892 0xd6400a81a6809f))) (q (q (w 0x13c12f8ddb069e 0x204c03c80e91036 0x193438f832d167e 0x1400386d90022) (w 0x262008c8111016 0x7fa00acb470c52 0x36c07e82d503c6 0x2604371404f83ae)) (q (w 0x32ec64189ff0eee 0x133c148881306b2 0x11242ad8e95097e 0x14e002800b16b6) (w 0x10bc1ce8551052d 0xbc244835906ea 0x14c28a8813093e 0x2c51480fd0892))))) (q (q (q (q (w 0x44003804f000a 0x5e4088800e800f 0x5d459d80328023 0xbe06d820904ae) (w 0x1e40780071021 0x644007818b012d 0xf545a64033830e 0x14004837120d6)) (q (w 0xd7c2f689c2809f 0x206c1ac81aa80a7 0x72c34f8ea71026 0x4202cc0050706) (w 0x1a02ec1cb01fe 0xa6c753405980b2 0x72c34e881b000a 0x1c36c80590e3a))) (q (q (w 0x1440940599022 0x310407d819080bf 0x382410c803280c3 0x205440b86eb00c2) (w 0x72c24987470052 0x16402f8007101e 0x1b5435188ce80c3 0x3d0c59f897c80cb)) (q (w 0x1944aa83dd1bca 0xcb42c785e90bda 0x205c40583590c3a 0x17402f857d101a) (w 0x16440781cb0e8e 0xa440a8061000e 0x1344242405d800e 0x205c7f9880d100a)))) (q (q (q (w 0x16403081cb0e8e 0x166408805d000e 0x10ec24980b91851 0x34d43fb405d800a) (w 0x202c287832d054a 0x7240168059102e 0x17461a82a703da 0x10ec05c81250346)) (q (w 0xb600280070926 0x124c06d81ed0dc9 0x3414717837080bb 0x14249843b0606) (w 0x19607382c080c3 0x6a40308e091a5a 0x41440a8711065a 0x124c21d8029102e))) (q (q (w 0x297c65e857280c3 0xa401686df00c2 0x14003849300b2 0x6a40328488805b) (w 0x294c2fb81d880c3 0x206c18c83ab0612 0x25a431386290522 0x1419688130352)) (q (w 0x1c4692832280cb 0xe2c0b381b7001e 0x4a42a380890806 0x311471583b50846) (w 0x3e5c3fb89690c36 0xa440a832d0352 0x19e003871100b2 0x19403380151009))))))) (q (q (q (q (q (q (w 0x203440b8813102a 0x1c01481b51016 0x1ae002802d00b2 0xa440a806700c9) (w 0x19602c880d000e 0x204c1ac82910261 0x393a033c005101a 0x2ec0cd89e9097e)) (q (w 0x1c44076811101de 0x204c032880b00ce 0x164003880d102e 0x196002802d00d6) (w 0x3b40908af3039d 0x202c033c0fd032e 0x204c40a8805002a 0xa40358065000a))) (q (q (w 0x2044016800700b2 0x204c2bb8814802b 0x164016c029000a 0x44a032c015000e) (w 0x5340cb8325033e 0x202c0888011174e 0xa40328105102a 0x19a008c015000e)) (q (w 0xa4405800d00ba 0x5401681050022 0x1e407800700b2 0x13ac255400d8596) (w 0xec003886d065a 0x1c4a9881b001a 0x346e0889c801b 0x52a006c0071036)))) (q (q (q (w 0x13ac0fb81e5016a 0x1c52a800c8023 0x560118818801b 0x319404f402d800e) (w 0x15f445a83291e06 0x1440986a50a3a 0x36c0eb891c8077 0xec40a880b037e)) (q (w 0x16619288b48077 0x1c016803b1031 0x3c2c40a400d801a 0x1c014851d065a) (w 0xe0c752403b801a 0x17600688170396 0x202c06d80590fdd 0xa428e8813102a))) (q (q (w 0x3400380050396 0x57a006c03b00ba 0x1a9463283d90632 0x147445a83490a3a) (w 0x3c2a016c02d000e 0x202c06d87ef064a 0x204c40a8985020a 0xa400680070a3a)) (q (w 0x25a006c005005a 0x84003403b830a 0xb40148815001a 0x3abc45a40079022) (w 0x40c16b8325033e 0x360da80db01ce 0xcb408385231169 0xb606d814a8043))))) (q (q (q (q (w 0x1660e583830d41 0x17640b8771101d 0xc6c4028181101d 0x176003805d1036) (w 0xe2032c3a9000d 0x1e7c40a40678026 0x238480c85e90f26 0x1ae38a84ff06ee)) (q (w 0x203403580671009 0x17c003854f102e 0x19e196881b00ba 0x345a015c4ff0055) (w 0x1fdc0b58bfd1ca6 0x205401588050ffa 0x19c40b85370156 0x1c407881b065a))) (q (q (w 0x5c405d8a7c80cf 0x36c40680ef0116 0x1ae02f880b03ae 0x1c38a80570da1) (w 0x12fc2f4803480af 0x1fdc21587b500ae 0x1c1a787fd049a 0x1ed414a8e52806b)) (q (w 0x263c0a340578a6e 0x67c02b80718fee 0x201401a832517ce 0x2c07e85370056) (w 0x205c405880d01b6 0x206c407806700d6 0xae02e805f000e 0x1c2a7832d0081)))) (q (q (q (w 0x174015805f101a 0x3c0138094806b 0x90c0268207036e 0x5545f381590216) (w 0x3f429b81690252 0xd440580db014e 0x1c015880f12c6 0x6bc0b58070804f)) (q (w 0xa440a81a90a6e 0x1c5c02c81831016 0x203c40b8819092a 0x2012013c007004e) (w 0x136426f880d0302 0xae00385f713aa 0x382c0b981bf1c59 0x544007844301ee))) (q (q (w 0x36c0eb80ff03c6 0x11146824035800a 0x351c5c78a770322 0x106248843b0a6e) (w 0x6c459a841f0cd5 0x2054343822109d6 0x5a419881430276 0x202c23684f90172)) (q (w 0x1c05f880d03ae 0x1430d80230d82 0xcb457e831912c6 0x9c01181d71016) (w 0xcc0e88abc809b 0xcc440a84eb0022 0x2e4016880b1a72 0x8c05f880d0d4a)))))) (q (q (q (q (q (w 0x134011831912c6 0x9a008c819004e 0x84013402d8046 0x33406a800e8043) (w 0x13e452180d3102a 0x36c18c800702d2 0x258c01380a70016 0x2e4010880a8067)) (q (w 0x44016803312c6 0x4601380bf101a 0x35404a821d0335 0x8600280b90276) (w 0x6ca008c0111031 0x1a2c010402d800a 0x294c4a940218286 0x254c2108889004e))) (q (q (w 0x1a94559805f004e 0x2054406880b12a6 0x125c014802700be 0x1c5c1c1811700b2) (w 0x202a019c011000e 0x9c02f88150f86 0xce01980110052 0x20542be800d1ba1)) (q (w 0x9c4a9802900be 0x1c0da85db101a 0xc2006c0330022 0x460da80db029a) (w 0x14a006c00d102d 0x188c7da8301003a 0x27fc69c890d119e 0x60427f880d06b2)))) (q (q (q (w 0xcb40168813100a 0x206c00680070a9e 0x1ca00ec80b000a 0x82c0368f43023a) (w 0x1c2a7861d198e 0xc02013c00d065a 0x30643ea8d8b03f6 0x4c029844f0072)) (q (w 0x2054020880d06b2 0xcb40168813004e 0x206c00680070a9e 0x4e4058005003a) (w 0x188c18483191dc9 0x23e401588b50c4a 0x203c40985eb13aa 0x34009880b065a))) (q (q (w 0x12e410b4013800a 0x294404a880d0176 0x3dac0ed817102f6 0x2f9c29b802f033e) (w 0x97c1a7832501fa 0x1c4078813006a 0x4c00580db001a 0x188c788401d800a)) (q (w 0x23e440684c70c4a 0x17ac015806513aa 0x7440d880f1026 0x4e002800d0026) (w 0x76397876b01a1 0xa8a011c0230025 0x163c00e867b0002 0x189474689f3177e))))) (q (q (q (q (w 0x2bf445a83090632 0x1a9400985eb13aa 0xcb4011800d006e 0x94043400180be) (w 0x1454290834f0612 0x2bf445a8c050c4a 0x1c196800104be 0x3432687190026)) (q (w 0x1b6434780230d82 0x1ffc1bf80908003 0x2bfc05c81690fe2 0x40416f89d5097e) (w 0x11b4003800110b6 0x3432687190026 0x1b6434780230d82 0xe5432d4001800a))) (q (q (w 0x19e444488b5068e 0x38c41798591177e 0x4c01185eb0d4a 0x5c40774007801a) (w 0x17c2f589d5000e 0x4011800d03ae 0x201405c8094800f 0x1de479c8171101a)) (q (w 0xc2451488790f0a 0x1c12f83190636 0x415880db0016 0x8c00980bf001a) (w 0x4c72f800c8003 0x440c400780be 0x400381948003 0x4108880e8003)))) (q (q (q (w 0x54005c819000f 0x156c18c8f82801b 0x16cc5d98413021e 0x4e0b1857d0612) (w 0x10543a1818917dd 0x321c0098477080e 0xfa009c0010afa 0x4c408881d00fa)) (q (w 0x2c05f8017001a 0x344b1800100be 0x10a005c8191016 0x206c003846d003e) (w 0x4dc51f40138002 0xb4c0de8191001e 0x36c0eb8045014e 0x7405f8016803b))) (q (q (w 0x16a42c18013000e 0x206400080050016 0x8e000881c8017 0x43a012c03d101d) (w 0xa945c584b51f0a 0x24c2013c54f0fee 0x59c0e1817701c6 0x39401381bb041a)) (q (w 0x206c01e854f093a 0x2e40058815003e 0x70a015c0050032 0x205c3f887f70376) (w 0xac40884f90272 0x205440988050172 0x1c00f881b0016 0x202c00280230032)))))))) (q (q (q (q (q (w 0x1c00f881b0636 0xae40c80230032 0x160c44d801d0031 0x4c4cb80050002) (w 0xac00581d701b6 0x229413488968027 0xac06d81d70026 0x3722005c0010016)) (q (w 0x140e582930076 0x363438286d308be 0x4e00581cb0d66 0x30a45fa81eb12b5) (w 0x10ec52f85310efa 0x2034014880f1d4e 0x19144984019800a 0x1a2c070820708d2))) (q (q (w 0x4dc04b808b030a 0x36ec40283510396 0xa440a857d0636 0x2034009881b1026) (w 0x72c0118293102e 0x206c08f80050016 0x4e011880d0026 0x2c40d8359189d)) (q (w 0x4c7ad80051026 0xa4c40a8813102e 0x2c0e580290046 0x13c007400b800a) (w 0x1407280b708d6 0x2541168982801f 0x9747cb82ef181e 0x42009c0010016)))) (q (q (q (w 0x6c06140118682 0xd04498830d0386 0x6e00280b90476 0x5940408d79025d) (w 0x2a00ec06f02ce 0x124023402b948a 0xb600280c31852 0x7c40880271035)) (q (w 0x24c40dc802c804f 0x127440a800f0c66 0x59c0b2801d1bb6 0xf434780b9004e) (w 0xc6c06b88050016 0x2044012801f1036 0x202c000800b0046 0x2c0028020801f))) (q (q (w 0x242dc8da88043 0x2cc621854903de 0x203c74e80190952 0x206438580b910ba) (w 0x206401488150f86 0x1400588131016 0x3c42e881b12c6 0x3e403440098046)) (q (w 0x7400d81b90802 0xc6400987f702ce 0x2e440d849d014e 0xf406d82b10482) (w 0x3e005868f1022 0x3c00389630be9 0x3c0088818801f 0x205c40680230012))))) (q (w 0x22ac27a804a8013 0x203c74e8ae9029e 0x258a007c70f000e 0x3c00f881b00fa) (w 0xa43e188148023 0x44409880b1032 0x24011880d001e 0x7c0050016)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,1148538312040022161),(2,229),(3,991318),(4,15033303124),(5,40),(6,2031740),(7,132503365877844),(10,16644014167),(11,136353669955668),(16,120960574554269),(17,254),(20,2040039),(21,3691372576),(30,17114521721),(40,563016481458429969),(42,16644735102),(45,1148554809278431447),(47,100),(48,549710667370013796276510318633),(49,819724409534857270),(83,105015642398841),(86,626470203323745093644720726057),(88,1148557008301646037),(109,1499315),(130,16711622710),(178,1148550408010178705),(191,140204713124023),(202,2039910),(218,16711622839),(219,10537312390),(234,1148554809278374071),(291,1026889442101305385),(328,138552692973661),(473,136904298946775),(520,1148554809748234455),(555,69520577224711166858862737),(596,1153061708514386092),(601,9408979020803848446135),(697,1080992019110461481),(777,1148550411634614491),(851,132503634845841),(855,9445881521099398504638),(938,3320765255823988736044),(993,463926292795285545),(1066,77380144857960215316136109),(1110,1148519072331612183),(1129,1153061708313116883),(1156,140754603188460),(1160,563012082606932016),(1184,1148557009912398008),(1201,1278077),(1222,1148550411231813822),(1223,9664012297),(1318,1062946280693661733),(1436,9408979025202364735701),(1477,6510313489),(1493,68726255427661),(1514,53332488609824),(1532,140204713058519),(1533,8892262985418631422092),(1550,56631627382820),(1571,1148536114828992690),(1618,1153061707440439407),(1626,130298906689604),(1752,1153058409375604949),(1768,56630687997974),(1784,1148554809278390456),(1829,60480052568151),(1838,1148538315932745878),(1908,4827785482278566801817606686490711),(1946,68726255476821),(2041,10469777441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753257 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x934353898f03bd 0x67c0e2820710aa 0x1a0435d85151dd2 0x184c3578701076a) (w 0x263438780db0c66 0x329472540118016 0x29c0038011102a 0x75440d88131032)) (q (w 0x8c387880d0966 0x1e0028009001e 0xa438685731b61 0x205a004c00b000a) (w 0xf40564007800e 0x193440d88190016 0x3c0318860801f 0x1f0c005400f8002))) (q (q (w 0x8c00a800e8023 0x2052007c0071022 0x203c08288130022 0x15cc0118b391282) (w 0x193440d800f0052 0x3e0058005000e 0x206c011817f0019 0x244402f400d801e)) (q (w 0x2c003841504be 0x2a006c00d1022 0x2032007c005048e 0x13e4010400d801a) (w 0x2c400a880e8027 0x5b400940159036 0x14418d87f7100a 0x8c00a88190016)))) (q (q (q (w 0x400b800d000e 0x203400480228027 0x4c00680070c9a 0x154004c449000f) (w 0x3cd43aa400d8002 0x2eac5ea83090056 0x293460e4013800e 0x1d45fd83b50c16)) (q (w 0x6da00ac16702ca 0x540018e5d01f6 0x12a40b3816508ae 0x12a410480131fe6) (w 0xa441ac8b8b0fee 0x204c40a881b1016 0x1400480071022 0x311a001c70b0052))) (q (q (w 0x2fe400180db036a 0x182001c023001a 0x2c38088d3064a 0x1c1465a89088013) (w 0xd64007857d1036 0xa44098817102a 0x344088005000e 0x258a001c0030046)) (q (w 0x2431c83b509fa 0x37c40ca81050a6a 0x1254386805b0766 0x8c0018bf91036) (w 0x10440148573001a 0x2c00680230006 0x17a001c80f000a 0xa440a80030022))))) (q (w 0x36c4564005801a 0x414405881d1ba2 0x1c0018005001a 0x3401488150002) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3914,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z2790⟩,⟨⟨(R Z298 u69 69),Z4133,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2205,(R u121 Z2939 121)⟩,⟨Z618,(R u85 Z1493 85),Z2372,(R Z3262 u123 123)⟩,⟨(R Z906 u17 17),(R u36 Z1775 36),(R u121 Z2516 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3945,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),Z2046,Z2813⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R Z3104 u122 122)⟩,⟨(R u30 Z683 30),(R u30 Z1520 30),Z2394,(R Z3316 u96 96)⟩,⟨Z941,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u121 Z2102 121),Z2850⟩,⟨Z469,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2330,Z3158⟩,⟨(R u79 Z756 79),(R u79 Z1598 79),(R u79 Z2421 79),Z3385⟩,⟨Z972,(R u37 Z1910 37),Z2639,Z3747⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4062,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1201,Z2158,Z2888⟩,⟨(R Z508 u76 76),Z1429,Z2352,Z3231⟩,⟨(R u32 Z793 32),Z1730,Z2467,Z3470⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R Z2696 u100 100),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3923 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u36 Z2017 36),Z2794⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1256 u17 17),(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨(R u79 Z645 79),(R u32 (R u30 Z1504 30) 32),Z2376,Z3293⟩,⟨Z922,Z1808,Z2548,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3953,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2053,Z2824⟩,⟨(R u1 Z415 1),(R (R Z1337 u94 94) u122 122),(R u37 Z2290 37),(R u57 Z3112 57)⟩,⟨(R Z693 u142 142),(R u32 Z1557 32),(R Z2407 u15 15),Z3320⟩,⟨Z945,(R u37 Z1875 37),Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),Z2117,(R Z2856 u117 117)⟩,⟨Z479,Z1372,Z2336,Z3186⟩,⟨(R u79 Z762 79),(R u32 (R u30 Z1609 30) 32),(R u79 Z2427 79),Z3418⟩,⟨Z982,(R u101 Z1932 101),(R Z2645 u123 123),Z3754⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4115,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1215,(R Z2168 u122 122),Z2907⟩,⟨Z528,(R (R Z1445 u76 76) u96 96),Z2356,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z807 79),Z1756,Z2474,Z3475⟩,⟨Z1029,(R u37 Z1971 37),Z2753,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3931 u12 12) u76 76),Z35,Z35⟩,(R u30 (R u21 Z1081 21) 30),Z2025,Z2798⟩,⟨⟨(R Z378 u136 136),Z4146,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1274 121),Z2250,Z3095⟩,⟨(R u79 Z656 79),(R u32 (R u30 Z1511 30) 32),Z2380,Z3301⟩,⟨Z926,(R (R Z1813 u97 97) u100 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4017,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R Z2832 u53 53)⟩,⟨(R u65 Z434 65),Z1341,(R u101 Z2307 101),(R Z3129 u53 53)⟩,⟨(R Z718 u94 94),Z1566,(R u79 Z2412 79),Z3325⟩,⟨(R Z957 u17 17),(R u101 Z1891 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2863⟩,⟨Z492,Z1381,Z2342,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u79 Z771 79),Z1712,Z2437,Z3425⟩,⟨Z989,(R u101 Z1936 101),Z2677,Z3765⟩⟩,⟨⟨⟨Z284,Z4121,Z284,Z284⟩,Z1224,Z2188,Z2911⟩,⟨(R (R Z537 u12 12) u15 15),(R u30 (R u21 Z1452 21) 30),Z2362,Z3245⟩,⟨Z883,(R (R Z1761 u97 97) u100 100),Z2483,Z3493⟩,⟨Z1037,(R u101 Z1985 101),Z2767,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3937 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R u36 Z2030 36),(R Z2804 u117 117)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,Z1288,(R (R Z2271 u76 76) u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨Z671,(R u32 (R u30 Z1515 30) 32),Z2385,(R Z3312 u96 96)⟩,⟨(R Z930 u81 81),(R u36 Z1825 36),Z2580,Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R u57 Z2080 57),Z2840⟩,⟨Z455,Z1358,(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨(R Z722 u94 94),Z1592,Z2416,Z3352⟩,⟨Z967,(R u37 Z1906 37),Z2626,Z3694⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1195,Z2145,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z504,(R Z1392 u123 123),Z2346,Z3211⟩,⟨(R u79 Z775 79),(R u36 Z1726 36),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩,⟨Z1001,(R u101 Z1941 101),Z2684,Z3810⟩⟩,⟨⟨⟨Z290,Z4125,Z290,Z290⟩,(R Z1233 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨(R u79 Z555 79),(R u85 Z1484 85),Z2368,Z3257⟩,⟨Z898,(R u36 Z1771 36),Z2487,Z3501⟩,⟨Z1041,(R u101 Z1995 101),Z2771,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3916,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z2009,Z2791⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4134,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 Z1245 57),Z2207,(R u121 Z2940 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1496 u94 94),Z2373,(R Z3263 u123 123)⟩,⟨(R Z908 u17 17),Z1782,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1128 u94 94),Z2047,Z2814⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1316,(R u37 Z2278 37),Z3105⟩,⟨(R u30 Z685 30),(R u30 Z1525 30),Z2399,Z3317⟩,⟨Z942,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u121 Z2106 121),Z2851⟩,⟨Z476,Z1368,Z2332,(R u30 Z3168 30)⟩,⟨(R u79 Z757 79),(R u79 Z1599 79),(R u79 Z2424 79),Z3412⟩,⟨Z979,(R u37 Z1911 37),(R Z2641 u123 123),Z3749⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4063,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u32 Z1202 32),(R Z2164 u122 122),Z2896⟩,⟨(R Z509 u76 76),Z1435,Z2353,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z797 32),Z1732,Z2468,Z3471⟩,⟨Z1017,(R u37 Z1961 37),(R Z2697 u100 100),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3924 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2019,Z2795⟩,⟨⟨(R u79 Z343 79),Z4141,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1265 121),(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨(R u79 Z647 79),(R u30 Z1506 30),Z2377,Z3295⟩,⟨Z923,Z1809,Z2551,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2057,Z2826⟩,⟨(R u1 Z420 1),(R Z1338 u122 122),(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨Z698,(R u32 Z1558 32),(R Z2408 u15 15),Z3321⟩,⟨Z946,(R u37 Z1879 37),Z2607,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1180,Z2122,(R Z2858 u117 117)⟩,⟨(R Z480 u12 12),Z1373,Z2339,Z3187⟩,⟨(R u79 Z763 79),(R u32 Z1614 32),(R u79 Z2428 79),Z3420⟩,⟨(R Z983 u81 81),(R u101 Z1933 101),(R Z2646 u123 123),Z3755⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4116,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1218,(R Z2169 u122 122),Z2908⟩,⟨Z532,(R (R Z1446 u76 76) u96 96),Z2358,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z812 79),Z1757,Z2478,Z3488⟩,⟨Z1030,(R u37 Z1972 37),Z2764,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3932 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),Z2026,Z2799⟩,⟨⟨Z385,Z4147,Z385,Z385⟩,(R u121 Z1277 121),Z2252,Z3096⟩,⟨(R u79 Z657 79),(R u32 (R u30 Z1512 30) 32),Z2381,Z3302⟩,⟨Z927,(R (R Z1814 u97 97) u100 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4018,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z2837⟩,⟨(R u65 Z437 65),Z1352,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨Z719,Z1571,Z2413,Z3326⟩,⟨(R Z959 u17 17),(R u101 Z1895 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1190 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z495,(R Z1389 u123 123),Z2343,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u79 Z772 79),(R u36 Z1723 36),Z2439,Z3427⟩,⟨Z990,(R u101 Z1937 101),Z2678,Z3769⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,Z1227,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2923 57)⟩,⟨(R u79 Z550 79),(R u30 (R u21 Z1456 21) 30),Z2365,Z3246⟩,⟨Z894,(R (R Z1762 u97 97) u100 100),Z2484,Z3495⟩,⟨Z1038,(R u101 Z1986 101),Z2768,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3938 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),Z2031,Z2806⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u30 Z1293 30),(R (R Z2273 u76 76) u100 100),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u30 Z674 30),(R u32 (R u30 Z1516 30) 32),Z2387,(R Z3313 u96 96)⟩,⟨(R Z932 u81 81),(R u36 Z1831 36),Z2583,Z3612⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R u121 Z2093 121),Z2841⟩,⟨Z459,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨(R Z723 u94 94),(R u79 Z1595 79),(R u79 Z2417 79),Z3357⟩,⟨Z969,(R u37 Z1907 37),Z2627,Z3742⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4057,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u32 Z1197 32),Z2152,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z505,(R Z1393 u123 123),Z2347,Z3225⟩,⟨(R u79 Z776 79),(R u36 Z1727 36),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3447⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1957,Z2686,Z3813⟩⟩,⟨⟨⟨Z291,Z4126,Z291,Z291⟩,(R Z1234 u96 96),Z2197,(R u57 Z2927 57)⟩,⟨(R u79 Z556 79),(R u85 Z1487 85),Z2369,(R Z3258 u123 123)⟩,⟨Z899,(R u36 Z1772 36),Z2488,Z3503⟩,⟨(R u21 Z1044 21),(R u101 Z1996 101),(R Z2776 u53 53),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3918 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z2011,Z2792⟩,⟨⟨(R u79 Z331 79),Z4137,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1248 57),Z2214,(R u121 Z2941 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 (R u30 Z1501 30) 32),Z2374,Z3291⟩,⟨Z920,Z1785,Z2541,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2051,Z2815⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1328,(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨(R u30 Z687 30),Z1553,(R Z2404 u15 15),Z3318⟩,⟨Z943,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u121 Z2109 121),Z2852⟩,⟨Z477,Z1369,Z2333,(R u30 Z3178 30)⟩,⟨(R u79 Z760 79),(R Z1601 u96 96),Z2425,Z3415⟩,⟨Z980,(R u37 Z1913 37),(R Z2642 u123 123),Z3752⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,Z1205,(R Z2166 u122 122),Z2900⟩,⟨(R Z511 u76 76),(R (R Z1441 u76 76) u96 96),Z2354,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1737 u33 33),Z2472,Z3472⟩,⟨Z1020,(R u37 Z1969 37),(R Z2698 u100 100),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3929 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u36 Z2022 36),Z2796⟩,⟨⟨(R u79 Z344 79),Z4144,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1268 121),(R Z2221 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z648 79),(R u30 Z1507 30),Z2378,Z3296⟩,⟨Z924,Z1810,Z2560,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3957,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R Z2058 u100 100),(R Z2829 u53 53)⟩,⟨(R u1 Z421 1),(R (R Z1339 u94 94) u122 122),(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨Z702,(R u32 Z1560 32),Z2409,Z3322⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2610,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2135,Z2859⟩,⟨(R Z481 u12 12),Z1375,Z2340,Z3198⟩,⟨(R u79 Z764 79),(R u32 (R u30 Z1620 30) 32),Z2429,Z3422⟩,⟨(R Z984 u81 81),(R u101 Z1934 101),Z2674,Z3756⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4117,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1220,Z2170,Z2909⟩,⟨(R (R Z533 u12 12) u15 15),Z1447,Z2359,Z3239⟩,⟨Z818,Z1758,Z2480,Z3489⟩,⟨Z1033,(R u37 Z1974 37),Z2765,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3933 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 (R u21 Z1085 21) 30),(R u36 Z2028 36),(R Z2802 u117 117)⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,(R u121 Z1280 121),Z2255,Z3097⟩,⟨(R u79 Z660 79),(R u32 (R u30 Z1513 30) 32),Z2382,Z3304⟩,⟨Z928,(R u36 Z1819 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3602⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z2838⟩,⟨(R u65 Z441 65),Z1353,(R u101 Z2311 101),(R u121 Z3137 121)⟩,⟨(R Z720 u94 94),(R Z1579 u15 15),Z2414,Z3327⟩,⟨(R Z960 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1191 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z502,(R Z1390 u123 123),Z2344,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u79 Z773 79),(R u36 Z1724 36),Z2444,Z3428⟩,⟨Z992,(R u101 Z1938 101),Z2680,Z3773⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2366,Z3251⟩,⟨Z896,Z1765,Z2485,Z3496⟩,⟨Z1039,(R u101 Z1987 101),Z2769,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3939 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1108 85),Z2035,Z2811⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,Z1296,(R (R Z2274 u76 76) u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u30 Z677 30),(R u30 Z1517 30),Z2388,(R Z3314 u96 96)⟩,⟨(R Z933 u81 81),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2586,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),(R u121 Z2096 121),Z2842⟩,⟨Z465,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2325,(R u121 Z3150 121)⟩,⟨(R u79 Z753 79),(R u79 Z1596 79),(R u79 Z2418 79),Z3359⟩,⟨Z970,(R u37 Z1908 37),Z2630,Z3745⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4058,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1199 32),Z2154,Z2886⟩,⟨(R Z506 u76 76),Z1422,Z2348,Z3226⟩,⟨Z777,(R u36 Z1728 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3449⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1958,Z2688,Z3816⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,Z1235,Z2200,(R u57 Z2928 57)⟩,⟨(R u79 Z557 79),(R u85 Z1488 85),Z2370,(R Z3259 u123 123)⟩,⟨Z903,(R u36 Z1773 36),(R u57 Z2490 57),Z3505⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R Z2777 u53 53),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3922 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2016 36),Z2793⟩,⟨⟨(R u79 Z334 79),Z4139,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1251 57),(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 (R u30 Z1503 30) 32),Z2375,Z3292⟩,⟨Z921,(R Z1791 u33 33),Z2547,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2052,Z2823⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1336 u94 94) u122 122),(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨(R u30 Z690 30),(R u32 Z1554 32),(R Z2406 u15 15),Z3319⟩,⟨Z944,(R u37 Z1873 37),(R Z2593 u122 122),Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R Z2112 u97 97),(R Z2855 u117 117)⟩,⟨Z478,Z1370,Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z761 79),(R u32 (R u30 Z1608 30) 32),(R u79 Z2426 79),Z3417⟩,⟨Z981,(R Z1931 u166 166),(R Z2644 u123 123),Z3753⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,Z1214,(R Z2167 u122 122),Z2906⟩,⟨Z512,(R (R Z1443 u76 76) u96 96),Z2355,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z805 79),Z1755,Z2473,Z3473⟩,⟨Z1026,(R u37 Z1970 37),(R Z2699 u100 100),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3930 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1080 21),(R u36 Z2023 36),Z2797⟩,⟨⟨(R Z349 u69 69),Z4145,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3052⟩,⟨Z651,(R u30 Z1510 30),Z2379,Z3298⟩,⟨Z925,Z1811,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3557⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),Z2064,(R Z2830 u53 53)⟩,⟨(R Z429 u137 137),(R (R Z1340 u94 94) u122 122),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨Z704,(R u32 Z1562 32),Z2411,Z3323⟩,⟨Z956,(R u101 Z1889 101),Z2613,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4047,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨Z491,Z1378,Z2341,(R Z3205 u122 122)⟩,⟨(R u79 Z766 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2435,Z3424⟩,⟨(R Z985 u81 81),(R u101 Z1935 101),Z2675,Z3757⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4120,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1221,Z2183,Z2910⟩,⟨(R (R Z534 u12 12) u15 15),(R u30 (R u21 Z1449 21) 30),Z2361,Z3241⟩,⟨(R (R Z829 u76 76) u96 96),(R (R Z1760 u97 97) u100 100),Z2482,Z3491⟩,⟨Z1035,(R Z1983 u167 167),Z2766,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3936 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u36 Z2029 36),(R Z2803 u117 117)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,(R Z1282 u81 81),Z2261,Z3098⟩,⟨(R Z669 u69 69),(R u32 (R u30 Z1514 30) 32),Z2383,Z3307⟩,⟨Z929,(R u36 Z1822 36),Z2579,Z3604⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R Z1154 u151 151),(R u57 Z2076 57),Z2839⟩,⟨(R u65 Z450 65),Z1355,(R u101 Z2313 101),(R u121 Z3138 121)⟩,⟨(R Z721 u94 94),(R u79 Z1591 79),(R u79 Z2415 79),Z3328⟩,⟨(R Z962 u17 17),Z1905,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u32 Z1193 32),Z2144,(R (R Z2883 u64 64) u184 184)⟩,⟨Z503,(R Z1391 u123 123),Z2345,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u79 Z774 79),(R u36 Z1725 36),Z2450,Z3430⟩,⟨Z995,(R u101 Z1939 101),Z2682,Z3774⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,(R Z1230 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨Z554,(R u21 Z1462 21),Z2367,Z3252⟩,⟨Z897,(R u36 Z1770 36),Z2486,Z3500⟩,⟨Z1040,(R u101 Z1988 101),Z2770,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3943,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1109 85),Z2045,Z2812⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,(R u30 Z1305 30),(R (R Z2275 u76 76) u100 100),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u30 Z681 30),(R u30 Z1518 30),Z2390,(R Z3315 u96 96)⟩,⟨Z936,(R (R (R u36 Z1841 36) u52 52) u164 164),(R Z2588 u122 122),Z3632⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u121 Z2100 121),Z2849⟩,⟨Z466,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2329,(R Z3155 u117 117)⟩,⟨(R u79 Z755 79),Z1597,Z2420,Z3378⟩,⟨Z971,(R u37 Z1909 37),Z2636,Z3746⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4061,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u32 Z1200 32),Z2156,Z2887⟩,⟨(R Z507 u76 76),Z1424,Z2349,Z3227⟩,⟨(R u32 Z791 32),Z1729,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3469⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2691,Z3817⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4132,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),Z2201,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z558,(R u85 Z1490 85),Z2371,(R Z3260 u123 123)⟩,⟨(R Z904 u17 17),(R u36 Z1774 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3506⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),(R Z2778 u53 53),Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
