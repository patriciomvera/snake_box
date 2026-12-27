import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s2716604 : Store4 := (node (node (node (node (node (lf 57349) (lf 55530505150469) (lf 66528037642341) (lf 1966192)) (node (lf 5704687637) (lf 14027448519) (lf 1007667) (lf 5704687637)) (node (lf 1368229) (lf 9076798002144061472918) (lf 9445872513899808129212) (lf 1368229)) (node (lf 32988906012692) (lf 123710025162959) (lf 3162411) (lf 32988906012692))) (node (node (lf 13221568645) (lf 1468229558850871302) (lf 132507057627309) (lf 136353669906516)) (node (lf 1476558856) (lf 12396716465226540220432) (lf 1859795) (lf 1476558856)) (node (lf 3020201997) (lf 8255152219) (lf 141304359002337) (lf 3020201997)) (node (lf 1548349) (lf 53332689952801) (lf 3211591) (lf 1548349))) (node (node (lf 7305658333200028598407) (lf 114362498449544) (lf 132507192058063) (lf 126459138850916)) (node (lf 999903581619536014) (lf 6107619411) (lf 16712130775) (lf 999903581619536014)) (node (lf 12819243183) (lf 6510321749) (lf 9482770506747171700928) (lf 12819243183)) (node (lf 106115557187765) (lf 15504023779) (lf 3178861) (lf 106115557187765))) (node (node (lf 10134659219) (lf 14027432133) (lf 508967238281003088) (lf 10134659219)) (node (lf 55528894275589) (lf 9003002018649834406084) (lf 17114816699) (lf 55528894275589)) (node (lf 16174686383) (lf 1135030266232520908) (lf 3326217) (lf 16174686383)) (node (lf 140200686117039) (lf 61029942616135) (lf 1474612) (lf 140200686117039)))) (node (node (node (lf 1204357) (lf 15369609413) (lf 62129722662957) (lf 116561118134336)) (node (lf 117110136283283) (lf 14966972615) (lf 67076786634802) (lf 117110136283283)) (node (lf 1351817) (lf 136903762043093) (lf 69827176546398) (lf 1351817)) (node (lf 12148056213) (lf 15101321423) (lf 3309867) (lf 12148056213))) (node (node (lf 1543577607) (lf 15503909063) (lf 1135039063399170220) (lf 125358687682646)) (node (lf 12550627475) (lf 132506252353743) (lf 16980582645) (lf 12550627475)) (node (lf 15906250925) (lf 14832853147) (lf 141304358969537) (lf 15906250925)) (node (lf 4094124085) (lf 53332488618016) (lf 3162443) (lf 4094124085))) (node (node (lf 1188959098322862084) (lf 181425459019852) (lf 132507191861423) (lf 138553901154406)) (node (lf 794657) (lf 14295916691) (lf 2039929) (lf 794657)) (node (lf 16040452239) (lf 6241820749) (lf 3162371) (lf 16040452239)) (node (lf 139101174472885) (lf 59930162274341) (lf 3309935) (lf 139101174472885))) (node (node (lf 10403111059) (lf 15906480325) (lf 141303419363565) (lf 10403111059)) (node (lf 15369347237) (lf 9003002017000365523092) (lf 68727664902236) (lf 15369347237)) (node (lf 132504104607917) (lf 69825498701915) (lf 3277079) (lf 132504104607917)) (node (lf 1581121) (lf 468430992672604198) (lf 123157382692916) (lf 1581121)))) (node (node (node (lf 872488965) (lf 15369543813) (lf 68726792429613) (lf 126456722931776)) (node (lf 5838659603) (lf 16040714383) (lf 2007251) (lf 5838659603)) (node (lf 163831125229612) (lf 15101272277) (lf 9445881521099734106334) (lf 163831125229612)) (node (lf 2040001) (lf 17114587355) (lf 3211583) (lf 2040001))) (node (node (lf 4764917767) (lf 127008023044231) (lf 62129856897103) (lf 138552827412566)) (node (lf 270233571573268492) (lf 132506252353741) (lf 16980549861) (lf 270233571573268492)) (node (lf 1433647) (lf 1810525) (lf 141304224751857) (lf 1433647)) (node (lf 4362575925) (lf 8302034753247350751392) (lf 3293515) (lf 4362575925))) (node (node (lf 9887797121270329483268) (lf 14631420108) (lf 1144046262788341966) (lf 138555109113976)) (node (lf 6509830161) (lf 1744981) (lf 8389615707) (lf 6509830161)) (node (lf 62126769446959) (lf 123709890978005) (lf 3252619) (lf 62126769446959)) (node (lf 1564735) (lf 486445941139210276) (lf 3219847) (lf 1564735))) (node (node (lf 3556941843) (lf 6376005711) (lf 1153054011731837136) (lf 3556941843)) (node (lf 125906229436549) (lf 51682885648454) (lf 141304224768237) (lf 125906229436549)) (node (lf 3959857203) (lf 69825364451415) (lf 3178789) (lf 3959857203)) (node (lf 35738289143840) (lf 1108016365720846502) (lf 138550545711156) (lf 35738289143840)))) (node (node (node (lf 2483200005) (lf 1630279) (lf 132507057823949) (lf 139650862661696)) (node (lf 14429642887) (lf 62128917192781) (lf 2023603) (lf 14429642887)) (node (lf 3288703013) (lf 1117015867454570708) (lf 9445881518900173848766) (lf 3288703013)) (node (lf 4228341787) (lf 17114587343) (lf 3350935) (lf 4228341787))) (node (node (lf 13355786375) (lf 13356277897) (lf 69826438291535) (lf 131956428636256)) (node (lf 10805797015) (lf 1728595) (lf 16443547829) (lf 10805797015)) (node (lf 4228243495) (lf 6241869909) (lf 141304224686273) (lf 4228243495)) (node (lf 8389140541) (lf 9445746396616225063072) (lf 3277149) (lf 8389140541))) (node (node (lf 7674638256168252850312) (lf 5436448781) (lf 1974385) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 46734747664404) (lf 17114833147) (lf 15100813457)) (node (lf 62126769446929) (lf 139103322218709) (lf 3326211) (lf 62126769446929)) (node (lf 1432213954964701230) (lf 1062975421309026468) (lf 117657408552976) (lf 1432213954964701230))) (node (node (lf 434197) (lf 5302181903) (lf 1153054011731607728) (lf 434197)) (node (lf 15503581351) (lf 9076798002144061571270) (lf 139104127525053) (lf 15503581351)) (node (lf 12550824083) (lf 12913288357382577635406) (lf 3326245) (lf 12550824083)) (node (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 1753174) (lf 9445602264933595480224))))) (node (node (node (node (lf 155653) (lf 55531042021381) (lf 1941613) (lf 2031736)) (node (lf 5704425477) (lf 14966989007) (lf 811091) (lf 5704425477)) (node (lf 1368201) (lf 9076798001593970114710) (lf 9335178535360133824700) (lf 1368201)) (node (lf 29140413874196) (lf 140202833862871) (lf 3195179) (lf 29140413874196))) (node (node (lf 11074183301) (lf 14430101703) (lf 139104127590605) (lf 138552693194836)) (node (lf 2147663880) (lf 15101206735) (lf 1859763) (lf 2147663880)) (node (lf 7315234853) (lf 6376087635) (lf 141304359002305) (lf 7315234853)) (node (lf 35738222026805) (lf 53332622934096) (lf 3227975) (lf 35738222026805))) (node (node (lf 1122313) (lf 118760544960648) (lf 132507192058031) (lf 131956697071716)) (node (lf 1318945) (lf 5839151123) (lf 17114783975) (lf 1318945)) (node (lf 16040468655) (lf 6510321741) (lf 9482770506746634698944) (lf 16040468655)) (node (lf 139101174472891) (lf 15436906723) (lf 3309933) (lf 139101174472891))) (node (node (lf 10403094675) (lf 14832771277) (lf 508967238281003056) (lf 10403094675)) (node (lf 1315079681447600132) (lf 8117540287063797563540) (lf 16846119099) (lf 1315079681447600132)) (node (lf 132504104607919) (lf 1135028616763703500) (lf 3178765) (lf 132504104607919)) (node (lf 17114341567) (lf 61029808365639) (lf 105565196386356) (lf 17114341567)))) (node (node (node (lf 1204359) (lf 13758931077) (lf 68727060930637) (lf 117660629778496)) (node (lf 117110136283269) (lf 16040714439) (lf 2023669) (lf 117110136283269)) (node (lf 1450121) (lf 15101272279) (lf 69827176546366) (lf 1450121)) (node (lf 9002857884217955877012) (lf 17114603743) (lf 3326251) (lf 9002857884217955877012))) (node (node (lf 2617319431) (lf 14430036103) (lf 1135037413527748780) (lf 126458199326806)) (node (lf 14698111123) (lf 15101206733) (lf 16712114405) (lf 14698111123)) (node (lf 12684992677) (lf 16846151899) (lf 141304358904033) (lf 12684992677)) (node (lf 68723570860085) (lf 123710025212065) (lf 3195211) (lf 68723570860085))) (node (node (lf 1122439) (lf 1695949) (lf 140203773452495) (lf 139653412798566)) (node (lf 4362346513) (lf 14698602707) (lf 1153058410315284696) (lf 4362346513)) (node (lf 8781505959783715618958) (lf 8389369941) (lf 3187075) (lf 8781505959783715618958)) (node (lf 139101174472877) (lf 486445941139456068) (lf 3342703) (lf 139101174472877))) (node (node (lf 12013723795) (lf 15906611405) (lf 132507192107217) (lf 12013723795)) (node (lf 15369412773) (lf 9003002018649834291348) (lf 68727664902204) (lf 15369412773)) (node (lf 16174817457) (lf 53332690001999) (lf 3293463) (lf 16174817457)) (node (lf 35738356260913) (lf 495453140528185382) (lf 125356405981236) (lf 35738356260913)))) (node (node (node (lf 1409359877) (lf 125908377247941) (lf 13429734148748914294828) (lf 131954281152576)) (node (lf 5838659591) (lf 1712209) (lf 2056439) (lf 5838659591)) (node (lf 1433773) (lf 136904298930389) (lf 9445881521099734106302) (lf 1433773)) (node (lf 16644571316) (lf 140202699579599) (lf 3277119) (lf 16644571316))) (node (node (lf 9597689991) (lf 1035945575865442438) (lf 62129856897071) (lf 139652339056726)) (node (lf 414348759649124364) (lf 16175079633) (lf 16980549845) (lf 414348759649124364)) (node (lf 3288719399) (lf 53332555817045) (lf 141304224751841) (lf 3288719399)) (node (lf 68723839311925) (lf 9445746397716005191840) (lf 3342667) (lf 68723839311925))) (node (node (lf 11745239183) (lf 5436448837) (lf 1080995317645164718) (lf 139654620758136)) (node (lf 6510092321) (lf 51132995510293) (lf 8389615675) (lf 6510092321)) (node (lf 62125695688721) (lf 139103322218715) (lf 3260675) (lf 62125695688721)) (node (lf 69823350956091) (lf 130307497435301) (lf 98965710602256) (lf 69823350956091))) (node (node (lf 5704425491) (lf 7449747535) (lf 1153054011731837104) (lf 5704425491)) (node (lf 1368103) (lf 51682885648406) (lf 141304224653533) (lf 1368103)) (node (lf 3557187603) (lf 69825364418639) (lf 3195173) (lf 3557187603)) (node (lf 292768064666468384) (lf 1071983720075411622) (lf 139650057355316) (lf 292768064666468384)))) (node (node (node (lf 4630814725) (lf 56630687948871) (lf 132507057823917) (lf 123159530176596)) (node (lf 2214780949) (lf 53331750395921) (lf 2056419) (lf 2214780949)) (node (lf 4094042157) (lf 1794139) (lf 9408965512754617893054) (lf 4094042157)) (node (lf 8254906427) (lf 1843297) (lf 3178821) (lf 8254906427))) (node (node (lf 11208417415) (lf 14027382921) (lf 69826438291503) (lf 136354475212896)) (node (lf 12819112087) (lf 5839167571) (lf 16443416757) (lf 12819112087)) (node (lf 7449468967) (lf 8389369947) (lf 141304224555201) (lf 7449468967)) (node (lf 68723570810925) (lf 1859683) (lf 3211615) (lf 68723570810925))) (node (node (lf 1543675923) (lf 6241755205) (lf 62129856946281) (lf 1543675923)) (node (lf 15101075617) (lf 50583239688212) (lf 16980599003) (lf 15101075617)) (node (lf 11216124826914795126800) (lf 139103322218701) (lf 3350935) (lf 11216124826914795126800)) (node (lf 12953575611) (lf 1099004218327990436) (lf 123154966773776) (lf 12953575611))) (node (node (lf 696341) (lf 7449862223) (lf 1153054011597390000) (lf 696341)) (node (lf 15503515783) (lf 8191327264458147414166) (lf 9445872513900345131228) (lf 15503515783)) (node (lf 1482805) (lf 123710025195735) (lf 3211559) (lf 1482805)) (node (lf 1613893) (lf 62129454243941) (lf 1835104) (lf 1613893))))) (node (node (node (node (lf 141838207991812) (lf 1459221259950268420) (lf 68727060930661) (lf 2064508)) (node (lf 5704687637) (lf 16040730831) (lf 811059) (lf 5704687637)) (node (lf 1450149) (lf 123709622509781) (lf 9445872510601273245884) (lf 1450149)) (node (lf 32988905898004) (lf 15101321431) (lf 3244331) (lf 32988905898004))) (node (node (lf 13221666949) (lf 15503843527) (lf 139104127590573) (lf 139652204838996)) (node (lf 2147647496) (lf 16174948559) (lf 1728691) (lf 2147647496)) (node (lf 7315365933) (lf 14967087323) (lf 141304358969585) (lf 7315365933)) (node (lf 4362575931) (lf 53332622934048) (lf 3293511) (lf 4362575931))) (node (node (lf 1140924423) (lf 118761216065672) (lf 140203907735759) (lf 136354743648356)) (node (lf 270353) (lf 14430150867) (lf 17114783959) (lf 270353)) (node (lf 16040452263) (lf 8389402717) (lf 9482770504547611443392) (lf 16040452263)) (node (lf 139100906021045) (lf 1876069) (lf 3342701) (lf 139100906021045))) (node (node (lf 12013707411) (lf 15906513101) (lf 508967238012370992) (lf 12013707411)) (node (lf 1315106069726666756) (lf 9003002018649834406036) (lf 2072701) (lf 1315106069726666756)) (node (lf 12953460909) (lf 1826911) (lf 3244301) (lf 12953460909)) (node (lf 17114325179) (lf 495453140528414790) (lf 116560312827956) (lf 17114325179)))) (node (node (node (lf 9798992004) (lf 15369674949) (lf 68727060930605) (lf 123158187999296)) (node (lf 98966046916740) (lf 13893165199) (lf 2056437) (lf 98966046916740)) (node (lf 96768164659336) (lf 136904298930391) (lf 69827176415294) (lf 96768164659336)) (node (lf 1581237) (lf 140202699612375) (lf 3178801) (lf 1581237))) (node (node (lf 4764803079) (lf 15503777927) (lf 1957999) (lf 131955757547606)) (node (lf 14698373275) (lf 16174948557) (lf 16712114389) (lf 14698373275)) (node (lf 15906218149) (lf 14967070875) (lf 141304358904001) (lf 15906218149)) (node (lf 8389107771) (lf 141302345474209) (lf 3244363) (lf 8389107771))) (node (node (lf 1122437) (lf 1794253) (lf 140203773452463) (lf 136355548954736)) (node (lf 6510092321) (lf 14430134419) (lf 2056315) (lf 6510092321)) (node (lf 1450033) (lf 8389369933) (lf 3195139) (lf 1450033)) (node (lf 139100905971885) (lf 486445941139456036) (lf 3252619) (lf 139100905971885))) (node (node (lf 1220629) (lf 1695823) (lf 141303419347153) (lf 1220629)) (node (lf 15369281669) (lf 1761367) (lf 68727664771132) (lf 15369281669)) (node (lf 16174686353) (lf 69825498701911) (lf 3326231) (lf 16174686353)) (node (lf 35738356260897) (lf 131407143297191) (lf 126455917625396) (lf 35738356260897)))) (node (node (node (lf 2483101701) (lf 125908377182341) (lf 13429788191944442740780) (lf 136352327729216)) (node (lf 1252047976952643590) (lf 62128917192783) (lf 2023651) (lf 1252047976952643590)) (node (lf 1532079) (lf 16711885013) (lf 9445881521099733975230) (lf 1532079)) (node (lf 4228358203) (lf 14967038159) (lf 3309887) (lf 4228358203))) (node (node (lf 10134560903) (lf 14027382981) (lf 69826572574799) (lf 125359358771296)) (node (lf 414364153214615572) (lf 15101206673) (lf 16980549813) (lf 414364153214615572)) (node (lf 4228259887) (lf 6510321755) (lf 141304224751809) (lf 4228259887)) (node (lf 4362575917) (lf 9445746397716005126304) (lf 3178833) (lf 4362575917))) (node (node (lf 11745222791) (lf 6241787981) (lf 1144046262788145326) (lf 139654889193596)) (node (lf 53330676293649) (lf 50583239802948) (lf 8523833435) (lf 53330676293649)) (node (lf 35737416605713) (lf 139103053766869) (lf 3293443) (lf 35737416605713)) (node (lf 69823350956079) (lf 1099008066820260036) (lf 1179664) (lf 69823350956079))) (node (node (lf 46732801122323) (lf 6375989319) (lf 1085498367919390896) (lf 46732801122323)) (node (lf 161631296610310) (lf 47834259308566) (lf 141304224653501) (lf 161631296610310)) (node (lf 12550840499) (lf 12913153249393756520526) (lf 3227941) (lf 12550840499)) (node (lf 35738289045536) (lf 1108012517094375590) (lf 1572928) (lf 35738289045536)))) (node (node (node (lf 10000343173) (lf 56630687883271) (lf 139104396091597) (lf 126458065109076)) (node (lf 17593662603272) (lf 62128917192721) (lf 2056403) (lf 17593662603272)) (node (lf 7315267629) (lf 6376104027) (lf 141304359002361) (lf 7315267629)) (node (lf 12819341499) (lf 53332690051153) (lf 3227973) (lf 12819341499))) (node (node (lf 13355901063) (lf 118761216065732) (lf 13503521126143398363182) (lf 138553498501216)) (node (lf 999887088542466190) (lf 6107603027) (lf 17114800375) (lf 999887088542466190)) (node (lf 7449600047) (lf 53332555767885) (lf 141303956250849) (lf 7449600047)) (node (lf 8389107765) (lf 6913040483) (lf 3318163) (lf 8389107765))) (node (node (lf 1812127763) (lf 7315497029) (lf 62129856946257) (lf 1812127763)) (node (lf 1351717) (lf 121510599237781) (lf 16980598971) (lf 1351717)) (node (lf 12953460911) (lf 139103053717709) (lf 3178761) (lf 12953460911)) (node (lf 140200686117051) (lf 1099008066820014244) (lf 136349106503696) (lf 140200686117051))) (node (node (lf 3556941829) (lf 7449731087) (lf 1007715) (lf 3556941829)) (node (lf 127005338427527) (lf 9076798002144061571222) (lf 9445872513900345131196) (lf 127005338427527)) (node (lf 33538661834789) (lf 140202833862875) (lf 3227943) (lf 33538661834789)) (node (lf 55531042086981) (lf 66527500755045) (lf 1867876) (lf 55531042086981))))) (node (node (node (node (lf 1106053) (lf 14295867589) (lf 62129722662989) (lf 2080894)) (node (lf 46732801122309) (lf 14027448463) (lf 679987) (lf 46732801122309)) (node (lf 11879620745) (lf 14564384981) (lf 2089087) (lf 11879620745)) (node (lf 12685058197) (lf 140202833862863) (lf 3260715) (lf 12685058197))) (node (node (lf 1105927) (lf 13893165191) (lf 1080994217999302828) (lf 123159664394326)) (node (lf 1270064576834265106) (lf 14027448465) (lf 9224480056518695862450) (lf 1270064576834265106)) (node (lf 12685025453) (lf 16846135515) (lf 141304358969569) (lf 12685025453)) (node (lf 68723839311931) (lf 53332622835744) (lf 3342663) (lf 68723839311931))) (node (node (lf 1140924421) (lf 118761216049288) (lf 140203907735727) (lf 131956831289446)) (node (lf 532513) (lf 14698586323) (lf 16577781975) (lf 532513)) (node (lf 16040583343) (lf 68725718556749) (lf 9482761497348356702400) (lf 16040583343)) (node (lf 106115557138605) (lf 59930162520133) (lf 3285391) (lf 106115557138605))) (node (node (lf 14161191059) (lf 14832738501) (lf 508966138500743216) (lf 14161191059)) (node (lf 11611185285) (lf 9002984002601856041108) (lf 68727732019293) (lf 11611185285)) (node (lf 16174686381) (lf 53332690034775) (lf 3162391) (lf 16174686381)) (node (lf 17114325167) (lf 495453140528414758) (lf 117659824472116) (lf 17114325167)))) (node (node (node (lf 1089541) (lf 14295801989) (lf 68726792429645) (lf 125357211287616)) (node (lf 1237015) (lf 16040845519) (lf 2007267) (lf 1237015)) (node (lf 385069) (lf 16711885015) (lf 69826371108926) (lf 385069)) (node (lf 2039989) (lf 14967070935) (lf 3244337) (lf 2039989))) (node (node (lf 2617434119) (lf 127007486173319) (lf 69826572574823) (lf 136353804124246)) (node (lf 6241624097) (lf 14027432081) (lf 16712114357) (lf 6241624097)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 141304358772929) (lf 15906349229)) (node (lf 35738221977645) (lf 9445746397716005191888) (lf 3260747) (lf 35738221977645))) (node (node (lf 1187977) (lf 1794255) (lf 131407143362735) (lf 138554572243056)) (node (lf 4362346513) (lf 14698569875) (lf 8523849851) (lf 4362346513)) (node (lf 35737416622097) (lf 105181121531399715726983244) (lf 3227907) (lf 35737416622097)) (node (lf 864795044787683500) (lf 468429893160960036) (lf 3187075) (lf 864795044787683500))) (node (node (lf 172051) (lf 5436465223) (lf 132507057660081) (lf 172051)) (node (lf 125906229502117) (lf 52232641372183) (lf 68726725247036) (lf 125906229502117)) (node (lf 1466419) (lf 69825498701903) (lf 3244315) (lf 1466419)) (node (lf 35738289143856) (lf 1108016365720846534) (lf 131953475846196) (lf 35738289143856)))) (node (node (node (lf 4630585349) (lf 1026937276964839556) (lf 139104396091621) (lf 138551351017536)) (node (lf 14429642899) (lf 53331750412305) (lf 2023635) (lf 14429642899)) (node (lf 12483674284) (lf 16711950553) (lf 9445881521099197104318) (lf 12483674284)) (node (lf 4228341811) (lf 17114587351) (lf 3326271) (lf 4228341811))) (node (node (lf 11208302727) (lf 14564253893) (lf 69826572574767) (lf 126458870415456)) (node (lf 414364153214615564) (lf 16174948497) (lf 16443547861) (lf 414364153214615564)) (node (lf 7449485359) (lf 68725718605909) (lf 141304224686305) (lf 7449485359)) (node (lf 68723839311917) (lf 9445746397715736690848) (lf 3211601) (lf 68723839311917))) (node (node (lf 44533509398537) (lf 7315529805) (lf 1144045712428351662) (lf 44533509398537)) (node (lf 12953329809) (lf 50583239802900) (lf 8523833403) (lf 12953329809)) (node (lf 62126769446957) (lf 123709890928845) (lf 3318163) (lf 62126769446957)) (node (lf 1432179870104240174) (lf 1099008066820260004) (lf 116557896908816) (lf 1432179870104240174))) (node (node (lf 172037) (lf 7449731143) (lf 9445818464107209818288) (lf 172037)) (node (lf 11745419399) (lf 51682885550102) (lf 141304224522429) (lf 11745419399)) (node (lf 12148170899) (lf 12913288357932669026382) (lf 3309861) (lf 12148170899)) (node (lf 35738154827808) (lf 1108016365720617126) (lf 1736788) (lf 35738154827808)))) (node (node (node (lf 11074084997) (lf 1468220762757849094) (lf 139104396091565) (lf 131955623329876)) (node (lf 2147663892) (lf 12396644407632502292496) (lf 2056371) (lf 2147663892)) (node (lf 4094009381) (lf 6241869907) (lf 141304359002353) (lf 4094009381)) (node (lf 9224227824150620029082) (lf 53332690051105) (lf 3293509) (lf 9224227824150620029082))) (node (node (lf 13356032135) (lf 972891882010476680) (lf 140203907735783) (lf 139653010145376)) (node (lf 999903581619568782) (lf 5704933395) (lf 16712130791) (lf 999903581619568782)) (node (lf 11879702695) (lf 68725987057749) (lf 141303419248833) (lf 11879702695)) (node (lf 8389107757) (lf 194620404039779) (lf 3309923) (lf 8389107757))) (node (node (lf 5570224147) (lf 7315628109) (lf 62129856716849) (lf 5570224147)) (node (lf 55528894341157) (lf 121510330671253) (lf 17114816731) (lf 55528894341157)) (node (lf 11879702673) (lf 1008927827197329612) (lf 3211529) (lf 11879702673)) (node (lf 12953575599) (lf 1892455) (lf 138548129792016) (lf 12953575599))) (node (node (lf 5704425477) (lf 4058707078566841466894) (lf 1007699) (lf 5704425477)) (node (lf 126455515504774) (lf 9076770979996205891734) (lf 9445872513900345000124) (lf 126455515504774)) (node (lf 32988906012708) (lf 15101321435) (lf 3326247) (lf 32988906012708)) (node (lf 46734412128261) (lf 66528037642343) (lf 1884262) (lf 46734412128261))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x195e2ff83ff0c01 0xbca32cc4cf0a19 0x11fc16a465b8576 0x78408b465d89d2) (w 0x11fc28641dd83ba 0x1414246850083c3 0x141604081808a03 0x197e262839305f1)) (q (w 0xf72330c081013d 0x3921ecc3d9091e 0x142a4854b0ae2 0x125c24e851087bb) (w 0x198e1bf82508ae3 0x124417146658712 0x136427d42e385d6 0xaec16b42eb8966))) (q (q (w 0x19a626282fc8ccf 0xbee17d84970601 0xb9a335c3810446 0x602336c08b041e) (w 0x19be24381b100f2 0x17bc2f884170bd5 0x19ce24984fa8ce3 0x76e0ed81df022d)) (q (w 0x13fa0efc3bd07c9 0x16aa33ac4d90a46 0x136427f46778ba2 0x72425a86748cf3) (w 0x19f625484ca8cf7 0x132a33fc4ad0995 0xffc23246818a3a 0x1a160f186068d07)))) (q (q (q (w 0x1a1e106841707a9 0x1422344c22905fd 0x11fc284468b899e 0xa0c122468d85e2) (w 0x1a4610382e08d1f 0x142a349c2bb05b1 0x136427e4695899e 0xe5c11583008d2f)) (q (w 0x8ac17d4301898a 0x1a6e29086788d33 0x45a34ec3fd0c69 0x81c171416582ca) (w 0xcc420185028d3f 0x5c428481d88d43 0x155c2b546a38902 0x12a425986208aaf))) (q (q (w 0x12d425985e48ad7 0x16242de85b08bcb 0x45a352c1110492 0x9f434646a7888e) (w 0x8ac006427984f2 0x4442ad858a84fb 0x3060f180c08b17 0x143a346c4dd022d)) (q (w 0x156c2b646a9885e 0x1aae11582fe8adb 0x1ab60c584a505d1 0xcba357c4d50a19) (w 0xd6c1d746b189b6 0x1ad624382d88d67 0xeca2c4c5890221 0xa2c22b46b78652))))) (q (q (q (q (w 0x1aee13484708d73 0xa24192826704a1 0x11ea35ec3b70772 0x1b0620f86bf82ce) (w 0x30606d838b0181 0x1b0e1a281bd09d9 0x91a362c327094d 0x13b2363c2930086)) (q (w 0x1b2e0d986c9899e 0x1b360ac80d503ed 0x129a367c20d07b5 0x121c0c046d189c6) (w 0x1b5626c85108da7 0x161436bc5cd0a9d 0x4b421446d9800a 0x45a36dc3d507b6))) (q (q (w 0x16b236ec1c5039a 0x1b5e12480050dae 0xbc236fc5cd0b59 0x108c1ea46e186da) (w 0x15662ad85588dc7 0xb5a2adc4cf09d1 0x1b9e1a086e5810a 0x1802374c0d30749)) (q (w 0x13b2375c5fd080a 0x6cc0c046ed8366 0xa0421082508ddf 0x11c2378c47908e6) (w 0x132a379c4790252 0x7c237ac4ad0612 0xc5426546f781a6 0xc542fb46f9895a)))) (q (q (q (w 0x10aa37ec4cb0df7 0x45a37fc4710de6 0x6cc0fb470189c2 0x1c1614e83a68e07) (w 0x13a2383c2930751 0x12384c3d70806 0xf522a7c5510a9e 0x121c16b45518956)) (q (w 0x162c2e5470b8306 0x1c3e047809e8e1b 0x1782388c25d09d1 0x1b416d471381d6) (w 0x1c5e07c81168e2b 0x44238cc40509d1 0x12040c046d98db2 0x1bb40d980810e37))) (q (q (w 0x16162c281108ddb 0x1c7616b847f09d1 0x92238fc47d0795 0x70408b45ad8b5a) (w 0x1c8623f84ec8383 0x10941eb472385aa 0x1c9e240850c8e4b 0x15262a585490009)) (q (w 0xe922a5c3410749 0x20433347298192 0x1c6626787188e57 0xb52396c07b05ad) (w 0x1364289472f83f6 0x63c37385e08e63 0x1cce11485f90576 0x1c3239ac2bb05e9)))))) (q (q (q (q (q (w 0x143409e843d03a6 0x1ccc37d470d8a12 0x1bee25484bf0996 0x1b82399c7330bed) (w 0x8642fa85e10cde 0x1bec29a82290bf2 0x14d428e86068a6b 0xf6a29ac18f0df6)) (q (w 0x1f405246fb842a 0x1b0e26786c28e6f 0x13b239cc5350c0a 0x1cf60c0873b8902) (w 0xd1439d80790ddd 0x14a42fa86ef8366 0x1ce429a86050c0e 0x12fc37c818f0bc2))) (q (q (w 0xd0433345298e66 0xb1417e4535810a 0x10340dd84ea8e67 0x92433b85ba8e73) (w 0x17521bcc3790cef 0x71c0e0473f82b2 0x71e18b85fa8383 0x1d0e24687418996)) (q (w 0x14a43a1838b0a21 0x14a42fd83ed097e 0x1d0e0d984ea87db 0xec21f6c3ed0c0d) (w 0x100c2314745870a 0x6e406381f68e8f 0x149c29485fa8e93 0x13b21f6c3ed0c0e)))) (q (q (q (w 0x1d360de874b8696 0x1d3e23c826508e5 0xbd43a8c48307c9 0x1d561a586668ea7) (w 0x14c02c475780f6 0x1d66217850880b3 0xfd23adc34b05ad 0xbe23aec4bf0782)) (q (w 0x14523afc2cb06f6 0xef41f347618716 0x1d2e267874a8ec7 0x1a923b2c363075d) (w 0x1d8a3b3c4390876 0x11f41f24769885e 0x1db615583b88ed7 0xe141db476f86b6))) (q (q (w 0x1dce20284ea8ee3 0xf3a399c3050e65 0x105c27e477583f6 0x1de601c83f48eef) (w 0x11e23bdc4c307e9 0x1564002477d8566 0x1dfe1c182fa8ab3 0x11ea3c0c4c707e9)) (q (w 0xd2c27747838566 0x1e1e11682448f0b 0x118a3c4c3830cd1 0x1c04289478b885e) (w 0x1e3e15982448f1b 0xf523c8c35905c9 0x45a3c9c4190412 0x1d6a3cac1cb0386))))) (q (q (q (q (w 0x6e43024797810a 0x145422387008f33 0x1b7c2ce479b8a32 0x14522cec2050492) (w 0x1b7e380811703ca 0x145e28b84930a31 0x1bd228cc30b0cd5 0x264180466b8982)) (q (w 0x1b3e25b86ce8603 0x1bea37ac4b10e49 0xfec3b446fb896e 0x9e61b982788e4b) (w 0x122aac5550009 0x154c002454d8a9a 0x154e2c08110800b 0x4422c0c5830221))) (q (q (w 0x16a412441118b0e 0x161e2d582488b07 0x9222d4c5af0491 0x16cc12445ab8b62) (w 0xefe2df83be8493 0x154a2b3c5cf0acd 0x173c2c145538b9e 0x15ce2e885728b07)) (q (w 0x16022a6c5d10a99 0x17442c345818ba2 0x15d62e685748b0f 0x168a2bec5cd0af9) (w 0x171c00245a38b9a 0x4462e38110800b 0x167a2d4c5c70b51 0x16f42d2459f8b7a)))) (q (q (q (w 0x15562de85548b4b 0x165a2d5c5bd0b55 0x16642bc45978b32 0x15fe2cc857e8af3) (w 0x60a2b0c5990ac1 0xe1c1284599890a 0x16c6107800c8b5f 0xd6417282e30592)) (q (w 0x5c436c45b38966 0x83412345bd82e6 0x6c40fb45bf8566 0x13740b381ce8b8f) (w 0x105c28084fb08f6 0x4bc27f45cd8962 0x11ca2e8c4270b9f 0x5640fa4769887e))) (q (q (w 0x17f420086008f3b 0xff420086468f3f 0x17462e884fa8c8f 0x1b5a3d0c2a9075d) (w 0xb6a3d1c2bf057a 0x109a3d2c34100f6 0x1ad40c0412d825a 0x13fc094868c884f)) (q (w 0x136428a41298a02 0x1abe1b486ae8d1b 0x1e9e14a82990491 0x11823d4c4070491) (w 0x1a8423347ab880e 0x142b446a18752 0x170c20a4005812a 0xda41d244158b56))))))) (q (q (q (q (q (q (w 0x1eb6262868c8ad3 0x13fa1e3c3c70911 0x78c3d647af89ba 0x15a23d8c523072e) (w 0xc1c1724569866a 0x1ed613584fe8f67 0x1a423dbc2230cbd 0xe3c12847b986ba)) (q (w 0x15523dec3950f77 0x10bc1f247bf80de 0x148c34647c1877a 0x1f1619882d68f87) (w 0xea23e3c40308c1 0x26434c47c98532 0x1f2e26787728d33 0x13b2355c0990d55))) (q (q (w 0x1f3e0d687cd89a6 0x19b23e8c4c50a35 0x264006466d8976 0x4dc28547d3812e) (w 0x4dc28747d5826a 0x160c2da47d7826a 0x8a417c42a18542 0xc1c17e45b5898e)) (q (w 0x147c36a47d9858a 0x1f7608d84ee8fb7 0x18623e6c1a70f99 0xc41f447df872e) (w 0x4dc09987628fc3 0x1f961de83cc8fc7 0xb5c16d81fd0f45 0x9d413d83e48fcf)))) (q (q (q (w 0xbe01787e08fd3 0x1e022c7c54f0b1d 0x10fc23c47818452 0x1fae1de83ca8fc3) (w 0x18142fa85390c01 0x16b4037854e8fdb 0x1ece16287b28fdf 0x1fc60e984d70a19)) (q (w 0x10fc3f9c22907dd 0x1fde1de802e8feb 0x14223fcc40309f5 0x1fee1b783a704e6) (w 0xb5a38fc71f09d5 0x1f723fec07300be 0x10fc2a347dd823a 0x1a222a3c5150a36))) (q (q (w 0x142a3ffc2c5060e 0x99c1b0480189ae 0x111436a480385ce 0x73420f8696900b) (w 0x147c33c4807896a 0x95c32e4679896a 0x172c21e480984a6 0x7662c981d88b97)) (q (w 0x2ca2c9c2bd05a9 0x1ef417d40b384b2 0x7743cd42598fa6 0x7743c647d38a5a) (w 0x1e36296816902c6 0x16d618382c50b69 0x942405c2290489 0xd82406c2a5055a))))) (q (q (q (q (w 0x137427e480f849e 0x204613883a489bb 0x1eb436a81470dbd 0x107c27e4807900e) (w 0xfba409c1170dba 0x10fc29485110936 0x79c3cd48158a4a 0xdbc1b485aa902f)) (q (w 0xb1418482e486d3 0x206e19f83a49033 0x45a40ec3450749 0x18120b1c16902c6) (w 0x88c1284169867e 0x2086044800c903f 0x91a411c2c50cd9 0x6dc0fb420b8416))) (q (q (w 0x88c1ca82f8904b 0x914010823c904f 0x20a610b823c8043 0x114a415c08905cd) (w 0x1eb436a882d828e 0x20be166800c8f5b 0xbaa418c4450dfd 0x144a419c41d06ba)) (q (w 0x132a41ac44703ce 0x1d6a41bc4bd0a4a 0x1f8c0fa475b80f6 0x1fa63f483a69073) (w 0x104c102859f0b85 0x204640883a88b87 0x1fa4139826f07c9 0x5560aa81f68fd3)))) (q (q (q (w 0x1fd241dc40309dd 0x1fc16d47f5898a 0xfb41f8483d8406 0xfb625e850707de) (w 0xeda2a5c0cd0a95 0x21061c4883f8546 0xb9a421c2890465 0x10142314845895a)) (q (w 0x212629b84fa908f 0x13ea425c35905c5 0x10fc3c6484d882e 0x100c1ec478d8986) (w 0xde01b8778909f 0x8123bcc5230e61 0xf5a2cdc5490b36 0xfba428c41b01de))) (q (q (w 0xcc41d245298a52 0x21561e083d690a7 0xb8213cc27904fd 0x834170427f858a) (w 0xfec1e648578622 0x1f740fb4859877a 0xacc1db47dd836e 0xc8c16b485b8616)) (q (w 0x31c04f4323863a 0xb8401282e490bb 0x27a430c4ad10bf 0x219603d88638192) (w 0x324433c079013d 0x21ae069809e90d3 0x145a436c36d0a95 0xc2c1d7486f888e)))))) (q (q (q (q (q (w 0x8941f748718566 0x21d6261844b10e7 0x21de261843f0a21 0x21e622283870a2d) (w 0x21ee04281b10301 0x1a2243ec20d05cd 0xe6428b4689898e 0x84414487f888a)) (q (w 0xacc185841d1053 0x72c27e48818f06 0x13f621284b109b2 0x220e03c81bd0301) (w 0x1b3a442c07b05b1 0x8341ec48878782 0x1e4625987909113 0xbfa445c4d91069))) (q (q (w 0xbf2446c2fd0512 0x1a02447c4c10612 0x12fc2654681897a 0xb9413382e69123) (w 0x200e40182e49127 0xf617c803d05f9 0x225626082c50612 0x1304186853d0995)) (q (w 0x226620b83d6912f 0x132a44dc03b05fd 0xe241d7489d8956 0x14444168514913f) (w 0x21f625b887c905b 0xc1c3dcc4b30f71 0xe5434c48a1858a 0x2136258884c9147)))) (q (q (q (w 0x8b41e080fb0ef5 0x229606381f08ef7 0xc2c34c48a78372 0xcb435b48a9870a) (w 0x1ade2178694865b 0xeba455c16b08f5 0x32c0fb48ad8706 0x137620b84dc915f)) (q (w 0x21f2458c14108ed 0xf041ed48b38592 0x22de1c483b0916b 0x1dda358c37b0d61) (w 0xa1428b47778962 0x42412148b98506 0x22f619f86ec9177 0x11ca45fc2a508f1))) (q (q (w 0x222a460c47b050a 0x147c403488b8a3e 0x29436383a8900f 0x230e106823c8d8f) (w 0xf62462c223054a 0x112423948c781ba 0x9fe106827e9193 0x232e165838f05f9)) (q (w 0xf52466c2cb05f9 0xacc12348cf8942 0x105c28f84fa91a3 0x2012469c4b109b2) (w 0xf043434805870e 0x8413482168d0f 0xaa441848d5847a 0x20ba418c52b0496))))) (q (q (q (q (w 0x131c17d82fd0462 0x235e0a18454905f 0x8ca0b2c15d02c9 0x8f4123828b0072) (w 0x236e26183ee91b3 0x19fa3ffc4c70ffd 0x4ec07a467f8626 0x156246ec3e507d2)) (q (w 0x1c8a46fc075010e 0xb2c35848e1867e 0xaac12846b186a6 0x67408b48e38546) (w 0x239627f84fb025e 0x9fa2dec5bd0301 0x6ec276427f896e 0x1a461ab869091cf))) (q (q (w 0x5260a4829108a5 0x208a148c26f0441 0xc1c43e4453860e 0x12843674823858a) (w 0x10fc261873091d3 0x100c0d0850291d7 0xea423381f70662 0x3560ac829d01aa)) (q (w 0x292233c3c10fe5 0x83417447f3818a 0x111445f48ed896e 0x3ec11683f4917f) (w 0x23c6132824691df 0x132a1f6c43f07d9 0xcc439748f3862e 0x1f2619e87c88e5f)))) (q (q (q (w 0x68447ac06d0309 0x1660af805891ef 0x1b82374c36d0dd1 0x23e63fd826f08fe) (w 0x23ee20e82b108f5 0x223a40cc4ad1031 0x148c27e488f858a 0x23ae28f88ea89fb)) (q (w 0x16fa13fc30704fd 0xff43b145bf8622 0x1fde1fe87f691fb 0x14a240ac4c31029) (w 0x12dc42b4529897e 0x137625884dc90af 0x16ca462c3071189 0xfec3e045b38622))) (q (q (w 0x1f961fe87e48f83 0x204a3d6c4c50f59 0x92c4074813896a 0x20960ab8824901f) (w 0x22022a3c4c30a8d 0x12541fb48818a6e 0xd1c40443f387e6 0x201e262880687ef)) (q (w 0x2026199833d0491 0x60a3dfc0770f7d 0x148436a48ff81c2 0x240e15983b49203) (w 0x14022c7c58f02b5 0xeba482c41f039a 0x1b5a483c2b30622 0xbc404889098436)))))))) (q (q (q (q (q (q (q (w 0x16ec1bb490b8cb6 0x22c41043778b0e 0xba411b82e48b77 0x1c4416a48218b76) (w 0x113428d490d868e 0x244628e86d4921f 0x4ee099813b08c9 0x10523b0c1e30ec1)) (q (w 0x244e2308465023a 0xbea0aac0cf02a9 0x20ba48ac0350072 0x260048385012e) (w 0xf3412e84090d49 0x8a43af4917879e 0xdc42844919898e 0x169c110491b89aa))) (q (q (w 0xdc41b986a4923b 0x14160b88504923f 0x10962e8842509f5 0x248624784a105d1) (w 0x248e1d382550749 0x19f626085310cf9 0x17f4492c3fd0bfd 0x16a62d485b8924f)) (q (w 0x152602485490ab9 0x15762c2857d01e9 0x143a2dcc4bd1221 0x33440e491186e6) (w 0xacc20b847a9253 0x60400c83dc9257 0x9c4230401982fe 0x73a496c4350a12)))) (q (q (q (w 0xfd2497c113022a 0x8c626380fb0462 0x24c61b583670b59 0x24ce1a580850e79) (w 0x83c171801d047d 0x12ec04582e8926b 0x16b42d18220926f 0x168e21788468443)) (q (w 0x1a4a423c40d0d49 0x130c28949398102 0x24762ac891c9277 0x323bcc4c30ef1) (w 0x217a012c02500c6 0x24f61ac84b3058a 0x168a174c77505d1 0x15642d345a387f6))) (q (q (w 0x24fe06981f48eeb 0x2506268833709d1 0x1e3a44dc03f1135 0x10cc35249438622) (w 0x251626784ea8867 0xbf44a3c2b905ad 0x252e06e81849293 0x253620484070d49)) (q (w 0x9222c9c3370b25 0x12cc3d9494f86e6 0x25460e988008f67 0x123a2c30b0e89) (w 0xc7427449538ffa 0x26c333495589a2 0x24c2ac409b8cb6 0x46c35249578122))))) (q (q (q (q (w 0x256e267875892b3 0x1ca24aec1fb0d25 0x554024495f868a 0x13a412a846092c3) (w 0x74c2c442558816 0xaec48644e983aa 0x258e13b8248921b 0xf9a4b2c57f01e9)) (q (w 0x10bc3ac896788fa 0x4e409e83e692d3 0x25ae149823e87cf 0x25b643d84870dcd) (w 0x25be13d827108c9 0x13a23cec0cf0f39 0x1dd41484971836a 0x25ce290868c8eeb))) (q (q (w 0x1224bac2770d15 0xacc18c4977819e 0x2924bcc2430482 0x25e4021897b818e) (w 0xbc24bcc2ed0432 0x1044275497d8522 0x27c4ab88088823 0xaec16b839f06d6)) (q (w 0x140c266850892ff 0x134e26984ea9303 0x166a4c1c25b0b35 0x5c2ce4985802e) (w 0x167617a80a104ea 0xe7c4c3c0170149 0xaec16c82d712fe 0x196c191859c873f)))) (q (q (q (w 0xaec16b82d904b6 0x2be05781848b3b 0xea24bfc13d03ad 0x37c0c2498981a6) (w 0xc844b1498b835e 0x1554274850d0a1e 0x80c4c589570643 0x24c048825b0102)) (q (w 0x27c016897692c7 0x15844ab82f50142 0xb4062804892ef 0x255c17a80a1013e) (w 0x96c1b982490ac2 0xb64101832305ae 0x10424c6c2bb0102 0x14ac48141b7836e))) (q (q (w 0x69e0d384d28823 0x882190c5590641 0x9dc230498f84ee 0x10dc287499184de) (w 0x135c0ca850c9327 0xd1c19b85ac89af 0x265e20b83d8932b 0x260e16b898305b1)) (q (w 0x17ac2f888d30bdd 0x67435345f18be6 0x4ac24a879b0daa 0x105c258899707aa) (w 0x1832095c4d90eee 0x24ea3cdc5370a72 0xdc44a7493b887e 0x8142cf8576929f)))))) (q (q (q (q (q (w 0x15de24d83d4840b 0x24022cfc49507a9 0xf524ccc4c3089a 0x139c1e3499b8782) (w 0x3a420d83d6878f 0x3a420d83d889cf 0x267e0278242933b 0x1b744d0c1e710dd)) (q (w 0x26960f381169347 0x127c0ba86a70a35 0x127e04085e082eb 0x392017c02f11b9) (w 0xb417a46a78792 0x1cc4ab80a30ab2 0x199a46ec2bb01a6 0x6bc2c449a780f6))) (q (q (w 0x81407249a98346 0x4ae28f812a9357 0x243e26181e7121d 0x19ec2fa807f11b9) (w 0x202419f83310c0a 0x19e2404c9a706d6 0xe7a33cc51f1346 0xd2c30248099012)) (q (w 0x9ec3e348dd934e 0xddc27d860104e2 0x17ec1a485210cf2 0x12d426c831d06ca) (w 0x20244d3833111ba 0x12e407588b48f8f 0x11602280a29013 0x45a3e3c7c70bc1)))) (q (q (q (w 0xe7a46ec16102ce 0x17d21cfc5fb00f6 0x130c0a449a381b6 0x148406087c30a2e) (w 0x104430285f503c6 0x53c2e340c19346 0x4842de80510823 0x15942b780a70162)) (q (w 0x14140c2801b0a9e 0x24406081b1018e 0x9d417a808f0126 0xd9415d82d906ee) (w 0xe7c1cd831d0662 0xd241a587c7010a 0x17d2053c607134e 0x26c1d24121831a))) (q (q (w 0x4842f0409b8682 0x26e053809a863b 0x2941d3804312d5 0xa24145851086ef) (w 0xe64128439f8466 0x15402045058722 0x1134398405581ee 0x7ce3f181f281ef)) (q (w 0x5c4cc890b0bfd 0xe2c16c80a50dba 0xce403d80c709fe 0x136425a85210692) (w 0xbc401883310c0a 0x17ec15d872d0576 0x13240c9865b0eae 0xc740f4809b014e))))) (q (q (q (q (w 0x15be00d89828acb 0x1e5a04dc09b0bf5 0x1d5e2b2872d8576 0x1d5c047838b0181) (w 0x196c15d82d70662 0x159404d8081014e 0x30604085648137 0x157c2c484110091)) (q (w 0x26142a685551316 0x5c40c280a50036 0x24443d81b1018e 0x30416b82d904b6) (w 0x196c15d82f10062 0x181c05385650136 0x29e10186d68137 0x1df2060c0db0bf5))) (q (q (w 0xefa208c16b11b2 0x65c1e3848907c6 0x133c28484d709a6 0xefe0638986832f) (w 0xb6412d824912ee 0xc7415d807b0cce 0xf1e04d837306e2 0x142a1f1c84f09d5)) (q (w 0xaec4424489886e 0x6d44b0897a89a7 0xc42a683210abe 0x196c1df82bb05e2) (w 0x1ec333825b078e 0x244269809b063a 0x24e4190c3c70cb6 0x48c00d86a6877f)))) (q (q (q (w 0xf1e0d984eb030a 0x1cda2b2c43708c5 0x255c00b801b015e 0xb4c190898d0b3a) (w 0xdcc1b8825b0492 0xc8415d86e50136 0x153c4ca40af877e 0xb6416a8075010e)) (q (w 0x65c1e381d685ab 0x161c2d585750b22 0x24341698337132a 0x9dc16a813d099e) (w 0xaec17880310d16 0x1d404386d8832f 0x1b2416b88e709ae 0x1a2c018813d032e))) (q (q (w 0x133c32c865b05e2 0x2bc190809b0576 0x105c2588576832f 0x7b40c242d5909a) (w 0x26144c180a50036 0xb4c15d89630122 0x21ec393803104b6 0xaec17883210136)) (q (w 0x75a19bc0af0cb6 0x60a1e3c5810b22 0x4e44b2458181ca 0x1a9e1c482508ccf) (w 0x5ac48188fb0cc9 0x602332c0db0a76 0x100c24085010342 0x140613b89910a12))))))) (q (q (q (q (q (q (w 0x924354866712d1 0x180419c85010442 0xcdc2fa853b0cca 0x96c16983310136) (w 0x24c0cb8605077e 0xaec19082f10cb6 0x267c2ea409b815e 0x17ec18c837701a2)) (q (w 0xb4c17882190136 0xbb416883bf03f6 0x1cac05784c90576 0x24c2aa409b8642) (w 0x2fe0a480be815f 0xfc20a4c0e90de9 0x9941da41978886 0x14841c585d109f6))) (q (q (w 0x112423b42d389b2 0x1b7427c831982c2 0xcde29b884c8643 0xf5a1bbc42f0ed5) (w 0x235c1f743b589ea 0x11263ea8564877f 0x211a27ac33f05ad 0x26c30145018816)) (q (w 0x132a333c18f0ccb 0x178236bc4bd0a4e 0x205c36f46678cce 0xc8615483208db3) (w 0x1b7e22584c31201 0x1b9620c820907b1 0x23722d7c37d0b5d 0x1c5c0cb46f583ca)))) (q (q (q (w 0x1cb4333472b822e 0x6cc38d87428eaf 0x1dae0a885648e37 0x8ca3cbc21905e1) (w 0x1f1e12182470502 0xf6a40bc01b084d 0xfa2423c48b092a 0x133c3a6484f8056)) (q (w 0x221600d82d88e9b 0x2fa46bc97d0745 0xac41dc40bf8986 0x239e156847a8773) (w 0x137c19680bf0ec1 0xedc13188b904a2 0xe2c28b80db0766 0x23543c140bf83c6))) (q (q (w 0x1d5e3ab8604865b 0x2356017857d1261 0x260a481c21d1211 0x29a442c183110a) (w 0x21ec0b982d903fa 0x199c04082bb014f 0x21ee43d866683fb 0x10d443d84810a11)) (q (w 0x199c04082bb014e 0x1432053c65b0126 0x80c2aa898b09d2 0x24404082bb05b2) (w 0x264a26ac4d50126 0x29a286c58909d2 0x29e333865b09aa 0x13561a9835b04a1))))) (q (q (q (q (w 0x130c22681e70e61 0xcdc24d88988e63 0xac4128487b8962 0xcdc2e684db0552) (w 0x109c2b781848b9b 0x24260ac81f68adf 0x17ea485c0150309 0x1b9c33287570a66)) (q (w 0x199a373c2bb0cce 0x23ec10b490d8102 0x8f4084810b1132 0x24e6159878f0042) (w 0x1d062ff84bf0e81 0xaec1b287c5075d 0x86417883170566 0xc5c26584951272))) (q (q (w 0xaec16886010bf6 0x243437389618952 0x258e43687570cca 0x1d4a4b2c3171121) (w 0x15723a9c093043a 0x74c0ea896b82ae 0x2174048856e92ef 0xdc40d8875303fa)) (q (w 0x199c48682bb06e6 0x12a43738741085e 0x7f64b186650eae 0x7ec3cb88bb108d) (w 0xc5c2fe84cb05b2 0xaec0fe85fb014e 0x1b9c3ab86650952 0x29e4368963121a)))) (q (q (q (w 0x181c2fd84bd11e5 0x29c29a81fd8952 0x199c3ab86650dce 0x19960c885f4814f) (w 0x145427ec4fd03b9 0x144c147868c8ccf 0xd4c12846e789b2 0x3043b783b31082)) (q (w 0x1d5e06088408e83 0x1dbc3ab86630e81 0x1d5e19282508e83 0x23ac239841f03b9) (w 0xf6a3cbc78d087e 0x4a2420c21101e2 0x4140ae88b50e5e 0x169a082c4b103f2))) (q (q (w 0xaec16b88d711be 0x82446082508253 0x5761ea84db02c6 0xefa0b1c4b11131) (w 0x13fc0fc848b091e 0xe9c0e884cd0186 0x9dc13789110a12 0xcf4199822104da)) (q (w 0x86401881290662 0xaec1b686e10cb6 0x252c1ed41298a0e 0xcf6349827783f6) (w 0x1ddc26e849b02b9 0x1de20aec4170962 0x11341f843bf889a 0x20c018877489bb)))))) (q (q (q (q (q (w 0x1b8432d83a300b6 0xd041b682bb05ae 0x84407688b480b7 0xe8e33286028107) (w 0x1e540e581dd077d 0x18040ae85fc8397 0xccc4c7850883bb 0xb5c24086e103fe)) (q (w 0xaec34988851306 0x16e1fe805a83ff 0x14d42f7815d0bd6 0x1b040ed43338136) (w 0x3042fd81f90566 0x634199860102d6 0x1784094865683f3 0x261c2cd41298136))) (q (q (w 0xffc09443338d26 0x412094c4590136 0xf040a480c103b6 0x26c15d86570f3e) (w 0xccc1a482d6820b 0x4a408241db8576 0x4160fc818d08b2 0x4a630387970bfd)) (q (w 0x18040ee809b07fa 0x1b9c135875683bb 0x13f433a86970a2a 0x1e7c26c84c30962) (w 0x77422c86070cae 0x76a082c1050136 0x76e04f80930122 0xf141fe81290f3d)))) (q (q (q (w 0x4141d141298136 0x776221877c820b 0x17fa02dc05b0135 0x16c0eec5fb03ba) (w 0xf143cf809b07fa 0x9da02dc1650136 0xb520fcc6930782 0xaec34981fb0f8a)) (q (w 0x195a13bc5fd00f6 0x12c42f0809b03f2 0x1e5402d82770bfa 0x72403d81c30342) (w 0x11cc223860680b7 0x72c32b41c9882e 0x5942fe81c90c0e 0x70c04d87950252))) (q (q (w 0x16e1d1810500b6 0x41604d84010fd9 0x14241f081ff0bf5 0x24c04888850902) (w 0x26c15d865b05e2 0x4a41b685fa8253 0x1394082849f0bc2 0x41602d853b0746)) (q (w 0x4a632183ff0c81 0x181a082c18d0209 0x17d4082805b0a46 0x45c38b84dc80b7) (w 0x82437141058986 0x70e220887282cb 0x227a0e4c1e51349 0xa5420a41f98546))))) (q (q (q (q (w 0x13ec13285d083ff 0x9de0a889a884cb 0x2462199c4310865 0x131c23343bf8616) (w 0x1056182893c87c3 0x2012219c4ab1121 0x14bc3b044678a42 0x137629b88fa88e7)) (q (w 0x210227ec4ab11e5 0x14dc49545ef8972 0x190e1cb88068c83 0x208232dc3ff0f15) (w 0x12640ba46e38976 0x2fe29780be82eb 0xc8224cc6411101 0x14dc49c43218a6e))) (q (q (w 0x1cbe0de89328dcf 0x1d5e254853312c9 0x1a36346899911c9 0xeba3b0c1e51025) (w 0xeba3bac1f90cc6 0x17ea3bcc37f06a6 0x1e2e2f085358a6a 0x1e2c299839b03f9)) (q (w 0x1e2e436805a83fb 0x36412286bd048d 0x5642ea804f056a 0x258406381b103ee) (w 0x1e2c2fd81c70a66 0x63c0fe805b0bc2 0x1e2e047885c83fb 0x145a0fec1fd0c05)))) (q (q (q (w 0x1bd622288bf0dea 0x9141f9828708a9 0x8b407d804100aa 0x7ec2bb85028083) (w 0x49423140558662 0x1cc43b088ea824b 0x1a5a143c51f09b2 0x1ec0fe45778f6a)) (q (w 0x1cc6298889083fb 0xb5a340c4a90d01 0x15615d869300aa 0xcf604281b10679) (w 0x166a3cbc2a3116d 0x1bc4082459b84a6 0x236c1c886f191ba 0x23ac21f887703ca))) (q (q (w 0x181c3dac4d90a3e 0x45c20f87688f8b 0x23ac44581e511ba 0x1f1424a86070a3e) (w 0x17ac1fe85ec83cb 0x7f4492809a883f 0x17b634e86368bd7 0x7960f285eb0bf9)) (q (w 0x1cd41788957129d 0x7ec12d820312f2 0xb44040869305ae 0x7f402d84c90576) (w 0x80e2fe85e103ca 0x11ea0edc07b03b5 0x17ae0fb814d0e0e 0x1a5c19881a1019a))))))))) (q (q (q (q (q (q (q (q (w 0x17cc2f885e90a3e 0xf1402d84e50a6a 0x116410184170962 0x2440d0856e8a6b) (w 0x2042ce80550126 0x105c25883c50576 0x21b42f440558406 0x14d602a805b0a6a)) (q (w 0x5b42e980cb03b5 0xf1429a80550c82 0x17ea02ac05b0406 0x32e02d81e510da) (w 0x3ac4cb81fb09a5 0x45a065c0550196 0x5b625a86dd0f5e 0x5b41ef816103b9))) (q (q (w 0xcc40b0c9050736 0x14dc02a82bb05ae 0x26c493807b0196 0xc8412841db83fa) (w 0xd4c1ad849b0eee 0x76c075887b02c6 0x15602a80cb0a6e 0x2472065c6470251)) (q (w 0x1543cf412986e6 0xcf20edc1fd0136 0x16c0ed83c10962 0x15404d86570bc2) (w 0x2574404405b83fa 0x26c32b81db00b6 0x15603d805503fa 0x1c3202dc1730305)))) (q (q (q (w 0x27a0edc4810ff6 0x6bc28641dd8122 0x24c04f41e58346 0x61407085bc8407) (w 0x7c40ea82bb9316 0xa4418f82f08643 0xbca148c5a50b56 0x16ac148831f0126)) (q (w 0xcf627481f0863f 0x19d2269c5330cfd 0x8c171450d8396 0xbaa10ac2150df6) (w 0xbae25984d90b9e 0x1b8416085590f4d 0xdb41d38295123a 0x15be47c83a68a6b))) (q (q (w 0x26022cec97f0a11 0x7d222ec40308ba 0x7d627481f104ee 0x942088c11103b1) (w 0x45a0ecc35506ba 0x112c12841418282 0x12fc02a86fc84ef 0x16960a882ba8897)) (q (w 0x15640f280e10309 0x17f418d82490b56 0x894106820704a2 0x17540278245048e) (w 0xe9c3828293052a 0xc5430086071246 0x77402a85f70126 0x27c303836d01a6))))) (q (q (q (q (w 0x34c225851d0a62 0x180c2f085fb0bea 0x134a0f2c0550ad6 0x79430185f7097e) (w 0x64430141e580aa 0x55c27441e583ca 0x112e07686fa8637 0x16641e744d38782)) (q (w 0x23922e7c015002e 0x97448f45d38936 0x1c9c24483cf079a 0x17a6240848502fa) (w 0x1dac488891b0f51 0x255c2a78585086e 0x262c0d185e911fe 0x7ba0d1c0930122))) (q (q (w 0x100404981a30b4a 0x7be4d482ba8347 0x17a60ea81ed0575 0x7b404f8091015d) (w 0x1622057c18111fe 0x7da0d2c1a5036a 0x14120f6c1f10636 0x14343e1831b86ba)) (q (w 0x17c630386850986 0x91c1bf820704a1 0xad418883b10f2e 0x30c06780430baa) (w 0x17dc1ac809f0142 0x5c1e740cf80aa 0x294242817d079f 0x17a415d80af0aaa)))) (q (q (q (w 0x1e7c0d181d509d2 0x262c04980910c02 0x127442440af8bfa 0x1dd40bec41d0f72) (w 0xc4405785370566 0x1542fb83590966 0x14841c5868c815f 0x26a20d1c4d90986)) (q (w 0x43e0fa81ed021e 0xb2400680370081 0x23c1888857092e 0x181c05784d30782) (w 0x33c25983590346 0x7d602a85f70bea 0x2bc0fa85370b99 0xd6406781a30c0e))) (q (q (w 0x17d402a85f70966 0xa5414840af8bc2 0x24fa067c36d021e 0x7bc2748049029e) (w 0x262c2a685550abe 0x53c0ed88fe829f 0x17f20a7c0d31316 0x33c300814f0d0e)) (q (w 0x1ba41b683a71246 0x1542fb84b307be 0x27c0498091014a 0x173c2a440cf81a6) (w 0x12cc2fe879f01aa 0x53e30080550bee 0xb240548355065d 0x21d4006850504a2)))))) (q (q (q (q (q (w 0x134c082877b02ca 0x12cc0a783c10292 0x24c04880550bee 0xc6c2e940a989b2) (w 0x1ed4475883510ee 0x136426180a90a3e 0x27c05280cf0c0e 0x17d405785fb01a6)) (q (w 0x178402a85f70966 0xc443a040a983ca 0xe6c060853b0736 0x33e02a85f7015f) (w 0x41606780c90bf5 0x120439385950b39 0x6140c1829109ae 0xe944918015052a))) (q (q (w 0x53e1b68535074e 0x1eba0b2c4b30be1 0x1b0422181170f2a 0x18043f6816b08f2) (w 0xe941498331029e 0xdb408280a5074e 0x218c048809302ca 0x2a40f480cf0bf6)) (q (w 0x13942f085f70966 0x602054c3df00aa 0xad412340cf82e2 0xb8c164808c820b) (w 0x834188835910ae 0x61408c81f6829f 0x84c12841af835e 0x2a603c80a883b7)))) (q (q (q (w 0x4f43a341e58bc2 0x14c0f3814a83df 0xd0c352405382be 0x98414282508297) (w 0x7d62c585ca82bf 0x105c10688cf10f9 0xb1c17042618966 0x73a15dc4b306aa)) (q (w 0xcbc17584ff015a 0x1454128849706aa 0x20cc28284b310fe 0x14144d0431b89b2) (w 0xd5412844438f2a 0x12cc221867509af 0x110e0f1887f1066 0xba615c848305d1))) (q (q (w 0x2392211c42304a1 0x1dda29ac4d903ce 0x1e443545958936 0xb5426d81da8b3b) (w 0xdf443b42d5909a 0xe661cc89a08b97 0x17360b588c90f29 0x113c07e822f07f1)) (q (w 0xc4415183ae81fb 0xfe6030808c845f 0x113e18882ab075d 0x5b22e7c3870dbd) (w 0xe44128416d920a 0x17a61a183a88ba7 0x92415080470ab1 0x1e405281dd0406))))) (q (q (q (q (w 0xdb41d389230ad2 0x21fc1cc87608407 0x6d40aa439989b2 0x55647c82a10d4a) (w 0xe661cc85d30cf1 0xe9c491856902a9 0x16aa0aac36d0fe2 0x7dc0f6845f1236)) (q (w 0x1d640cd81d683db 0x13343fc419b8d52 0x3f607e825083af 0x75e3ac81d70cb5) (w 0x3340fb8971127d 0x6940f785028ba7 0x3340fb893f0342 0x29400880b083df))) (q (q (w 0xa64350401180ee 0x7dc0f781a10b56 0xba417a4077819a 0x28c03687ef005a) (w 0x444ab80e310ba 0x92435285750332 0xdac06683431262 0x4402840b186ce)) (q (w 0x17a2008c199016e 0x86c0ef40518532 0xdb42b740b78862 0xcc419a807681c7) (w 0x1aa409c819a83df 0x4f421e419b92d2 0x78623f81e10a12 0xbc417980310441)))) (q (q (q (w 0xd9c19a83a48443 0x1a9400886f68a13 0x16ac0a88157034a 0x4602885830ac6) (w 0x1e9a221c5390885 0x158e1d383a5066a 0x22aa2c1c42f1235 0x14d418d45f18a72)) (q (w 0x17aa18dc4b30a3e 0x147c3bb83310342 0x14d620b84d911a6 0xc6a2f5c4430be9) (w 0xbac08b431b8886 0xd54163832f015a 0x20cc4d086f504a2 0x1e52175c4d90a3e))) (q (q (w 0x19d406b804f00b2 0x1f4038855880b3 0x9bc19a87ee81af 0xe9c1d2892305ee) (w 0x24c414d85e884df 0x15342af804904de 0x9be009806f0a9e 0x180214dc20d0481)) (q (w 0x1642ea431b8636 0x1f42a440598bea 0xbcc04f80a30586 0x162161c2f7043a) (w 0xa4c198831b053a 0x16625983a7074a 0x27c160807d0fdd 0x80a160c92305e6))))))) (q (q (q (q (q (q (w 0x16430382038ade 0x164448d85868637 0xa54303819b085e 0x1641d389230636) (w 0x1660f285ff0bc2 0x147c419850505d5 0xb4160419b8c02 0xb0c05182f7052e)) (q (w 0x11c4814297874e 0x1e428480a50542 0x13400642a18436 0x1e42d242c18096) (w 0x24c2fe85c70362 0x86433782f08637 0x1754027831b0536 0xe9c25980d50526))) (q (q (w 0x12cc0cd80d50586 0x9ba0cdc4d900b2 0x28c04f82f7005a 0x15fc07a88fc8587) (w 0x7bc2b1845f02a2 0xbde1d38295074a 0xf3a0cdc19b0bc1 0xa82070c73701c2)) (q (w 0xe9c49182970122 0x6042cb86a2852f 0x158c22f81510dee 0xe9c2e381b100f2) (w 0xa5e33782f1052e 0x5542d587d70ba5 0x55607189230a12 0x1aa42a281eb03ad)))) (q (q (q (w 0x38c0aa845903da 0x12cc0cd82970be6 0xe9c0f4839b0992 0x1641d283311246) (w 0x10f202cc1e50bfe 0x66e357891b03aa 0x255c00a8599005d 0x1e404f80a505de)) (q (w 0xdac49882490afa 0xa5e02881d786ce 0x178430385eb0c02 0xbaa150c05906da) (w 0xd0c0eb42eb86ca 0x542c741d780b2 0x4d40b9809300ae 0x60404f80a5035e))) (q (q (w 0x6c403c86f7030a 0xa840eb83a90b8e 0x1bda02bc059052e 0x244c02cc1a50162) (w 0x1440ab81510b56 0xdac1d486830662 0x15c2f041d786ce 0xe6202bc1e50bfe)) (q (w 0x15c28f88330a3e 0xa5e1d283310c02 0xa8602b88530cf5 0xa6c07a821907d5) (w 0x15fc2fe845f02a2 0xe942b182f703de 0x13c1d382950526 0x136425980d50baa))))) (q (q (q (q (w 0x17d41618093052e 0x48402b40f58542 0x7bc0aa860683df 0x1da14bc0f502ab) (w 0x1aa448d81eb099a 0x38c21781ed0eb2 0x248c1988607052e 0x3d40f783a7074a)) (q (w 0xcc405840f58966 0x7dc098801102ae 0x12cc0d086dd0dee 0xd9c1b5805702f6) (w 0x3740fd86ac8163 0x140c20187e50796 0x213a0f5c3bd0966 0xa64037826f1206))) (q (q (w 0x4c0f583310752 0xd9c04f80a300da 0x12cc06a80b1077a 0x2c607a80570242) (w 0x161c10084070fd5 0x244017857b0a9a 0xef405882ef0126 0xbe07a836706d6)) (q (w 0x146c28b84950769 0x441ce81d7085a 0x68436e81f703ce 0xdac1b2817b09ca) (w 0x48425980d506ce 0x180401785fd01d6 0x15c26c80f505d6 0xbbc02888d48163)))) (q (q (q (w 0xeec0c5806d013e 0x3ac05886cf0946 0xbac300802f0bfa 0x136402b80f50966) (w 0xbe07a836d0c0e 0x1b7438b844d00a5 0xf2a029c1cd038a 0x255c24182e90036)) (q (w 0x248c28485630442 0x140c20183a7052a 0x180406a85d500a6 0xbc2ff82c3050e) (w 0xcc426c84b300ae 0x2c615085f5074a 0x152400a801707a1 0x24c058806d014a))) (q (q (w 0x14c28184030122 0xa1c30080d50baa 0x15c01785ff0586 0xe9419884d90966) (w 0x221a029c2a10bea 0x3d62fe80b181d6 0xbc2ff805700a6 0x7160c6805680a7)) (q (w 0x6920aac05302a9 0xc7c0d0845d0ed6 0x248c198815503da 0x17d407183a7074a) (w 0x12cc0298607038a 0x54402c4053805e 0xea4350833102ae 0x243c36e817b0966)))))) (q (q (q (q (q (w 0x1442d584d906ca 0x181c02b82870c02 0xbc2ff81650bea 0x14c1b3836b06da) (w 0xd7413b851a80b3 0x24fc03b81d106aa 0xd9402c839d0022 0x354261836706d6)) (q (w 0x12cc02b82870c02 0x5942fa860709b2 0x14c1b6802f0bfe 0xbc02b85ff01ea) (w 0x110c32b40118192 0xb52017c1e50022 0x17c42e682ad09ae 0x139420f867102ba))) (q (q (w 0x14e29c83fd07fe 0x14c02bc36d0405 0x441ff81e50c0e 0xbc0f280110cae) (w 0xbe2fa81e50bfe 0x17f2029c3df124d 0x441fe802f0a6a 0x116402b8606805f)) (q (w 0xffc30085e1005e 0xbe00881e50bfe 0x14c075820d132d 0xba029c02f0022) (w 0xa1c2ff40578242 0x88202cc053005e 0xa442e481e10336 0xb0c1d389230126)))) (q (q (q (w 0x181c071836d0dd2 0x1164029805700b2 0x195c058879e80a7 0x46008802f00a6) (w 0xbe30883fd0c1d 0x140a008c0c90021 0x126c259892111ee 0x184c1ff861080a7)) (q (w 0x5cc04983dc80af 0x60404f81af030a 0x29202cc1b100f2 0x1e402c80779216) (w 0x3ac0f240598362 0x12cc0be40b1910e 0xa7a06ac31106b2 0x161c27485b70f3a))) (q (q (w 0x119420484070b56 0xe411e40e388c6 0x442fd40f5848e 0x1de40fc82508243) (w 0xd6406a82b30622 0x31606285da81ab 0x2be2fa80af0241 0x245c2ae81190cb5)) (q (w 0x1d8c48d821d129a 0x180421787c1016e 0x14dc06a4155877a 0x36439f40d58242) (w 0x68406382d303ee 0xd64259869b0c02 0x2bc06a81210c0e 0x74c0ea815482af))))) (q (q (q (q (w 0x38c3f1896a82ab 0x246c3b18801043a 0x180421780b70f82 0x162008c01102aa) (w 0x442fe4059818e 0x2bc06a80cb02ae 0x2be47488568023 0xf1402c40b781d6)) (q (w 0x53c07680ae81c7 0x4840bd8359015f 0x3b605b85e281d7 0x3ac076818d015d) (w 0x2be008812106b2 0x42075c109048d 0x1782057c0af01c6 0x2bc0908359016e))) (q (q (w 0x238c12340118022 0x4600885fe815f 0xae417a812905e5 0x1bc2d98791004e) (w 0x2174051806d0026 0x42009c311018e 0x125c477402783ca 0x4b40c540b78942)) (q (w 0x3f436e40e38a06 0xb1c10380e30b66 0x125c24e84a50942 0xd6425987911096) (w 0x4540b640e38622 0x3f629b816081db 0x136c20181870a05 0x10b4149815f08c2)))) (q (q (q (w 0x12c12183f3048a 0x22c006822d01f6 0x63407186130112 0x44259831101fa) (w 0x38e013812106b2 0x181c261852101ed 0x74445240f78dba 0x181a07bc1a101ee)) (q (w 0x43207bc0f70d36 0x2dc2d941158312 0x3f205bc3110f22 0x23c02040fd86b2) (w 0xf7c00680130096 0x3f428380110622 0x2dc044808b01ee 0x44259802701c6))) (q (q (w 0x1e7a009c12106b2 0x44058801301aa 0x56c2a9858c8023 0xe0c18582f88027) (w 0x10618686d6804f 0x2c6162830505f1 0xb5a05bc49105f1 0x100c3a140d58da6)) (q (w 0x3de29087ac81c7 0x22a413285ef0019 0x215c13240fd8566 0x4861a984db0566) (w 0x13fc21280fd039d 0x2b4466848b092a 0x93435880b90156 0xacc1d980db09b6)))))))) (q (q (q (q (q (q (q (w 0x48207ec353075e 0x4a6310856b058e 0x4a402a80fd0c5d 0x17e207ec353075e) (w 0xacc13284fd0982 0x4a626d83530952 0x13f424b81210bed 0x4a40fe82b304ca)) (q (w 0xebc26d80fd0952 0x6840fb40fd86a6 0x171c2f2412189fe 0xacc30f81590242) (w 0x15400886090bae 0x18b2090c35309b6 0x3c400641299212 0x8d4466884701e3))) (q (q (w 0x1762096c8a905f6 0x994096860b0252 0x30c07e81210566 0x2ac0d083af01b2) (w 0x36c05681cf0172 0x13fc27d812f0766 0x4a2055c4db06a6 0x182c2ec81298566)) (q (w 0x13fc0d080ab0d62 0x36c07e812109b6 0xebc1d980d90186 0x6c409440ab86a6) (w 0xbf430585d90bce 0x124425a832f0172 0x3f409080ab0916 0xebc26d80db01b2)))) (q (q (q (w 0x2ae1a983b30186 0x1e4207ec22305f1 0xb141828415011a 0xe0418580fc8243) (w 0xc2c1c0883e81fb 0x211c25082f88253 0x2402096c4b107b6 0x122c339412f898a)) (q (w 0x5561bd80aa829f 0x9a05bc48b016d 0x10d42874027898a 0x1f342c2415786de) (w 0xe0c4b9415b8fba 0xa43f3415d898a 0x58641e809f014a 0xb5c01480170f45))) (q (q (w 0x59604f80a505b6 0x28c015802d07d1 0x1542fb402b8fee 0xa643d540a38bf2) (w 0x154008861a82db 0x61e0dc86c882fb 0x4ba0cdc67706e9 0x9d4352412f8706)) (q (w 0x1d415f82d6834b 0x7161ab876c80eb 0x5920e6c72105ad 0x36c3b841cf84e2) (w 0x7861a883b283af 0x7320f3c4030ab5 0x56445741eb8696 0x7be15a874483db))))) (q (q (q (q (w 0x11520fcc30f0d01 0x7f61fa83ef028a 0xb82100c3091089 0x12ac36d42038976) (w 0x8d60d981ec8443 0xb82053c3fb014d 0x1e439e424d862a 0x11243524265837a)) (q (w 0xd3419d81ad037e 0x9be1c0803c835b 0x236a13bc37b0079 0x126c26f84e10de2) (w 0xa1e2958877087e 0x1dca148c5210155 0x133c2ad892d035a 0xf9c0f941ad880a))) (q (q (w 0xf9c41c41f3877a 0x8944144295877a 0xa5e25b8854844b 0x232a100c2c50401) (w 0xa240ed4299812e 0xb1441782ff064a 0xa3c17d429f898e 0x12ec41542a18516)) (q (w 0xb0e1ab83b8857f 0xb4e03c81bd0309 0x13ba15fc2c9057d 0x22d20dfc1bf081a) (w 0x22417242d58956 0x19f216bc4bb0592 0x4640c242e9861e 0x14ac3f042eb8236)))) (q (q (q (w 0xbd621088e685e7 0x89217bc36d0749 0xfbc0fe824b050a 0x1a44106822083fb) (w 0x88624b84950956 0x89615080bb076d 0x232150c5330995 0x123c1f6431b800e)) (q (w 0x8a4416431f9122 0x10405b848d0446 0x130418585270706 0xbf419584a68083) (w 0x129a195c06100ca 0xb9c193829f00d6 0x12dc162832b05ca 0x266a035c3c1098e))) (q (q (w 0x15c432f429f8832 0xcc40dc84ec864f 0xa04193435d899e 0xb1417c4281850a) (w 0x199a193c4c10612 0xf921bac523098a 0xae424182f90432 0xf040a283f48573)) (q (w 0x114422a84c70452 0x3de1c180f6828b 0x11141c984c50fb5 0x12c113829a8733) (w 0x223c030800c8537 0x14fc161439d912a 0xc6e005831a8587 0x961708025065d)))))) (q (q (q (q (q (w 0x20b21dac48d065d 0x12b412643b989be 0xeee28f8832849b 0x145447281470da9) (w 0xe7440c414789b2 0xf3e162830910c2 0x4241fa823905a9 0x8e625f83c10206)) (q (w 0x11e428884e111b9 0x674093814087a3 0xb642438182824f 0x67616786c48283) (w 0x2142167c2cf0da1 0x1bec00643dd8972 0x6f430b40f181e2 0x12dc0ed83d487d3))) (q (q (w 0xb1c18d82e683b7 0x4d412b86a487db 0x1f340fb81f109de 0x1e43f942578fba) (w 0x196409e868a87df 0xd441ab825087eb 0x10362548730880f 0xa4218fc525063d)) (q (w 0xd5c227429186fa 0x1056188869086fb 0x7ba13bc2cb04ed 0xc5446141ef81b2) (w 0xa061c982808833 0x16a110c3150441 0x10040d6405b80e2 0x7f625f81fc835b)))) (q (q (q (w 0x1922015c3fd0055 0x154302440187fe 0x193a20fc07b0eaa 0x1cbc30244018802) (w 0x82414f442180aa 0x14ac26f85ca853f 0x10b635d86fe884b 0x126c380813f07e1)) (q (w 0x4641e6413f8986 0x84610883da8233 0xf3630387c10bf9 0x25d2191c3230335) (w 0x9c4345443d84ea 0x4f41f5427384e6 0xdfc0f041398272 0x10ac0898456827b))) (q (q (w 0x42c37f8783051e 0xc4c44889430832 0x125c25684150566 0x2ec3c441e18cfe) (w 0x8f4133882886ff 0xb1c1a888568833 0x112606885de8887 0xe4626f83910a29)) (q (w 0x1f82226c18f0bc1 0x14ac483444f8a5a 0x2344085878288a3 0xec2133c26704d6) (w 0xea2135c31106ba 0x3341a281b904ae 0x138c273872a86bb 0xee222ec3c1091a))))) (q (q (q (q (w 0x49c23b424f849e 0xe1c22282a90a2e 0x1ddc1a9835b04a2 0x49e26c8337082e) (w 0x17820e0c1c10bc1 0xacc208418d831a 0xe1e12d8710866f 0x7361a5807b0399)) (q (w 0x9be13b826f04a1 0x1aca13bc3c107b9 0xddc3ac43b98a6e 0x18c420f862286ef) (w 0x210c01c88d087bb 0x32208c2b30d7a 0x9742e1445f9152 0x11861ab869e84bb))) (q (q (w 0x8f223bc0970a31 0x20440b04227844e 0x6f41a2873a82c3 0x7412344839106) (w 0x123e1148020890f 0xc2c159853f03ad 0x13860de8944899b 0x231a271c0810e15)) (q (w 0x1182273c40303f6 0x107c30e44618622 0x48c0c245038c56 0x146e0dd89450a13) (w 0x189a29ac01d0019 0x254050417d82fa 0x181c26787428a73 0x12ac07483d70806)))) (q (q (q (w 0x17841e081490c0a 0x15160c885f5031e 0x17ec45e86cf0bed 0x52430285450dae) (w 0x17841e084ab01d2 0x3a60c885f5031e 0xb541eb82130851 0x10a20a4c3c10956)) (q (w 0x1542109c3d311e2 0x5240848213041a 0x17ec30288bd0bee 0xf0425586d70d02) (w 0x6442fa818f0bc2 0x23d4172410981d2 0x3742558351058e 0x17840d984330a86))) (q (q (w 0x18140c885f5031e 0x38c0ed42138212 0x178430284cf0426 0x181c0c885f5031e) (w 0xfc43ae828b0212 0x38e1e084bf0202 0x34035842303b5 0x38c0f285f90462)) (q (w 0x4043ae83f10516 0x134c0c783c1097e 0x3403284a680d7 0x17e411882c51032) (w 0x52427884f303ca 0x12fc269806b07ae 0x63c21983c10956 0x1a3c17c406581d2))))))) (q (q (q (q (q (q (w 0x8e41148145059a 0xf0411884bf001a 0x28c2fd85290106 0xf5c13484290a66) (w 0x10cc1e084ab05aa 0x1ae032810901d2 0x40403287810145 0x612041c3c100d6)) (q (w 0x37404186050366 0x1942fb849f00d6 0x6442fa818f0bc2 0x129c0b7817e80cb) (w 0x76c06e845d058e 0x11a422085f707ae 0x17ec0d98529117a 0x194298853d0c0a))) (q (q (w 0x63c0c885e10bea 0x10cc1e084ab097e 0xc5418780a280cb 0x192041c06500d7) (w 0x22f42fa40e3838e 0x3a60c781910bc2 0x17dc07180830c0a 0x942032c065062a)) (q (w 0x1c400c4083859e 0x22f422640198302 0x17ec30283150bee 0x1c603581910bea) (w 0x1c6038839b038d 0x38e30280e90bf5 0x34c250870f0d11 0x63c114849f03fa)))) (q (q (q (w 0x19407186810146 0x6442fd85f500e2 0xa0c3dd40e385a2 0x1e404e8043048a) (w 0x8a445085b5011e 0x34c0f285f90ffe 0x17840c885f50bf6 0x1c407185f7031e)) (q (w 0x6cc1a284ee813b 0x178404e8605080a 0x1942fe85fb031e 0x2760c885f50c02) (w 0x180403287cb0bf9 0x17d40c785e10366 0x2743ab86050322 0x17e439685f680cb))) (q (q (w 0x181c36b8041095a 0x1c40c785e100ca 0x19604e87570c0a 0x1d2a038c0970019) (w 0x17d430385e10366 0x644302831f095e 0x17dc3ab831712ca 0x17ec032853d0cfe)) (q (w 0xd4038409d897e 0xb3401b800c80e3 0x123c03882ff0942 0x12fc1c7880d1016) (w 0x1942fc830f0452 0x2034081880a80e3 0xbe425082cb0f02 0x17e4187822900e2))))) (q (q (q (q (w 0x17d2038c065097e 0xdb4071c1911252 0x27403888150c0e 0x38c04e407180ca) (w 0x1032038c07106ca 0x194038860500d6 0xb1418482e080cb 0x57c1224071895a)) (q (w 0x1e1a04ec24307e6 0x238c0104037806e 0xd401d809c81c7 0x2760dc860a8077) (w 0x3a630480550c15 0x582080c4350a01 0x68a081c0c90682 0x20a084c5cf09aa))) (q (q (w 0x6f4275408382f2 0x216c1bf85148293 0x57e248848d0706 0x99c10b8007073d) (w 0xf441d788d90832 0x12340af838b0566 0x1940e384fd106e 0x149c25e867f0736)) (q (w 0x17f405385f882bf 0x17fc2fb86010bea 0x57c0c884fd0082 0x149c25e80650cfe) (w 0x4bc1408224814f 0x1d92097c38301ee 0x20b4288824b050a 0x256c303415f849e)))) (q (q (q (w 0x181403285ff0c02 0x17420b0c0a706ca 0x17dc1ac88570f72 0x125c26085f900aa) (w 0x14cc18b84cb0926 0x115a0b0c1610952 0x250c085877d0712 0x13fc18d892f1086)) (q (w 0x85a0b7c35905ca 0x212442688d1083a 0x8cc1d580070096 0x5bc37382890822) (w 0x132c2498495092e 0x63c03284a90cfa 0x1ae2003c53d062e 0x9a4216847b0286))) (q (q (w 0x23443c786630412 0xc5c29e80650096 0x5840c880070566 0x9a4331416f814e) (w 0x1e3c11e810b0f06 0xacc032816f1086 0xc5c0b0853d112e 0x1e3c085877c82df)) (q (w 0x5bc0bcc289051e 0x5be0b0853d062e 0x50c089842b0f05 0x20a437f86b90227) (w 0xe1446c417f8566 0x1ae40a1878304d2 0x1c0b784ab02fe 0x194053853d0322)))))) (q (q (q (q (q (w 0x68e0b082b3062e 0x11e4216810b11a1 0x68c196410b8566 0x12ac08584570286) (w 0x14f4032817902de 0x64400382b3062e 0x115a0a1c0a702c2 0x12c2df810b0226)) (q (w 0x125c4218289082a 0x12b437c866b03c2 0x19418b80070286 0x5840c8853d014e) (w 0x42e3658604800f 0x207a089c5330155 0x181a0a1c3cf06a2 0x99c1d74161814e))) (q (q (w 0x19429e82b302fe 0xf2435a416f862e 0x2040c2818109d6 0x12ac2fe81b3099e) (w 0x25c17e41798c0a 0xcc4376417f859a 0xc5c15a80d90762 0x71e0f685d48347)) (q (w 0x1c30081b30346 0xcc406e87088347 0x13f41d78185092a 0x68c29e82b302de) (w 0x181426781b302f2 0x58418b8007014e 0x1304051416f8102 0x5bc25485330996)))) (q (q (q (w 0x1014307416f862e 0x5bc33241798292 0x12a4150416f889a 0x5be0b785f68347) (w 0xb1419384150285 0xa8c1354143895a 0x17d41ab835104a2 0x5bc0c88161000e)) (q (w 0x5e60bc861283b7 0x19fc2f082210d96 0x13940ed83ad031e 0xcc40c88161099e) (w 0x71c300418f82de 0x17540ac85a2838f 0x5e42fe86010bfe 0xb5c16485e110ae))) (q (q (w 0x134027804b001a 0x8744bb4159899e 0xf3439285a303e2 0x2ba0edc6010bfa) (w 0x76a057c20d0886 0x17fc2fc8799018e 0x11320edc06509ca 0x56405781db02f2)) (q (w 0x133c0a1831700ca 0x584053818f0322 0x17d2053c00702de 0x14f44838331030e) (w 0x5bc0b08191014e 0x8bc12840a7800e 0x14cc1ac811306fa 0x1c0b780a70c0a))))) (q (q (q (q (w 0x3ac3724007862e 0x2162053c2ad0412 0x93a057c40901be 0x9417240eb898a) (w 0x44e26d83550966 0xbea0a1c6430bc1 0xac41dc4159812e 0x111c458851282c3)) (q (w 0x5e61cb86d882df 0x1cf20c3c3310e79 0x5dc2f0418f8366 0x10dc3ea846482ef) (w 0x5c43e5801883b7 0x6626787390356 0x6ba0f0c1230cb5 0x4420d7c0c700f2))) (q (q (w 0x1d240f881510332 0x6e406380b5104a 0x5460c585e0816b 0x1782046c17b0119) (w 0x22c2f040898112 0x6260c485e08117 0x17820c5c4b50bc1 0x12e42f041998976)) (q (w 0x3be07785e083cb 0x17820c9c17b0325 0x19b42f041ed8dba 0x82622985e083fb) (w 0x1782109c6e30bc1 0x24dc2f042178b76 0x5d60ba85e0843b 0x2a2110c5ef0bc1)))) (q (q (q (w 0x3b42f040a982f6 0x8960bd83f881db 0x1782090c17b0241 0x80c2f0422f85ae) (w 0x8c615f85e08407 0xfb2078c0f10bc1 0x5ec18d423982f6 0x92e13b85e082f7)) (q (w 0x50208ac1150bc1 0x84200bc017002a 0x9ec0cd42118782 0x93e267850b0cb2) (w 0x21e04388170309 0x25540ca87d512b1 0x1a544a2892d08c6 0x65626782550d16))) (q (q (w 0x574290830b025d 0x5760d08150825f 0x216c47183bf01d5 0x1882075c383076e) (w 0x1914198834b04fe 0x99e26787cb09da 0x85c07884a110f9 0x8c411e82470072)) (q (w 0xb1418387b681e3 0x1be03781dc842f 0xc2c49a875f11c5 0x9a61df85fe83bb) (w 0x122c172806108bd 0xa8c07e8223126a 0x88e162830b0a32 0x88e111826904a1)))))))))) (q (q (q (q (w 0x18411f80350019 0x17fc3ff822903ba 0x81c23084150916 0xb1418582230556) (w 0x88e1bb860683bb 0x9a6328895b0ca5 0xf7c13480cb0445 0x1ccc24382248197)) (q (w 0x10542458203070a 0xc2c1558207058a 0xed4128422388c2 0x1ccc11280b910be) (w 0x88c162830b01fa 0x146401282508173 0x122c249885f044a 0x9611182c50616))) (q (q (w 0x99c30a80bf0ca5 0x19342ee81bd046a 0x64a05fc30b0ca2 0x6b42fe423588e6) (w 0x8d430086050c0e 0x217c159848d017e 0x8941d8812110c2 0x9439980b900c2)) (q (w 0xd9413f82c50616 0x3205fc1ef1152 0x22a405f8209045e 0x9446640bf8616) (w 0x18428c825106f6 0x88c185800b045e 0x122c42f800c8017 0x2c45482c50616)))) (w 0xb144548212804b 0x109c3850162 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,387322213545590788),(3,2040033),(4,1040455223477985427),(5,8302025743299115131027),(8,139102516093015),(9,4132331908230449299472),(11,382835106726879237),(12,4686036006802014248966),(16,118761216065669),(18,9113705003289386066069),(19,1148541614467727558),(21,4464575992131244785671),(23,8486529200182671515712),(27,9076838540038333137031),(29,8523377665533124206727),(30,9076798002144061571207),(32,1148554810285105367),(34,17593662578695),(40,62128917159968),(41,626468994877572400713564594212),(42,16979255381),(43,8855473088856117289024),(44,54981420392501),(45,3557064723),(50,2040039),(53,16980582617),(55,5838733331),(56,1121517267924459716),(58,50583239565331),(59,270245116848013317),(65,74357940935334443680751763),(67,46733271146501),(68,117107988783156),(69,117107988668468),(70,81923415244853),(77,66527433515093),(78,963875881762865213),(81,16980295892),(83,132506520846541),(84,139103723774005),(85,9445872500154973249752),(87,508963389520125997),(88,9076811516241478590662),(89,3394565743465719873556),(90,4649142518656809836564),(91,1103503968993730758),(92,4990029902619489869810108499927093),(95,8302025743299115130975),(96,12953329760),(98,123154966773793),(101,5152356036069580399486384762241094),(103,32989308690452),(106,414377898989232148),(107,224853684822022),(112,3837377684773577949189),(113,1013429777422925957),(116,1139528367697559616),(117,9445881507353825304736),(118,9445872508950931791924),(119,125905692565556),(120,8449581680390435274804),(122,118761216049287),(123,77078356133924276428005582),(126,1108009217821393103),(128,314474553079813667132507897902),(129,55531847458836),(130,1013428676568686728),(132,1148557009576845537),(133,1134976931260276789),(135,14905541230836763238432),(136,567488191557648428),(137,76472749431401102286930054),(138,792724803882647604),(140,3984965149814423953453),(144,9335065929424986849333),(146,4169459613796068098093),(147,9445881522748665929953),(148,1153045214095073440),(149,9408979020804116955332),(150,626466879072902621076550877348),(151,9408979020254428274903),(156,468430990793498671),(157,508963937866604583),(158,9445746396066469290144),(159,9408970011955728621740),(160,382843355278901268),(161,1148557009375387700),(162,9372026984762030350542),(163,77380661434359821083853020),(164,68727664902197),(165,29319882625419318772744236),(167,1153060609405583580),(168,9002857882567748780084),(170,9445872500154771898583),(171,572019281593229374),(172,999917878962077843),(173,14610384306913283522592),(174,9002812838873819226164),(175,348491517981192895277601423239033053184212),(176,9335137992517187469517),(177,1139543212245663908),(178,3394583758416938008596),(180,138544975421525),(182,4169459613798752854093),(183,633902378359595188228338614447),(186,77077913330979720786182196),(187,12013690932),(188,9445881518900375117996),(189,10000326709),(190,1139533865389334624),(191,1108007568621101203),(195,995364241152581652),(196,11074183220),(197,16980549684),(198,1581108),(199,563000535318700052),(201,16644571189),(202,4686036006805437251688),(203,9076883578784056729766),(204,16443416628),(205,3542202753600629358668),(206,74357940935342691024519315),(209,1139547611433017560),(210,28715308972093318854197292),(211,68726725025851),(214,572025880273887333),(215,4362510381),(219,563017030409134125),(223,68727060791341),(224,106115557081140),(225,1108018014988288207),(226,9445746394417000456352),(227,131951059542076),(228,17114325164),(229,1148557008704118973),(230,8389304380),(231,28715382799607509104721940),(235,9445746394417134698689),(236,139103053717710),(237,4686022496006152257583),(238,1013430876867567718),(239,495453140528439366),(240,38387859393793699971702821),(242,16443547700),(243,130300651741276),(245,68725181480980),(246,139100905914420),(247,123709823836305),(249,31435871794158843229233184),(250,33854018585804027250196524),(252,140204713124055),(254,972894631594336308),(255,2515298598248603998723620597235756),(256,1121514519011033236),(257,8117540287063797563444),(258,1319609671501783044),(260,118211795263540),(261,972891882479747205),(264,1099005318040682629),(265,9076811515141966962740),(266,8449626720235536687237),(267,140202162692303),(270,8117526774614707970100),(272,125909249073204),(273,1013430876867567821),(274,83023128199221),(275,972891882614456455),(280,972894630654926900),(282,9408965513854666416181),(284,73752555643291295095513141),(292,224306412503116),(293,1085494519158644788),(294,1121517267790217412),(295,38388006891177951707627582),(298,4612235519711716900941),(299,309512818435974972918651650080),(300,972895730703843460),(302,4132561619850535206916),(304,9335137994715808047252),(306,8389361717),(311,74357239914028594649202823),(313,69827377635407),(316,38387453479846891496267846),(318,118210855846020),(319,125908847091925),(323,1148550411634614494),(328,1148557008301678808),(330,3837386693622905561120),(331,1062976521022120100),(332,1108005919353659539),(333,1031441426616541319),(335,1099010815733571789),(348,609133602681357481412095959123),(349,1139531116745236676),(352,1196169),(353,72846082639509208333557920),(361,8389042212),(369,990910679573102740),(372,139104932995287),(373,29140346839060),(377,9408924972110761820336),(378,1153054009516753069),(379,572010485164728352),(381,999917878962077846),(384,140202229817479),(396,9445818463005819134127),(398,524340),(400,314467297753778833910128607238),(401,29017724939481407440912404),(405,4990076945549871644891738849583251),(409,34156250045217882449068076),(411,633898146381262184740298457281),(414,14905541204448148553760),(430,563003285775695937),(436,1824027674583752780),(442,77078356178959722744570049),(444,4649007398023202455628),(451,68727664648261),(456,1153061708849963198),(460,1148557009375387855),(462,9187478466036428349572),(465,983104),(477,1148557009375371469),(479,127008694296791),(483,288265014660677676),(487,1121518367771648213),(492,129757741613220),(494,138552828133500),(496,130857387729111),(497,8449491581454282342460),(499,468430992672546863),(500,1135012663509098549),(503,3556909064),(505,130857387475110),(506,69827377741871),(507,68725181653069),(512,9298240003512342618217),(515,123709890928846),(522,1099002018432434381),(524,8412710711890688999622),(527,712789),(528,5839167541),(530,1148550411634614491),(531,382843355748802580),(542,69827377619015),(545,125909182669013),(548,1134986279256858657),(549,125909249728645),(550,2039860),(551,9408924972109620846768),(552,9408924968812025708757),(559,123709487726724),(563,9408979023553701355727),(571,123709488226451),(577,8389402677),(580,572024230469156911),(588,76473450434696951191093424),(614,132506252402881),(618,139103322218702),(619,1139532216055480524),(622,1139543211977056432),(624,69827377856565),(625,50583239565348),(627,125901396811813),(628,1819524072808636460),(634,563003285440184340),(641,126458200227942),(642,17114587340),(644,490925348289355796),(646,9408979022453518598337),(651,1153061708313116862),(652,123709488226454),(653,572025875709927444),(666,81923415285894),(668,10256777025546788864006),(675,5172638446277990141194655717916862),(677,53332622876737),(679,218254266122244),(682,222652312633348),(683,3318039),(685,69827377856604),(686,261234070108037126),(688,3350793),(689,1837530776884461600),(690,4685981960860726591535),(691,3186967),(692,69825498669088),(693,139104663568468),(694,3350807),(697,3219749),(698,3252517),(699,77380661434362020106969276),(700,3350821),(704,88255274419400942658158596),(705,572019281995980887),(708,222105241501740),(709,224854020571180),(713,68725584339012),(714,9445872508951536099516),(717,3689713644246086500356),(718,53330676457494),(719,1112523264218669252),(724,191870819483724),(725,222657145061452),(726,217709342736460),(727,140202833862860),(728,117111210000518),(730,127008492937429),(732,1148557009912447198),(734,18135842856281024290144260),(735,1085493419378909320),(758,8486529217774857560160),(811,131956831363177),(812,69827377741886),(814,563009333223923780),(816,46732801212438),(818,2039872),(820,9408839395470833500310),(821,140754200223957),(830,1139547611097399511),(831,1153058410315129045),(832,140204713124056),(837,69827377872990),(842,69827377872958),(844,122060287959175),(850,3320765255823988736044),(851,123710025187532),(852,572019281996005438),(853,1108004270019068039),(859,572025879736934462),(863,1153054011597389997),(865,69827377766453),(867,7969876198701979140116),(868,69827377725500),(869,572025878327337013),(870,508960088569380881),(871,125909249728676),(882,132506520756388),(885,131956697178221),(886,563000536660975669),(887,68725986828341),(889,1153054011731607725),(892,140754200477909),(897,562985691106377760),(901,414377898519330836),(903,10133700628),(905,15369281588),(906,81919790981188),(908,572025879736918108),(909,563009331411722260),(910,563009333223923732),(911,4612172464368527114300),(912,68725651431484),(913,563000536661000252),(916,6510329948),(919,8389304373),(924,563017031214342189),(926,563000534983155732),(932,8389140528),(934,69827377668149),(935,1153054011731583152),(936,495453140528291910),(937,495453140528324615),(941,8389304402),(945,495453140528439334),(947,38387490413869084560539692),(951,9445872500154570481824),(954,9445746396616225063116),(955,9445872513900143747260),(959,9408852906269715513494),(962,68726725189692),(964,9408852906269715611798),(965,10133970964),(966,1148550411634352305),(969,1099010815599329485),(972,16911966269),(973,1157564208629153856),(975,131956697145449),(976,77380144799411771899838671),(978,6510256196),(979,1837530776884428881),(984,140204712845505),(985,1139531666433941652),(988,1139529467276443853),(990,14967038156),(991,27179261958),(992,572019281996062790),(995,8486475169086804394118),(996,508960089911697440),(997,572025879736918076),(999,8389361723),(1000,9408965508355497582782),(1001,9408947495606255362220),(1002,69827176046639),(1004,1108007568553975958),(1006,563000535318634528),(1007,1004420927289540672),(1012,3837386691975785865248),(1013,486445941273698372),(1018,1148550411634622679),(1022,50583239319571),(1023,127008023158934),(1025,623995532539951399431013286036),(1030,16175022289),(1031,138553499295951),(1036,1121517267924459668),(1037,563003286044188704),(1038,68725987065888),(1039,119861197504711),(1041,125908511531156),(1043,1108004270019068111),(1048,9408974517204422500559),(1050,9445881521099734130863),(1051,1148554810553671896),(1053,130300517253180),(1057,1035950524204638342),(1059,135805055565988),(1062,9445872513900143747292),(1070,4362256404),(1071,9003002018649834406021),(1072,9187469459386929922181),(1074,6510256150),(1075,3557031958),(1076,6509994006),(1078,572010484829167681),(1079,9445881516150320775343),(1080,9445818456959444811991),(1082,140203236540623),(1084,9445881516150522241214),(1085,9335137994716412084388),(1086,1031443076219551892),(1089,8389042226),(1091,127008962683044),(1092,129757741752484),(1094,9076770979996205965462),(1097,9002984002601856114836),(1099,1121530463808921815),(1101,9076770979996205637767),(1102,1153058410315161816),(1104,139102651064525),(1105,118761685901447),(1107,8389140542),(1110,77380661308244735987212496),(1113,1031443076219043987),(1116,1153061706366836926),(1118,563003285440045109),(1119,1153061708514320560),(1122,1085493418707820751),(1125,1108005919353659542),(1126,9076798003793396162710),(1129,1148557009375502556),(1134,16174760113),(1136,563003285440069692),(1137,15101280465),(1142,1031445275242807444),(1151,454892702778163205),(1162,999917878961578119),(1168,1022438075987951764),(1171,126459139006569),(1172,68725987065921),(1181,9445881521099398504638),(1184,68726725238869),(1186,69827377856572),(1187,116004651442196),(1188,609133602681357503401523060756),(1192,69826370871355),(1193,3394588265861299093508),(1197,572025879736934494),(1199,8389402718),(1203,554003234286264358),(1206,53332018733109),(1207,508963938873499696),(1220,53332488618049),(1227,1139543212245418148),(1230,132506520682669),(1232,1153061708514443439),(1237,3689691126249694732292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716604,get4 s2716604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xacc11a80cb0c01 0x218442f83b1091a 0x84c04681210172 0xe1401280b10432) (w 0xb1418580bf0016 0xb8a005c1dd04fe 0xb94245826f0b62 0xc2c11182c50016)) (q (w 0x2334034832e804b 0x3f4012825106f6 0x2c172848b091a 0x2e162830b0446) (w 0xd5c1a8847704a1 0x245429a40258016 0x117a034c2df047e 0x2dc03482e7041e))) (q (q (w 0x944471881f0702 0xd5c1a882c50616 0x207a005c0250016 0x462012c35306b6) (w 0xe342884069823a 0x28a058c4c509be 0x2de17680a38022 0x2e62fb800b0bf1)) (q (w 0x2dc30240bf8bf6 0x94205fc0bf016f 0xc2c094876f0156 0x14ec06083850157) (w 0x181420f85fb0bf2 0x2fe0ea85f5017e 0x2ce1d483a10165 0x91a065c71307b1)))) (q (q (q (w 0x12042754119901a 0x4861318360823b 0x177a094c3350295 0xfbc2ed414b87de) (w 0x10c241814a83bb 0xa94128835503ba 0x10c13182b3056e 0x52e1068243047a)) (q (w 0x83445082bb04a1 0x32436341dd918a 0x84e198820d00f2 0xb4a111c35902f9) (w 0x8cc443822f81ba 0x88c0a5863d101e 0xeb405e42238426 0xa341458479046b))) (q (q (w 0x18c12881070512 0x21f400f808d044a 0xacc1068497108e 0x7e2df83570886) (w 0x8f6106853f066d 0x70e1e081c304a1 0x8d41db80c30149 0x18403680430566)) (q (w 0x210c00688b300c6 0x7c0e18233051a 0x88c2df844306ae 0x88c2df804d0296) (w 0x133c2018148803f 0x19a424a863f07aa 0xb1410684b70fb2 0x8bc37241498016))))) (q (q (q (q (w 0x8940a4832506c2 0x77431e8823009a 0x70e109801f0016 0x18641180610291) (w 0x11b405884e10c7d 0x8c1ec840308d6 0x4841928061001a 0x77431e81c3048e)) (q (w 0x84c00f88230016 0x1384329401f841a 0x11b433580b10ca2 0x91c1ec840308d6) (w 0x83400e80230232 0x1b0c329401d9046 0xe7433486510c76 0x2c411801d044a))) (q (q (w 0x29c1b0401d858a 0x2c0ee801d064a 0x8bc328401d803e 0x41c23a4023803e) (w 0x2a4406828b0f8e 0x8c15d841703b2 0x7c317814b041a 0x5343814023803a)) (q (w 0x1854063823508f2 0x3411e822500c6 0xa34407828b10fa 0x1944250823b009a) (w 0x1b3c3e388430466 0x8340118887132e 0x7e00e801f0296 0x203c20b853108e1)))) (q (q (q (w 0x8cc11d828b000e 0x7400f80650f8e 0xd8200ec20d0296 0x128402587930b7e) (w 0x5ec11c887d04c2 0x7610684b7003a 0x128416482150119 0x12dc00e82e105c6)) (q (w 0xa9414d401d841a 0x7e1648251001a 0x8e12882a5044d 0x83400e82310019) (w 0x8c15680f480c3 0x88425081fc8047 0x834011806080c7 0x452011c01d00c6))) (q (q (w 0xe401f80cb08de 0x8c4031800d01ea 0x7401182c710fa 0x30c05e4039841a) (w 0x10c01a8033014a 0x21f403680390486 0xb1c1018329064a 0x8c40318023001a)) (q (w 0x167a00ec20d003a 0x14b428b87d308d6 0x3241a283a88047 0x3442ec40338526) (w 0x14a01ac4490022 0x265c06583d501ba 0xe610684b7082e 0x164437846d0195)))))) (q (q (q (q (q (w 0x8c0568617022e 0x195426f81c9065e 0xe4318825106da 0xea41d3833106ca) (w 0xab414984b7078a 0xd4106899d054a 0x7418382b70066 0xce16382508047)) (q (w 0xa9401980230bf5 0x8e00e8311055a 0xb4c24080dd07c5 0x18f410681bd1106) (w 0x74188830702fa 0x4540a68748806b 0x9040c6803f0c1a 0x874044800d0096))) (q (q (w 0x74188820d11da 0xb740ae84ee8073 0x8c25b80390662 0xc44183817d0c7a) (w 0x8340658403003a 0xd438986cf0946 0x1e4c225801e806b 0x12dc01a84a1058e)) (q (w 0xd60bb84a6803f 0xe620d80ef07b1 0x234c238828f09ad 0x105c1dd812b0a3e) (w 0x20ec1ec403f841a 0x44241860480a7 0x7400f83070bf2 0x18140f380ca80b3)))) (q (q (q (w 0x8342fc86070022 0x16400e8331060e 0x684389815080c3 0xdac1b3817504ae) (w 0x7241d283a906ca 0xd82031c5f501a6 0x7043c9819f015a 0x26842498495022e)) (q (w 0xc4425b87d302ea 0x14b41068039003a 0x29c1b2895e814f 0xfc302806303c6) (w 0xb7418385f90046 0x12dc00e801f0662 0x18410680590072 0x1f4c0c488468047))) (q (q (w 0xdb41ae86070bea 0x257c1b2836b06ce 0xfe00886050072 0xfc49087130d9d) (w 0xc1c2fc8023041a 0x1814241801f003a 0x7418385f90022 0x7418a8603003e)) (q (w 0x13dc18c81ec803b 0x8e1b6895e803f 0x208c10480890019 0x110c47180f0807f) (w 0xbc202cc20d0622 0xdac218821b0ea2 0x18e295887880c3 0x24a2053c38b08a1))))) (q (q (q (q (w 0x13441d4835d04e2 0xeba054c34509da 0x3740a040ad91c6 0x2041ea83d703f6) (w 0x76c09d8966817b 0x4cc4b340d1885e 0x94c0b240ef8faa 0x1c540a840f185b6)) (q (w 0x148414880ac81eb 0x75a056c30b0706 0x14ec055410791c6 0x1c32940ab870a) (w 0xc2c0aa8106822b 0x4408a41078a76 0x41c31980550c4a 0x41e262817880ab))) (q (q (w 0x9cc21c837304f1 0x4661c18286822b 0x17da095c33f0e39 0xd042fb413382d2) (w 0x50620f85f88277 0x8a401341498bee 0x2540018048804f 0x5361ff809a8297)) (q (w 0x1d3c22788b904a1 0x78c28984df0f1a 0x546296843f0986 0xb144508113103d) (w 0x1e640e341138456 0x9ec0fa415d8bea 0x6bc09a85bc82cb 0x27c0fb802903e2)))) (q (q (q (w 0x5a603c81b1014a 0x15da041c0830019 0x28c2fc417589b2 0xe341c982508147) (w 0x5ee29588ac82f3 0xcfc47081a101e9 0x67e18881c48313 0xdd2075c30b01d5)) (q (w 0x148409341af89b2 0x7060058498824f 0xcaa0e1c0650a8d 0x4dc077406780ce) (w 0x40621b810081df 0x45200fc4f9003d 0x1fc00b41158436 0xae1de802a802f))) (q (q (w 0xf6a081c07b0205 0xf1a09bc1e50e26 0x1f5400941c58a36 0xa542a7815a8027) (w 0x540c1402b8056 0x5a203ec07d0142 0x31c03c81b100ee 0x2d603d80b480ef)) (q (w 0x56e181823705f9 0x2d2079c0f30219 0x8400640b58696 0xf040a28285006e) (w 0x8611484c707c2 0xb601680310141 0xc611680fb07e5 0x33a01bc89b01fd))))))) (q (q (q (q (q (q (w 0xf9c0d240a18356 0x1d9c28581df0d16 0x18e2067c4cf077a 0x18dc2f683ff003a) (w 0x7b4131816e81f7 0x136420e817509f6 0x39c08641458316 0x436406820a81cf)) (q (w 0x65a018c43f0061 0xe043d040f981f2 0x58e2ca816282d3 0x4fa0b7c41b0d7d) (w 0x10fc09fc2f30de6 0x4f609e86a6832f 0x6960d0833101a9 0xedc1d9835111c5))) (q (q (w 0x67c2d781ab8622 0xb0c09e83b6833f 0x17dc04d85f8827b 0x76e0a2825083af) (w 0x1cc03f802b04b9 0x1f42015c5931282 0x126c08381c908d2 0xe5c09b80cb0072)) (q (w 0x4ac27382da8073 0x50c302407389c6 0x18c1c8825080ff 0x1e640f540638a56) (w 0x17d44b685fa8197 0xcc4040894683bb 0x131407b80ad01fa 0x48c1e489aa815b)))) (q (q (q (w 0x21c0c28427068e 0x2040d986ed0e36 0x3de1cc84d4810f 0x2b6056872f0c2d) (w 0xcc407b83e901a9 0x204056852b10e2 0x17dc0ee838300ee 0x3560b78106815b)) (q (w 0x25b40be80870c79 0x21c1ee40f7815a 0xff43168629024e 0x140c20f81d707fe) (w 0xf72043c0ad01ee 0x2b404380e90e5e 0x21c03b8608810f 0x152c0e78988810f))) (q (q (w 0x1f24069813b00f6 0x732056c5fb01a6 0x1fc30040e98372 0xde207bc0ad010e) (w 0xfdc3ee80f10056 0x2624069881b04e2 0x139404d85fb0266 0x17fc056850701ee)) (q (w 0x2640ad402b8bea 0x5dc09b8221001a 0x62204cc4a3094a 0x79401c809903f6) (w 0x75a01cc4c50e26 0x128c07a402b8056 0x7941ec83d703f6 0x32e03d80ca8133))))) (q (q (q (q (w 0x100c04c40f58c0a 0x116409780f48133 0xe1c19940f58056 0xaf415c87cf037e) (w 0x1d6c1a582db08fe 0x3d430b861100f6 0xe0c2628459025e 0x4ba07ac02b0616)) (q (w 0x193a07bc0870286 0x1fa07ec61301d2 0x3dc07e85f50196 0xae015808701ea) (w 0x75a03fc09d0f09 0x116432b402b8056 0x9c4078409d8056 0x1ec1a0854b0752))) (q (q (w 0x32e02b863901a6 0x34c40d83650071 0x50c30285fb124e 0x21c015809d0196) (w 0x141c3ef803881eb 0xcfc39084f48073 0x185c01c802e81fb 0x32c0a180f50c1a)) (q (w 0xe60158087013a 0x352043c0e90801 0x232a04ec52b0566 0xbd41b180630176) (w 0x21c4075810702ce 0x131401580870a56 0xe407b830b0706 0xbc04e805680c7)))) (q (q (q (w 0xae015803900c6 0xe639181fb00a5 0xae2fb802b0281 0x1ec4302813300e5) (w 0x14e2fd802b0102 0x1ec430286eb0255 0x14c02bc5fb0102 0x195c0eb40538056)) (q (w 0x1c3c3c4405380a6 0x30c040815f093a 0x4bc1c1830b01d6 0x14bc20f85f9098a) (w 0x262029c02b00a6 0x14c0c640638342 0x142029c5f70056 0xbd412840738192))) (q (q (w 0x22fc0f181070722 0x14c0b584c50a5a 0x64a015c1490056 0xec00640538992) (w 0x9c3bf80e3059a 0x9e18583bf0452 0x65c37981c90a25 0x14ac21f84c30566)) (q (w 0x5d41c6835e8077 0x72c25881af0a1a 0x14c02b86050a46 0x5440a0872f0056) (w 0x502029c0530056 0x14e0158053004e 0x15e30080ad0be9 0xf6c20181fb0cb9)))))) (q (q (q (q (q (w 0xf0438981e507ae 0x5140588250810f 0x229a04cc3990a3e 0x206c1b281c303a2) (w 0x17ec06987f50936 0x10fc04c86050bea 0x14c01584c300ae 0x21d4041811680af)) (q (w 0x79414f821101f2 0x130c1e0824b0e26 0x15c0a040318062 0xaa02bc053031a) (w 0x422013c057004e 0x15c029802b0316 0xac1a580868107 0x21e04183dd00a6))) (q (q (w 0x21c314840500fd 0x9c04183dd0c5a 0x119c0ed4027883e 0x107c03f40838a56) (w 0x14ac15884710806 0xf74018883104a2 0x10fc21281190106 0x14c01584c3004e)) (q (w 0x17dc029818d00ae 0x10fc09f893a804f 0xbe2015c2b30a56 0x131445081790226) (w 0x8fa018c307058a 0x48413e800d0096 0xb1410482030462 0x12e1288207060e)))) (q (q (q (w 0x17ea029c1b90151 0x13143ec808f10d2 0xd202bc0270016 0xfc13e84df0786) (w 0x15c0cc82090096 0x85c018803d05f2 0xb14262800b060e 0x3340294031804e)) (q (w 0x9c2da8030806b 0x7e43034031872e 0x44c12c403d8c06 0xc1c450885f0f7a) (w 0xd04310856b058a 0xf0c033404b8662 0x228413f805384a2 0xb14112808d111a))) (q (q (w 0xb14184881910c2 0x19426084a90276 0x1812025c3310096 0x14a025c04b068a) (w 0x234446827f040e 0x206443084ad044a 0x19416280710612 0x15e2fb80538982)) (q (w 0xc3426081a30c09 0xcc402b834b0bf6 0x5a4128404b8096 0x15e29b816102aa) (w 0x5ea025c04b0c05 0x54c23240678566 0x13602680e680e3 0xa42ab87fd0129))))) (q (q (q (q (w 0x20e00b895280ff 0x294330807f021d 0x70203fc08101a6 0x14dc0aa84dd103e) (w 0x9420c40878616 0x1ef40ec83ce804b 0x130416287b9104e 0x13044a44099861e)) (q (w 0x23c432409d861e 0x2643048081013a 0xd9439440998322 0x2660c8860d0132) (w 0x150a04ec1910c2d 0x183a054c66b0322 0x18642a18719113a 0xc3c260809d0322))) (q (q (w 0x1d3430440998132 0x13040d186050016 0x64430c8191061e 0x76402940998132) (w 0xb1418784c1104e 0x1fe03f85f680a7 0x12c01e85fb00a6 0x17ea01ec2ed0c06)) (q (w 0xf4054860700fe 0x12c301809905da 0x7ec0278104807b 0x181c0d1810a80a7) (w 0x13040258099007a 0xf63008603061e 0x1bbc18786810c09 0xf433280410bf6)))) (q (q (q (w 0x42c31f403d8c06 0xc24256867d112e 0x63c17486048083 0xd8414c800c80ff) (w 0x80440c8893041e 0x1304355807f00da 0xb141cd830f05d2 0x10c086406d895a)) (q (w 0xbec052800d103e 0xd94465869902fe 0x21404f83a5011e 0x34c18784c10c46) (w 0x1b2c312407f85d2 0x1b6036807f117a 0x181402086ed0bed 0x12c1d182e900da))) (q (q (w 0x132020c603007a 0x5fc01b800d02ce 0x41c1cb8301106a 0x123429284c100ca) (w 0x10418788370922 0xf2a01bc03d0c06 0xd3a01ec25f04b6 0x6c419e40418b52)) (q (w 0xf42d58041019a 0xef4057841f0b06 0x19641fa83c6807b 0x36c0cf404186e2) (w 0xc4409e404b8a5e 0xc82036c53f0566 0x11c2aa407f8362 0xde01b85f8808f)))))))) (q (q (q (q (q (q (q (w 0x232042c36d0c0d 0x3c12682e30592 0x16b42fe854f041a 0x1942ff8061007a) (w 0x1814035841f0bee 0xa9c019400f8662 0x834123824d055e 0xcd400783fb0bfa)) (q (w 0x13c1d283310686 0x1b3403780930baa 0x1ac1d181b10b3a 0x181c2ff86050bee) (w 0x2143018065083e 0x3e0648601006e 0x18142fb851d0df1 0x3c20f8603097a))) (q (q (w 0xbdc303400f806e 0x120c0074033868a 0x1c301400f8bf6 0xa9c1284007801e) (w 0xf625e86f8801f 0x1e42ce809300fd 0xdc003801d0bfa 0x13e1d185fb01a6)) (q (w 0x16e40a3844509ad 0x14141dd84bd095a 0x181402786070776 0x13e30185f7000e) (w 0x34c01b836d1039 0xf430340618746 0x17ec2fb804f00c2 0xd640a7403d8c06)))) (q (q (q (w 0xacc3ba404f8cfe 0xc4c1ac804f083a 0x1dd2027c0070c06 0x1e41598415030e) (w 0xe8c02786050366 0xc4c33f8497095a 0xf42fb80070c06 0x17ea01ec0370842)) (q (w 0x14f430285250066 0xdc003803d0a62 0x34c2fd40338c06 0xf429e83a30066) (w 0x492003c603000e 0x9d419140338236 0x1f544b7819a806f 0x93c08083c70d16))) (q (q (w 0x994050840b0676 0xf6267807909c2 0x1c17581e10309 0xf1a019c42f0066) (w 0x28435b851b0272 0x17fc14b85fc809f 0x19608e818080c3 0x1ae32580310c55)) (q (w 0x1be2fc80310c0d 0x1fe32a80310c61 0xf1c34a81650cb1 0x182a042c51b0142) (w 0x18fa046c6190062 0x15a04cc6270062 0x181202bc30506b2 0x1424032409d8146))))) (q (q (q (q (w 0xf842fe40a98376 0x14e2056c5ff0bf2 0x3940b98001002a 0x603c81850302) (w 0x60200ac09500f9 0x158a04ac1710352 0x2542c5858906d2 0x1ce03c80c900e6)) (q (w 0x219c057c0290149 0x2bc04f40b180f2 0x1c614e8070815f 0x12042b088ff0091) (w 0x1260ab84890492 0x1e9c2b0856d0295 0x2c4024813508ca 0x3244348569014a))) (q (q (w 0x12621b816d00e2 0x17e401880550c7d 0xb34160405580fe 0x238c1c282f9048a) (w 0x8a4263830b077e 0xe001801480e3 0x17e43ff808f10d1 0x166a00ac5f70bfe)) (q (w 0x1c2c1d480750036 0x40c1a087a50162 0x5600a80810192 0x6e30884cd0c6d) (w 0x17fc03fc0710bf5 0x20a00ac0150bf2 0x21a405280290682 0x20e2fb80790192)))) (q (q (q (w 0x39416c83490409 0x1402d805f00ea 0x27c0528029002e 0x2dc00a405f8102) (w 0xabc0074015800e 0x1240ff8564801f 0xcc03980d101de 0x1e406480510ad2)) (q (w 0xce00a800707fe 0x4a435280b30749 0x1402e805b01be 0x17f41de87e901c2) (w 0x3240528029012a 0x1d8a024c86900f2 0x17d421d816b01e6 0x1402d804901ba))) (q (q (w 0x294021802901c2 0x1e443480c90ad2 0x742fe83bd07fa 0x5401980070c02) (w 0x2dc041800700de 0x219a014c077000e 0x8fc15d800f018a 0x25c160800d041e)) (q (w 0x44c34c82fb011e 0x2c45083070f7a 0x2fc01b850e801f 0x17c3b181df0aba) (w 0xce41a4811f0ece 0x5cc02d80750302 0x2bc4338095000a 0x1c04080a5002e)))))) (q (q (q (q (q (w 0x17d405585fa800b 0x17dc17680050186 0x6944264005801e 0x105c05e849b0eee) (w 0x18042fe879b0962 0x1c04083fd07fe 0x28c00785f7000a 0x1540464005800e)) (q (w 0x1c05182ed000a 0x2bc0488046800b 0x12007c09f014a 0x1600a802900ee) (w 0x189200ac0fb0c35 0x5e018863f0016 0x120c002c0050c09 0xce05081c48053))) (q (q (w 0x18ca01bc0270c49 0x5c01b86270096 0x18fc0388632802f 0x23400b82d1004e) (w 0x1154056404380d6 0xcc0cd813104da 0x102c19d86950d16 0xf44a286c908b6)) (q (w 0x2a428381bd035a 0x1422c80070086 0x15e4000403d8052 0x104c2e085c50ace) (w 0x6e00d862a8003 0x180400d807f0bf1 0x8200dc029007a 0x1e400d40098012)))) (q (q (q (w 0x15b400180e48037 0x16842d381830ae6 0xb41f3821f090a 0x2a40278033087a) (w 0x10bc0ca84050d6e 0x5a001c00707fe 0x1c001808d0e5e 0x41fe80ce8007)) (q (w 0x1b244a2833b069a 0x1c05080a9037a 0x133431f40018006 0x17e40008031011a) (w 0x1e400380030c02 0x600d80050052 0x100c06e80610291 0x6f416989450f96))) (q (q (w 0x1014030400385da 0xb4c03280dd0806 0xc20f8037037a 0x3040d54003800e) (w 0x107c2fa853f0bee 0x2141fa83650bf6 0x1b200bc0030c02 0xec30c401b8182)) (q (w 0x107c01b801b0c22 0xc30080170bf6 0xa40008079000e 0x1f42c04003800a) (w 0x13c1f382ef090a 0x642ba80d70b16 0x1d4c20285ad0492 0x256c39c819504aa))))) (q (q (q (q (w 0xffc35b8583085e 0x5e0038115099e 0x18d4067834d04c9 0x1c30d8015003a) (w 0x5c300841f07be 0x5605480a10082 0x6c01780cf0c1d 0x6630083df003a)) (q (w 0x183c1c3840f0fd5 0x7400d8019005e 0x28402080150292 0xf7c00382ed0152) (w 0x1e400b8601099e 0x100c44486ea802b 0x6f4169806501ba 0x1c0a6803708b2))) (q (q (w 0x29c30c4017802a 0x1cf419885fb0036 0x1c20f81bd006e 0x1e400a80170c02) (w 0xa400280010006 0x20c4203400180ee 0x32001c01d08a2 0x207c1ca88a302b2)) (q (w 0xb9c1aa81d9041e 0x12cc16283070f66 0x1e1858008800b 0x1aaa002c8a10009) (w 0x83401f8307108e 0x2740008713058a 0x56000844c8013 0x5e000871310f5)))) (q (q (q (w 0x2600a80090c05 0x63200cc00100b1 0xd418e401b8002 0x262fd80010012) (w 0xcc41c280d90765 0x5742a087990d92 0x7628384e50bea 0x156a004c0190011)) (q (w 0x66000803900c6 0x3c2010c0090275 0xe941d4836f00f6 0x242fb806f0042) (w 0x21b4303402181a6 0x2401080270bee 0xa600d85f48043 0x180c00080210639))) (q (q (w 0x40444021802a 0xbe000808a805b 0x662019c00102ed 0x410440398002) (w 0xf600080ec8077 0x1c4a00fc001003d 0xaa400f40018002 0x14dc00b816309aa)) (q (w 0xd2c00c40178002 0x180400b86050002 0x242fb80210bf6 0x6600a8602802f) (w 0x2400b8607004e 0x8640fd812c802f 0x11f423f83e505b2 0xde01b8620803f))))))) (q (q (q (q (q (w 0x7a01fc0990c75 0x142c354860506ca 0x10bc18580010d6e 0x195c176806f0bfe) (w 0x9c00b8459000e 0x842fd80150c06 0x1572000c0090bee 0x7bc1f581c7036a)) (q (w 0x146417d84d50432 0x2bc302808f03aa 0x74063885d0002 0x17d44a8838500f6) (w 0x17fc32b842f0036 0x5c22c830b000e 0x180c176806f004e 0x17dc01085fb002a))) (q (q (w 0x600481490012 0xec18386990019 0x14450802d0f7a 0x1401a8604800b) (w 0x17ec2fa85f90bee 0xb4017800c800b 0x408185fc800f 0x1600d80050bf6)) (q (w 0x14004c0b70c05 0x5c0118004802f 0x2743014005802a 0x1600285fa802f) (w 0xc2c159802510e1 0x7600080570a6e 0x7e1c084d50079 0x1812010c0010bf9)))) (q (q (q (w 0x7c00e4023810e 0x8c46e86050a6e 0x2e4002401d800a 0x17e4014801d01d2) (w 0x24c022401d8c02 0x13a4009800f0f7e 0x229c063874903a6 0x8400e84cf036e)) (q (w 0x6c2fa801d016e 0x1e2a007c0150c06 0x8641c282fb00f6 0x2e4185800f0f82) (w 0x1c42ff4013800a 0x17e401080050026 0x2512002c0b70052 0x3c22c86eb0f32))) (q (q (w 0xa4000800509ca 0x3e03780058032 0x672004c6030012 0x3417288030066) (w 0xb141808039000e 0x139400583070076 0x14329862f098a 0x6e403d80fc800f)) (q (w 0x132005c005006e 0x268413e816701fe 0x1064115817f020e 0x131429582b300ce) (w 0x36000830b0706 0xfc00680b50c99 0xf0c00380370016 0x18bc329800907be))))) (q (q (q (w 0x1e0008005001e 0x69c1c580030dd5 0x229c0f980690222 0x17ec3cc80c70e92) (w 0x26c01b8607006a 0x2427283bd07fa 0x400280070042 0x1430340038c06)) (q (w 0x574029871e800b 0xc4401586eb0f3e 0xd40f885fb03a2 0x17fc00b8799018e) (w 0xc400181e90bfa 0x14013800f0022 0x17d400a86030002 0x36))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h64 h78 h79 h91 h92 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u84 := (R (R (R Z4018 u20 20) u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716604 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1731,Z2658,(R (R Z4061 u27 27) u91 91)⟩,⟨(R u12 Z475 12),(R u101 Z1985 101),(R u57 Z2925 57),(R u12 Z475 12)⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2221,Z3208,(R u92 (R u84 Z1017 84) 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2413,Z3517,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1788 u33 33) u36 36),Z2795,Z4121⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z2034 u36 36),(R u121 Z2942 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1082 21),(R u37 Z2284 37),Z3293,(R u21 Z1082 21)⟩,⟨Z1500,Z2444,Z3644,Z1500⟩⟩,⟨⟨Z139,(R (R u100 Z1867 100) u116 116),Z2838,Z4141⟩,⟨(R u79 Z775 79),(R u57 Z2076 57),(R u121 Z3028 121),(R u79 Z775 79)⟩,⟨(R u85 Z1157 85),(R u14 Z2342 14),Z3312,(R u85 Z1157 85)⟩,⟨Z1527,(R u121 Z2516 121),Z3810,Z1527⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),(R u65 Z434 65)⟩,⟨Z903,Z2164,(R u121 Z3144 121),Z903⟩,⟨(R u84 Z1215 84),(R Z2379 u78 78),Z3359,(R u84 Z1215 84)⟩,⟨Z1588,Z2600,(R (R Z4034 u27 27) u91 91),Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u100 Z1750 100),Z2766,Z4068⟩,⟨Z495,(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z495⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u92 Z1328 92),(R u79 Z2417 79),Z3524,(R u92 Z1328 92)⟩⟩,⟨⟨(R u1 Z90 1),(R u100 Z1799 100),(R Z2803 u117 117),Z4125⟩,⟨(R u79 Z656 79),Z2045,(R u121 Z2973 121),(R u79 Z656 79)⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),Z3297,(R u85 Z1106 85)⟩,⟨(R u14 Z1506 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661,(R u14 Z1506 14)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4152⟩,⟨(R u14 (R u12 Z790 12) 14),(R u121 Z2100 121),Z3052,(R u14 (R u12 Z790 12) 14)⟩,⟨(R u85 Z1171 85),(R u14 Z2347 14),Z3317,(R u85 Z1171 85)⟩,⟨Z1539,Z2560,Z3824,Z1539⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1937 101),Z2887,(R u65 Z443 65)⟩,⟨(R u84 Z922 84),Z2168,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z922 84)⟩,⟨Z1223,Z2385,Z3427,Z1223⟩,⟨Z1606,(R (R Z2618 u59 59) u179 179),Z4041,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u100 Z1754 100),Z2771,Z4072⟩,⟨(R u12 Z516 12),(R u101 Z2000 101),(R u121 Z2933 121),(R u12 Z516 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2260 100),Z3258,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u79 Z2424 79),Z3608,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨(R u1 Z103 1),Z1811,Z2812,Z4131⟩,⟨(R (R u14 Z692 14) u142 142),Z2051,(R u121 Z2977 121),(R (R u14 Z692 14) u142 142)⟩,⟨Z1129,Z2329,Z3301,Z1129⟩,⟨(R u14 Z1512 14),Z2483,Z3668,(R u14 Z1512 14)⟩⟩,⟨⟨(R Z270 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2853 u117 117),Z4165⟩,⟨(R u12 Z795 12),Z2117,(R u57 Z3111 57),(R u12 Z795 12)⟩,⟨Z1191,Z2356,Z3322,Z1191⟩,⟨Z1553,(R (R Z2567 u58 58) u178 178),Z3868,Z1553⟩⟩,⟨⟨(R u12 Z462 12),(R u37 Z1960 37),(R Z2906 u116 116),(R u12 Z462 12)⟩,⟨Z929,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3186,Z929⟩,⟨(R u57 Z1242 57),Z2394,Z3488,(R u57 Z1242 57)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2642 u116 116),Z4048,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1765,Z2791,Z4078⟩,⟨(R u79 Z556 79),Z2025,(R u121 Z2938 121),(R u79 Z556 79)⟩,⟨(R u21 Z1077 21),(R Z2272 u76 76),Z3262,(R u21 Z1077 21)⟩,⟨(R u21 Z1461 21),(R u79 Z2428 79),Z3613,(R u21 Z1461 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1848 100),Z2823,Z4137⟩,⟨(R u79 Z751 79),Z2064,(R u121 Z2981 121),(R u79 Z751 79)⟩,⟨(R u21 Z1140 21),(R u14 Z2336 14),Z3305,(R u21 Z1140 21)⟩,⟨(R u14 Z1516 14),Z2487,Z3746,(R u14 Z1516 14)⟩⟩,⟨⟨Z404,(R u37 Z1909 37),Z2859,Z404⟩,⟨(R u79 Z812 79),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3132 121),(R u79 Z812 79)⟩,⟨Z1202,Z2367,Z3327,Z1202⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z2590 u116 116),Z3908,(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R u37 Z1971 37),(R Z2910 u116 116),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u84 Z969 84),Z2217,Z3204,(R u84 Z969 84)⟩,⟨(R u121 Z1280 121),(R Z2408 u15 15),Z3496,(R u121 Z1280 121)⟩,⟨Z1656,Z2646,(R (R Z4055 u27 27) u91 91),Z1656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1732,Z2753,(R (R Z4062 u27 27) u91 91)⟩,⟨(R u14 Z477 14),(R u101 Z1986 101),(R u57 Z2926 57),(R u14 Z477 14)⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2222,Z3209,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2414,Z3519,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z69 65),(R u100 Z1796 100),Z2796,Z4122⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u100 Z2042 100),(R u121 Z2943 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),Z3294,(R u21 Z1083 21)⟩,⟨Z1501,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645,Z1501⟩⟩,⟨⟨Z141,(R (R u100 Z1868 100) u116 116),Z2839,Z4144⟩,⟨Z777,(R u57 Z2080 57),(R u121 Z3036 121),Z777⟩,⟨(R u85 Z1159 85),(R u14 Z2344 14),Z3314,(R u85 Z1159 85)⟩,⟨Z1530,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3816,Z1530⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1933 101),(R (R Z2881 u64 64) u184 184),(R u65 Z437 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z2165,(R u121 Z3150 121),(R (R Z904 u17 17) u20 20)⟩,⟨Z1217,(R Z2380 u78 78),Z3372,Z1217⟩,⟨(R u79 Z1589 79),Z2606,Z4035,(R u79 Z1589 79)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1751 100),Z2767,Z4069⟩,⟨Z505,(R u101 Z1996 101),(R u121 Z2930 121),Z505⟩,⟨(R u92 (R u84 Z1032 84) 92),(R u100 Z2254 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1339,(R u79 Z2418 79),Z3525,Z1339⟩⟩,⟨⟨(R u1 Z91 1),(R u100 Z1800 100),(R Z2804 u117 117),Z4126⟩,⟨(R u79 Z657 79),(R u100 Z2048 100),(R u121 Z2974 121),(R u79 Z657 79)⟩,⟨(R u85 Z1107 85),(R u101 Z2316 101),Z3298,(R u85 Z1107 85)⟩,⟨Z1507,Z2465,Z3663,Z1507⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R u101 Z1889 101),Z2849,Z4153⟩,⟨(R u14 Z791 14),(R u121 Z2102 121),(R Z3099 u116 116),(R u14 Z791 14)⟩,⟨Z1180,(R u14 Z2348 14),Z3318,Z1180⟩,⟨Z1541,(R (R Z2562 u58 58) u178 178),Z3825,Z1541⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1939 101),Z2888,(R u65 Z446 65)⟩,⟨(R u84 Z924 84),Z2169,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u84 Z924 84)⟩,⟨(R u84 Z1226 84),Z2387,Z3428,(R u84 Z1226 84)⟩,⟨Z1608,(R (R Z2619 u59 59) u179 179),Z4042,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1755,(R Z2776 u53 53),Z4075⟩,⟨(R u12 Z521 12),Z2011,(R u121 Z2935 121),(R u12 Z521 12)⟩,⟨(R u85 Z1060 85),Z2261,Z3259,(R u85 Z1060 85)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2425,Z3610,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1817 u97 97),Z2813,Z4132⟩,⟨(R (R u14 Z693 14) u142 142),(R u100 Z2054 100),(R u121 Z2978 121),(R (R u14 Z693 14) u142 142)⟩,⟨(R u21 Z1130 21),Z2330,Z3302,(R u21 Z1130 21)⟩,⟨Z1513,Z2484,Z3670,Z1513⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1906 37),(R Z2855 u117 117),Z4166⟩,⟨(R u12 Z796 12),Z2135,(R u57 Z3112 57),(R u12 Z796 12)⟩,⟨Z1192,Z2358,Z3323,Z1192⟩,⟨Z1557,Z2586,Z3901,Z1557⟩⟩,⟨⟨(R u12 Z463 12),(R u37 Z1961 37),(R Z2907 u116 116),(R u12 Z463 12)⟩,⟨Z936,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198,Z936⟩,⟨(R u57 Z1245 57),Z2399,Z3489,(R u57 Z1245 57)⟩,⟨(R (R Z1630 u64 64) u160 160),(R Z2643 u116 116),Z4049,(R (R Z1630 u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1782,Z2792,Z4115⟩,⟨(R u12 Z566 12),Z2026,(R u121 Z2939 121),(R u12 Z566 12)⟩,⟨(R u21 Z1078 21),Z2276,Z3263,(R u21 Z1078 21)⟩,⟨(R u21 Z1462 21),Z2435,Z3632,(R u21 Z1462 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1851 100),Z2824,Z4138⟩,⟨(R u79 Z756 79),(R u57 Z2067 57),(R u121 Z2982 121),(R u79 Z756 79)⟩,⟨(R u21 Z1142 21),(R u14 Z2339 14),Z3306,(R u21 Z1142 21)⟩,⟨Z1518,Z2488,Z3752,Z1518⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1910 37),Z2860,(R u1 Z408 1)⟩,⟨(R u79 Z813 79),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u79 Z813 79)⟩,⟨(R Z1205 u20 20),Z2369,Z3328,(R Z1205 u20 20)⟩,⟨(R u79 Z1582 79),(R Z2591 u116 116),Z3909,(R u79 Z1582 79)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R u37 Z1972 37),(R Z2911 u116 116),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u84 Z972 84),Z2218,Z3205,(R u84 Z972 84)⟩,⟨Z1288,Z2409,Z3500,Z1288⟩,⟨Z1712,Z2648,(R (R Z4056 u27 27) u91 91),Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1735 u33 33) u36 36),Z2764,(R (R Z4063 u27 27) u91 91)⟩,⟨(R u14 Z478 14),(R u101 Z1987 101),(R u57 Z2927 57),(R u14 Z478 14)⟩,⟨(R u92 (R u84 Z1026 84) 92),Z2250,Z3210,(R u92 (R u84 Z1026 84) 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3521,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1797 100),Z2797,Z4123⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z2043 100),(R u121 Z2944 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),Z3295,(R u21 Z1085 21)⟩,⟨(R u14 Z1503 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3649,(R u14 Z1503 14)⟩⟩,⟨⟨(R u12 Z146 12),(R (R u100 Z1869 100) u116 116),Z2840,Z4145⟩,⟨(R u14 (R u12 Z788 12) 14),(R u121 Z2093 121),(R u121 Z3037 121),(R u14 (R u12 Z788 12) 14)⟩,⟨(R u85 Z1168 85),(R u14 Z2345 14),Z3315,(R u85 Z1168 85)⟩,⟨Z1533,Z2541,Z3817,Z1533⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1934 101),(R (R Z2884 u64 64) u184 184),(R u65 Z440 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z2166,Z3158,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1219 84),Z2382,Z3375,(R u84 Z1219 84)⟩,⟨(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),Z4039,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u100 Z1752 100),Z2768,Z4070⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 Z1997 101),(R u121 Z2931 121),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z2420,Z3545,(R u92 (R u84 Z1431 84) 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1801 100),Z2806,Z4129⟩,⟨(R u79 Z660 79),(R u100 Z2049 100),(R u121 Z2975 121),(R u79 Z660 79)⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3299,(R u85 Z1109 85)⟩,⟨(R u14 Z1510 14),Z2477,Z3665,(R u14 Z1510 14)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u101 Z1891 101),Z2850,Z4162⟩,⟨(R u14 Z793 14),(R u121 Z2106 121),Z3105,(R u14 Z793 14)⟩,⟨Z1182,(R u14 Z2349 14),Z3319,Z1182⟩,⟨Z1544,(R (R Z2563 u58 58) u178 178),Z3854,Z1544⟩⟩,⟨⟨Z459,Z1958,Z2899,Z459⟩,⟨(R u84 Z925 84),Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u84 Z925 84)⟩,⟨(R u84 Z1227 84),Z2388,Z3430,(R u84 Z1227 84)⟩,⟨Z1609,Z2639,Z4043,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1758,(R Z2778 u53 53),Z4076⟩,⟨(R (R Z538 u15 15) u27 27),Z2019,(R u121 Z2936 121),(R (R Z538 u15 15) u27 27)⟩,⟨(R u85 Z1066 85),(R u100 Z2263 100),Z3260,(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),(R u79 Z2426 79),Z3611,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1845 100),Z2814,Z4133⟩,⟨(R (R u14 Z694 14) u142 142),(R u100 Z2055 100),(R u121 Z2979 121),(R (R u14 Z694 14) u142 142)⟩,⟨(R u21 Z1131 21),(R u14 Z2333 14),Z3303,(R u21 Z1131 21)⟩,⟨(R u14 Z1514 14),Z2485,Z3689,(R u14 Z1514 14)⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z1907 37),(R Z2856 u117 117),Z4167⟩,⟨Z797,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57),Z797⟩,⟨Z1196,Z2361,Z3325,Z1196⟩,⟨Z1562,(R Z2588 u116 116),(R (R Z3902 u27 27) u91 91),Z1562⟩⟩,⟨⟨Z469,(R u37 Z1969 37),(R Z2908 u116 116),Z469⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3199,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨(R u121 Z1268 121),(R Z2404 u15 15),Z3491,(R u121 Z1268 121)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2644 u116 116),(R (R Z4050 u27 27) u91 91),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1785,Z2793,Z4117⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z2031,(R u121 Z2940 121),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,⟨(R u21 Z1080 21),(R u37 Z2278 37),Z3291,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z2437,Z3635,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u100 Z1865 100) u116 116),(R Z2829 u53 53),Z4139⟩,⟨(R u79 Z772 79),(R u57 Z2070 57),(R u121 Z3026 121),(R u79 Z772 79)⟩,⟨(R u21 Z1144 21),Z2340,Z3307,(R u21 Z1144 21)⟩,⟨(R u14 Z1519 14),(R u57 Z2490 57),Z3756,(R u14 Z1519 14)⟩⟩,⟨⟨(R u1 Z417 1),(R u37 Z1911 37),Z2862,(R u1 Z417 1)⟩,⟨Z883,Z2156,(R u121 Z3138 121),Z883⟩,⟨(R u84 Z1213 84),Z2372,Z3351,(R u84 Z1213 84)⟩,⟨Z1583,(R Z2593 u116 116),Z3915,Z1583⟩⟩,⟨⟨(R u12 Z473 12),(R u37 Z1974 37),(R u57 Z2923 57),(R u12 Z473 12)⟩,⟨Z981,Z2219,Z3206,Z981⟩,⟨Z1293,Z2411,Z3501,Z1293⟩,⟨Z1729,Z2649,(R (R Z4057 u27 27) u91 91),Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u100 Z1749 100),Z2765,(R (R Z4064 u27 27) u91 91)⟩,⟨Z479,(R u101 Z1988 101),(R u57 Z2928 57),Z479⟩,⟨(R u84 Z1027 84),(R u100 Z2251 100),Z3211,(R u84 Z1027 84)⟩,⟨(R u92 Z1326 92),Z2416,Z3522,(R u92 Z1326 92)⟩⟩,⟨⟨Z88,(R u100 Z1798 100),(R Z2802 u117 117),Z4124⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z2044 100),(R u121 Z2945 121),(R (R Z644 u5 5) u15 15)⟩,⟨(R u85 Z1104 85),(R u101 Z2310 101),Z3296,(R u85 Z1104 85)⟩,⟨Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651,Z1504⟩⟩,⟨⟨(R u12 Z152 12),(R (R u100 Z1870 100) u116 116),Z2841,Z4150⟩,⟨(R u14 (R u12 Z789 12) 14),(R u121 Z2096 121),(R u121 Z3039 121),(R u14 (R u12 Z789 12) 14)⟩,⟨(R u85 Z1170 85),Z2346,Z3316,(R u85 Z1170 85)⟩,⟨Z1537,Z2547,Z3823,Z1537⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1936 101),(R (R Z2885 u64 64) u184 184),(R u65 Z441 65)⟩,⟨(R u84 Z921 84),Z2167,Z3166,(R u84 Z921 84)⟩,⟨(R u84 Z1221 84),Z2383,Z3422,(R u84 Z1221 84)⟩,⟨(R u79 Z1599 79),(R (R Z2616 u59 59) u179 179),Z4040,(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨Z35,(R u100 Z1753 100),Z2770,Z4071⟩,⟨Z512,(R u101 Z1998 101),(R u121 Z2932 121),Z512⟩,⟨(R u21 Z1044 21),(R u100 Z2257 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u79 Z2421 79),Z3547,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1810,Z2811,Z4130⟩,⟨(R u14 Z687 14),(R u100 Z2050 100),(R u121 Z2976 121),(R u14 Z687 14)⟩,⟨(R u85 Z1111 85),Z2325,Z3300,(R u85 Z1111 85)⟩,⟨Z1511,Z2482,Z3666,Z1511⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u101 Z1895 101),Z2851,Z4163⟩,⟨(R u12 Z794 12),(R u121 Z2109 121),(R u57 Z3106 57),(R u12 Z794 12)⟩,⟨Z1190,Z2350,Z3321,Z1190⟩,⟨(R Z1547 u78 78),(R (R Z2565 u58 58) u178 178),Z3866,(R Z1547 u78 78)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u37 Z1959 37),Z2901,(R u14 (R u12 Z460 12) 14)⟩,⟨Z927,Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190),Z927⟩,⟨Z1235,Z2390,Z3445,Z1235⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2641 u116 116),Z4046,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1763 u97 97),Z2790,Z4077⟩,⟨(R u79 Z551 79),Z2020,(R u121 Z2937 121),(R u79 Z551 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2266 100),Z3261,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1458 21),(R u79 Z2427 79),Z3612,(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1846 100),Z2815,Z4134⟩,⟨(R (R u14 Z695 14) u142 142),(R u100 Z2056 100),(R u121 Z2980 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1133 21),Z2335,Z3304,(R u21 Z1133 21)⟩,⟨Z1515,Z2486,Z3690,Z1515⟩⟩,⟨⟨Z372,(R u37 Z1908 37),(R Z2858 u117 117),Z372⟩,⟨(R u79 Z811 79),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R u79 Z811 79)⟩,⟨Z1197,Z2366,Z3326,Z1197⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z2589 u116 116),Z3907,(R (R Z1574 u15 15) u27 27)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R u37 Z1970 37),Z2909,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u84 Z968 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3200,(R u84 Z968 84)⟩,⟨(R u121 Z1271 121),(R Z2406 u15 15),Z3495,(R u121 Z1271 121)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2645 u116 116),(R (R Z4054 u27 27) u91 91),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1787 u33 33) u36 36),Z2794,Z4120⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z2033 u36 36),(R u121 Z2941 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R u37 Z2281 37),Z3292,(R u21 Z1081 21)⟩,⟨Z1496,Z2439,Z3639,Z1496⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1866 100),Z2837,Z4140⟩,⟨(R u79 Z774 79),(R u57 Z2074 57),(R u121 Z3027 121),(R u79 Z774 79)⟩,⟨(R u85 Z1156 85),Z2341,Z3310,(R u85 Z1156 85)⟩,⟨(R u14 Z1520 14),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773,(R u14 Z1520 14)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z1913 37),Z2869,(R u1 Z421 1)⟩,⟨Z901,Z2161,(R u121 Z3143 121),Z901⟩,⟨(R u84 Z1214 84),(R Z2377 u78 78),Z3352,(R u84 Z1214 84)⟩,⟨(R u79 Z1587 79),Z2594,Z3916,(R u79 Z1587 79)⟩⟩,⟨⟨(R u12 Z474 12),(R Z1983 u167 167),(R u57 Z2924 57),(R u12 Z474 12)⟩,⟨(R (R Z988 u81 81) u91 91),Z2220,Z3207,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3506,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1730,Z2652,(R (R Z4058 u27 27) u91 91),Z1730⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
