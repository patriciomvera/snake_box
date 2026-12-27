import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2724715 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136349911810076) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 106115557105825) (lf 1007699)) (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 14027432133) (lf 9335178535360133824700)) (node (node (lf 30238650343447) (lf 1925246) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 6241869907) (lf 3211569)) (node (lf 1302559) (lf 68723839311925) (lf 1892455) (lf 3424633))) (node (node (node (lf 11074084997) (lf 138549069316126) (lf 11074084997) (lf 11074084997)) (lf 3288670217) (lf 1613893) (lf 2056403)) (node (node (lf 927837191354310790) (lf 136352327729216) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416572945) (lf 16040714439) (lf 3187075)) (node (lf 819742003801809042) (lf 7010591510958326464662) (lf 139103322218715) (lf 3244351)) (node (lf 123705863954585) (lf 106115557073053) (lf 8121016361) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1032227) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 113812943986823) (lf 16712130791)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 14027432081) (lf 3457297)) (node (lf 87421711769747) (lf 106115288703129) (lf 794715) (lf 3293515)) (node (lf 319523) (lf 35738356211743) (lf 68726792429645) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 105565196386356) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 647245) (lf 16980598971)) (node (node (lf 99516071190675) (lf 138553498501216) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 1613973) (lf 3195173)) (node (lf 10478164998020038606860) (lf 12685107379) (lf 1153045214430625952) (lf 3342691)) (node (lf 99517413499013) (lf 106115691307167) (lf 16040911023) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 92369580261406) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 9445602264933595545760) (lf 679987)) (node (node (lf 112710479126669) (lf 15772074038) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 15906480325) (lf 1720444884832075838)) (node (lf 3691192343) (lf 1499191) (lf 14698569883) (lf 3391797)) (node (lf 7010483411371519295630) (lf 33538661785629) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 13221601413) (lf 12214255651) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 13490495621) (lf 1728691)) (node (node (lf 114908697043081) (lf 13423370312) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783057) (lf 1712209) (lf 3260675)) (node (lf 1253401) (lf 9076653869361651826838) (lf 139103053766813) (lf 3408193)) (node (lf 88521223381137) (lf 139100905971885) (lf 6778593321) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 11274838056) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 1035937878814244998) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 15101206673) (lf 3293461)) (node (lf 120409073885339) (lf 106115288604825) (lf 8523620431) (lf 3424599)) (node (lf 29140078370853) (lf 69823350956063) (lf 16980484325) (lf 98966247473176))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 1794253) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 136354743648356) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 188021991850006) (lf 3227943)) (node (lf 121506572230797) (lf 16845889723) (lf 1876069) (lf 3309933)) (node (lf 810742502202318980) (lf 864796144299262110) (lf 17248936173) (lf 92369446043676)))) (node (node (node (node (lf 106662426886276) (lf 10603749406) (lf 106662426886276) (lf 106662426886276)) (lf 127005875298439) (lf 1597507) (lf 2007267)) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 15906480269) (lf 17249050849)) (node (lf 87421443301523) (lf 1396149973036613654) (lf 68725987057755) (lf 3359031)) (node (lf 855771900802154638) (lf 106115557187741) (lf 1071983720075411622) (lf 3416479))) (node (node (node (lf 1543577607) (lf 13422362659) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 8412634141899923931268) (lf 2040053)) (node (node (lf 7674566190327676371080) (lf 15302418532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 53331750363153) (lf 3416479)) (node (lf 1261021641035644936) (lf 101717107974297) (lf 139103322218701) (lf 3547567)) (node (lf 123705863938193) (lf 9298023808194401697964) (lf 909419) (lf 13087408144))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 5436416009) (lf 17249018041)) (node (node (lf 29139004465171) (lf 136352864600136) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 1794259) (lf 3473689)) (node (lf 981886983952629915) (lf 9150449853405433594008) (lf 1040463) (lf 3342685)) (node (lf 55528894275589) (lf 69823216672799) (lf 16980484269) (lf 13087473688))) (node (node (node (lf 110510650499205) (lf 15772057652) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 1925327) (lf 1711436585126035516)) (node (node (lf 99516339626117) (lf 136354877866086) (lf 99516339626117) (lf 99516339626117)) (lf 103915996995749) (lf 2040009) (lf 3522857)) (node (lf 103914386137229) (lf 1548349) (lf 125909316706469) (lf 3309935)) (node (lf 1026919682631049348) (lf 1441187619047702576) (lf 15906513073) (lf 10469531676)))) (node (node (node (node (lf 2483134469) (lf 125354929586206) (lf 2483134469) (lf 2483134469)) (lf 26940786663461) (lf 1614019) (lf 2023651)) (node (node (lf 113810124972175) (lf 125357211287616) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 647239) (lf 17249018049)) (node (lf 100615582834823) (lf 105015777091735) (lf 68725987057693) (lf 3506487)) (node (lf 106113677910173) (lf 139100906021021) (lf 8121016421) (lf 3359103))) (node (node (node (lf 4765048839) (lf 876579) (lf 4765048839) (lf 4765048839)) (lf 828759099802173576) (lf 6912860231) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 123709085573265) (lf 3358983)) (node (lf 10805780617) (lf 136902151184567) (lf 14832738461) (lf 3457353)) (node (lf 123708011454609) (lf 35738356244535) (lf 1958123) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 14027399365) (lf 8389615707)) (node (node (lf 29139004465157) (lf 126458870415456) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 1728709) (lf 3293467)) (node (lf 51129237069845) (lf 1531963) (lf 1843297) (lf 3440993)) (node (lf 125905692598437) (lf 106115691405495) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 110511187435657) (lf 105565330604086) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 1679437) (lf 9445872513900345131228)) (node (node (lf 6641530511650192507012) (lf 16644923512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973625493) (lf 16711753881) (lf 3260715)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 1062975421309026468) (lf 3391859)) (node (lf 56628540153895) (lf 106115691421873) (lf 1153052362329948336) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196615) (lf 141300197728433) (lf 1007667)) (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (lf 12819243183) (lf 14832771277) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 138555109113976) (lf 2080579607) (lf 2080579607)) (lf 9002839869819446395028) (lf 8255152219) (lf 3244337)) (node (lf 88521357615255) (lf 35738221912093) (lf 56631493189671) (lf 3449251))) (node (node (node (lf 13221568645) (lf 10604232734) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 13758963909) (lf 2056371)) (node (node (lf 10035389090457605734408) (lf 138551351017536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11215841098488869093392) (lf 13893165199) (lf 3195139)) (node (lf 819738705199775878) (lf 9076653869361651925158) (lf 123709890977949) (lf 3277119)) (node (lf 106113677910161) (lf 139101174472877) (lf 6912811049) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 127007083520135) (lf 16712130743)) (node (node (lf 12013723795) (lf 1032259) (lf 12013723795) (lf 12013723795)) (lf 7084346957107568115856) (lf 15101206729) (lf 3178773)) (node (lf 102815008792731) (lf 136902151184565) (lf 794703) (lf 3342667)) (node (lf 417827) (lf 69823350956087) (lf 68726792429613) (lf 86871619387416))) (node (node (node (lf 40134926082057) (lf 12080144436) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 12175328519692063703106) (lf 16846119099)) (node (node (lf 10537312403) (lf 15033417824) (lf 10537312403) (lf 10537312403)) (lf 1387141674136125476) (lf 1098999269451923604) (lf 3227941)) (node (lf 10478164998020038557708) (lf 12685107355) (lf 1859683) (lf 3391845)) (node (lf 125906229502117) (lf 105015911309471) (lf 16040714415) (lf 10201579544)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 9445602264933595480224) (lf 1666398938913718322)) (node (node (lf 95118293049477) (lf 136351656640566) (lf 95118293049477) (lf 95118293049477)) (lf 11745419407) (lf 13758931085) (lf 17249050873)) (node (lf 3691175955) (lf 1396149973036711974) (lf 16846119067) (lf 3424565)) (node (lf 720663361889681550) (lf 68723570810925) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (lf 101716705222823) (lf 125907571875973) (lf 9224480056518695862450)) (node (node (lf 97317584773261) (lf 15033172035) (lf 97317584773261) (lf 97317584773261)) (lf 12953460911) (lf 53331750412361) (lf 3293443)) (node (lf 1261021641035644936) (lf 9076653868811560468630) (lf 15101305037) (lf 3440961)) (node (lf 106113677893785) (lf 139100905971869) (lf 8120770601) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 13087604776) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 1646665) (lf 3080313)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 8265082710607389065360) (lf 3375385)) (node (lf 102815008776339) (lf 136902151184553) (lf 8523620383) (lf 3490135)) (node (lf 29139809902597) (lf 69823216705591) (lf 15906676941) (lf 100065759117336))) (node (node (node (lf 92919001325703) (lf 125356405981236) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 1925325) (lf 1711436586065690716)) (node (node (lf 10537345173) (lf 138553766936676) (lf 10537345173) (lf 10537345173)) (lf 1387141674136010772) (lf 1843401) (lf 3309863)) (node (lf 88521223348365) (lf 12550824091) (lf 7315693637) (lf 3342701)) (node (lf 1026919682631073957) (lf 860289795624386718) (lf 16040960209) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 819750800968704134) (lf 581699) (lf 2007251)) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 8707854109071898083468) (lf 17249050817)) (node (lf 100615582834835) (lf 11437260579116744491030) (lf 68725718605853) (lf 3408183)) (node (lf 855771350710796430) (lf 139101174472891) (lf 1108012517094375590) (lf 3441021))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 828759099802173604) (lf 1630279) (lf 16712114357)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 12396576851988690042896) (lf 3449251)) (node (lf 153933305790472) (lf 136901614297269) (lf 123709890863261) (lf 3227975)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 876643) (lf 109960827043856))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 12101424440460528091144) (lf 1153058410315284664)) (node (node (lf 15944596496389) (lf 138551887888456) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 1728659) (lf 3490073)) (node (lf 981886983818403986) (lf 9150418326558640242840) (lf 647199) (lf 3211615)) (node (lf 88255274378863047984037892) (lf 96111964126363120197550110) (lf 139104127590605) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 136351522422836) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 1794243) (lf 139105067180221)) (node (node (lf 10537312389) (lf 138553901154406) (lf 10537312389) (lf 10537312389)) (lf 99517816152213) (lf 1646745) (lf 3162411)) (node (lf 121508719730829) (lf 35738222026805) (lf 130307497435301) (lf 3342703)) (node (lf 1368103) (lf 175926223028284) (lf 140753462198480) (lf 13087506460)))) (node (node (node (node (lf 2483200005) (lf 126454441230366) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 1630403) (lf 2023635)) (node (node (lf 96217938911367) (lf 126456722931776) (lf 96217938911367) (lf 96217938911367)) (lf 35737416622097) (lf 909391) (lf 17248821441)) (node (lf 100615985488019) (lf 101717107859607) (lf 68725718491165) (lf 3522871)) (node (lf 123705863954589) (lf 106115557138605) (lf 6913040457) (lf 3383707))) (node (node (node (lf 79187223900077411688054791) (lf 1925155) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 828759099802157192) (lf 6912794631) (lf 2007269)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 14027448465) (lf 3383707)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 16980353181) (lf 3162443)) (node (lf 8264866511433774596240) (lf 35738356244511) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 13490495625) (lf 8389615675)) (node (node (lf 10182728842672787832836) (lf 15033262176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12550824083) (lf 1728661) (lf 3391773)) (node (lf 51131384569869) (lf 4228358203) (lf 6510321745) (lf 3490145)) (node (lf 99517145063557) (lf 106115691405471) (lf 69826438291503) (lf 10201423896))) (node (node (node (lf 110512261177481) (lf 12214362166) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 7315529805) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 136354475868312) (lf 3309867)) (node (lf 8117414157133615939724) (lf 68723570860085) (lf 1099004218327990436) (lf 3252619)) (node (lf 56628540203047) (lf 106115691323553) (lf 140753461969072) (lf 126454307012636))))) (node (node (node (node (node (lf 1106053) (lf 10470015004) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 7121298999747529801888) (lf 811091)) (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 15906513101) (lf 8523833407)) (node (node (lf 30238247673863) (lf 16644030584) (lf 30238247673863) (lf 30238247673863)) (lf 9002857884217955877012) (lf 16846135515) (lf 3326257)) (node (lf 105014166282395) (lf 68723839311917) (lf 61029808136231) (lf 3506553))) (node (node (node (lf 10000375941) (lf 11274616867) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 125907840344261) (lf 1859795)) (node (node (lf 88520417992845) (lf 12885934144) (lf 88520417992845) (lf 88520417992845)) (lf 106114751783081) (lf 16040714383) (lf 3227907)) (node (lf 819742003801809030) (lf 9076653869361651925142) (lf 16980353243) (lf 3350935)) (node (lf 123705863954577) (lf 139101174472861) (lf 8121000009) (lf 86871082516496))) (node (node (node (lf 11208351879) (lf 100066832859176) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 127007486173319) (lf 16577781943)) (node (node (lf 14161207443) (lf 1597566) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 123709085524113) (lf 3227925)) (node (lf 120407194837147) (lf 101716973658265) (lf 1040481) (lf 3178833)) (node (lf 811043) (lf 35738356146207) (lf 68726792233005) (lf 10200834072))) (node (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 1695949) (lf 1135045110511911098)) (node (node (lf 12147925139) (lf 126459138850916) (lf 12147925139) (lf 12147925139)) (lf 1387141674136125460) (lf 679959) (lf 3309861)) (node (lf 86322065875085) (lf 16845873339) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 125905692565637) (lf 105015642808479) (lf 131407143362735) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 100066161770526) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 9445602264933327044768) (lf 2023669)) (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 15906611405) (lf 141304224751841)) (node (lf 3691241495) (lf 1396149973036711958) (lf 1126020867820241050) (lf 3506485)) (node (lf 855771900802187414) (lf 68723570810909) (lf 1108016365720846534) (lf 3375485))) (node (node (node (lf 13221798021) (lf 548899) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 15369609413) (lf 16980582645)) (node (node (lf 114910844559501) (lf 15033983072) (lf 114910844559501) (lf 114910844559501)) (lf 11879702673) (lf 53331750395977) (lf 3326211)) (node (lf 1261021641035644936) (lf 106115288719541) (lf 16980386013) (lf 3506497)) (node (lf 123705863938201) (lf 139100905906333) (lf 1925227) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 109962437656616) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 4899528713) (lf 16712130745)) (node (node (lf 15944596496403) (lf 13422649416) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 1728595) (lf 3408153)) (node (lf 120407194820755) (lf 136902151184537) (lf 1040475) (lf 3178845)) (node (lf 55528894308389) (lf 34638307647519) (lf 15906676909) (lf 105563317338136))) (node (node (node (lf 110512261111943) (lf 126455917625396) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 1695939) (lf 1711436586065690684)) (node (node (lf 99516071190661) (lf 15301853284) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447603) (lf 2040033) (lf 3424553)) (node (lf 121506840682645) (lf 16845856923) (lf 7315693605) (lf 3211631)) (node (lf 1026915284316102788) (lf 1581121) (lf 16040960177) (lf 100066027552796)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (lf 1035927981531652230) (lf 680003) (lf 2007219)) (node (node (lf 113809185431687) (lf 109964048269376) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1695823) (lf 141304224555201)) (node (lf 87421443301511) (lf 101717107957927) (lf 68725987057741) (lf 3424567)) (node (lf 88521357631641) (lf 103916399665309) (lf 1108016365720617126) (lf 3506557))) (node (node (node (lf 4764803079) (lf 15301640227) (lf 4764803079) (lf 4764803079)) (lf 792726454291169416) (lf 6912811079) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 15436636262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 14027448521) (lf 3514795)) (node (lf 153933305774088) (lf 106115288719529) (lf 139103322218653) (lf 3293511)) (node (lf 106113677861009) (lf 9298010295745849426076) (lf 1007723) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 11275165736) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 13490512069) (lf 2056315)) (node (node (lf 29139004497941) (lf 13422805064) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 14698569875) (lf 3522841)) (node (lf 981886983952621714) (lf 9150449853405433495704) (lf 1040415) (lf 3318163)) (node (lf 99517413531813) (lf 96114251527134608856825886) (lf 139104127590573) (lf 123155503644696))) (node (node (node (lf 110512261111941) (lf 138550545711156) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 1925339) (lf 141304224653533)) (node (node (lf 12147990677) (lf 15436071014) (lf 12147990677) (lf 12147990677)) (lf 103916265447589) (lf 2039961) (lf 3195179)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 1099008066820260036) (lf 3482023)) (node (lf 30239724216359) (lf 175926223028272) (lf 140753462198448) (lf 109961632350236)))) (node (node (node (node (lf 9463472261) (lf 10604077086) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 1728707) (lf 2023603)) (node (node (lf 113811198828687) (lf 12885778496) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605737) (lf 14027448519) (lf 1157563659344150720)) (node (lf 100615985488007) (lf 105015642742935) (lf 12839366271999406604316) (lf 3391803)) (node (lf 88521357598865) (lf 106115557138589) (lf 6913040425) (lf 3441023))) (node (node (node (lf 9597689991) (lf 16643981347) (lf 9597689991) (lf 9597689991)) (lf 368675) (lf 98531217785703672605851654) (lf 16443547829)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 12953460905) (lf 14027432137) (lf 3178761)) (node (lf 1269787) (lf 136901614297257) (lf 139103053652125) (lf 3195211)) (node (lf 8265006124671490523280) (lf 69823350956091) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 11275321384) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 14027399305) (lf 8523833403)) (node (node (lf 10182836931262867980292) (lf 15772418144) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 837769598330101906) (lf 1810629) (lf 3490077)) (node (lf 10478020865789331144716) (lf 94905178124558541550665754) (lf 193520556802128) (lf 3514795)) (node (lf 125906229469349) (lf 106115691372719) (lf 13503516619794991923246) (lf 15771828248))) (node (node (node (lf 110512261243017) (lf 13087719478) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 6241755205) (lf 9445872513900345000124)) (node (node (lf 30238247673875) (lf 16913358972) (lf 30238247673875) (lf 30238247673875)) (lf 6936804533563976614036) (lf 1794139) (lf 3326251)) (node (lf 8117414155484147122316) (lf 35738221977645) (lf 9003074083391570215076) (lf 3375481)) (node (lf 56628540137479) (lf 106115557171377) (lf 140753327751344) (lf 10469859356))))) (node (node (node (node (node (lf 1204357) (lf 10603487262) (lf 1204357) (lf 1204357)) (lf 100616656707719) (lf 9445602264933595545776) (lf 811059)) (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 14832738501) (lf 8523735103)) (node (node (lf 1677910023) (lf 16912466044) (lf 1677910023) (lf 1677910023)) (lf 9002857885867424645268) (lf 14832853147) (lf 3375413)) (node (lf 105014031999119) (lf 68723839311901) (lf 13208364209366475784230) (lf 3539321))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 101716168335525) (lf 15369576645) (lf 1859763)) (node (node (lf 97317584773263) (lf 13422362691) (lf 97317584773263) (lf 97317584773263)) (lf 11879702697) (lf 1071971074416623758) (lf 3252619)) (node (lf 819742003734659206) (lf 9076626847213796245654) (lf 14832853149) (lf 3375425)) (node (lf 123708011454623) (lf 103915996946589) (lf 8120999977) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 927851487757353094) (lf 136356019617974)) (node (node (lf 12013756563) (lf 123158724870216) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 14027399313) (lf 3277077)) (node (lf 102814874558611) (lf 136901614280873) (lf 794655) (lf 3359063)) (node (lf 1351717) (lf 69823350956079) (lf 13429720636300764741676) (lf 92369177608216))) (node (node (node (lf 92918464454791) (lf 109963242962996) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 1679555) (lf 2072701)) (node (node (lf 86321931657349) (lf 15772450916) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 581655) (lf 3211559)) (node (lf 103914386186381) (lf 12819325083) (lf 15504023779) (lf 3178861)) (node (lf 125906229436549) (lf 864796144299327662) (lf 1076488969238724782) (lf 10469269532)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 9445602263833815416992) (lf 2056437)) (node (node (lf 918828891648401540) (lf 12214845494) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 14832738445) (lf 141304224751809)) (node (lf 3691175943) (lf 1396146124410372118) (lf 1810525) (lf 3522869)) (node (lf 855771900802187406) (lf 106115557187765) (lf 1108016365720846502) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318121808009) (lf 15369543813) (lf 16712114405)) (node (node (lf 6493974569610265067656) (lf 15301640259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766697) (lf 53331750395921) (lf 3350935)) (node (lf 153933305790484) (lf 101717107974313) (lf 15101304989) (lf 3522881)) (node (lf 106113677893777) (lf 7084401006900703232156) (lf 893035) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128655344124076) (lf 5436416069) (lf 17249018101)) (node (node (lf 29138736029715) (lf 15772221512) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 679955) (lf 3424537)) (node (lf 120409073901723) (lf 7084382990303170461848) (lf 745503) (lf 3293533)) (node (lf 55528894341157) (lf 69823216672815) (lf 16980484301) (lf 10201096216))) (node (node (node (lf 92918464454789) (lf 12080472116) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 1794255) (lf 1711436586065559612)) (node (node (lf 12147957909) (lf 15772467302) (lf 12147957909) (lf 12147957909)) (lf 101716973740197) (lf 1843353) (lf 3457321)) (node (lf 121506840682637) (lf 9224227824150620029082) (lf 13134568224772871192612) (lf 3285391)) (node (lf 1026919682362613892) (lf 1441187619047702576) (lf 17248936113) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 123155906297886) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 811075) (lf 2056439)) (node (node (lf 96217938927759) (lf 123158187999296) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 663631) (lf 17249018081)) (node (lf 100615985504407) (lf 105015777091751) (lf 53332555702301) (lf 3473719)) (node (lf 88521357631633) (lf 139100906021045) (lf 9076870067985174806694) (lf 3539325))) (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 828755251310133384) (lf 4899528711) (lf 2072821)) (node (node (lf 7674638256168252850312) (lf 876611) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460909) (lf 15101206735) (lf 3547567)) (node (lf 10268893321) (lf 106115288719513) (lf 16980353229) (lf 3342663)) (node (lf 123708011454617) (lf 1564735) (lf 1941739) (lf 125353990062096))) (node (node (node (lf 40133852209159) (lf 15771959336) (lf 40133852209159) (lf 40133852209159)) (lf 7315267629) (lf 13490512009) (lf 8523849851)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 1810643) (lf 3244315)) (node (lf 1286173) (lf 9150449853405299277976) (lf 12913288357932333383710) (lf 3408225)) (node (lf 95119098552453) (lf 96114251522628260181950494) (lf 9298226494919463764140) (lf 125354526933016))) (node (node (node (lf 92919001391241) (lf 12080627764) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 1053962173398220994) (lf 141304224522429)) (node (node (lf 12147925125) (lf 16643981419) (lf 12147925125) (lf 12147925125)) (lf 103916265447573) (lf 16711950537) (lf 3244331)) (node (lf 8117288054694580748428) (lf 68723839311931) (lf 1099008066820260004) (lf 3359091)) (node (lf 30239321546759) (lf 175926223011888) (lf 130857723101360) (lf 123155772080156)))) (node (node (node (node (lf 10000343173) (lf 136350046027806) (lf 10000343173) (lf 10000343173)) (lf 3288670245) (lf 1859779) (lf 2056419)) (node (node (lf 927837190414786694) (lf 15772155968) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605713) (lf 16040730831) (lf 3162371)) (node (lf 711652314142883974) (lf 135801968320663) (lf 15101305051) (lf 3211583)) (node (lf 106113677910169) (lf 139101174472885) (lf 8121016393) (lf 3539327))) (node (node (node (lf 10134560903) (lf 16912449571) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 127007486189767) (lf 2007221)) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (lf 11879653521) (lf 15101206733) (lf 3211529)) (node (lf 10404369013426501148690) (lf 106115288703145) (lf 9298167940976811278492) (lf 3244363)) (node (lf 303139) (lf 35738356211759) (lf 1941613) (lf 9664708624))) (node (node (node (lf 40133852274697) (lf 100067638165556) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 936859236700815496) (lf 16980599003)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 1810581) (lf 3178789)) (node (lf 10478164998020038606868) (lf 12819341499) (lf 15101305041) (lf 3539297)) (node (lf 125905424130181) (lf 106115691372703) (lf 16040911055) (lf 136349643374616))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243471) (lf 7315628109) (lf 9445872513899808129212)) (node (node (lf 1677910035) (lf 1032299) (lf 1677910035) (lf 1677910035)) (lf 9002857885867424759972) (lf 761947) (lf 3178801)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 1099008066820014244) (lf 3408249)) (node (lf 88859811084653856798556166) (lf 141300197728441) (lf 1007715) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xca2484c3c107e5 0x1d62190c3210c3a 0xc1a194c6cf0f06 0xc9217ec2fd0c2a) (w 0x76c17e475985a2 0x99c0ba40f181e2 0x12c253490b84ca 0xa0c14381550322)) (q (w 0x1e443b1490d8492 0x243e245808e8ec7 0x19fe341860f0cfd 0x1d1a341c3410601) (w 0x1e6c38849118f36 0xc3448ac6cb1227 0x1e3a48bc2c7025e 0x246e3ab89198f22))) (q (q (w 0x15e62bc86110afd 0x9041e781f50615 0x1a9c36f86f703a6 0xc34f86a50d42) (w 0x1874313858e8aff 0x24404a80b2923b 0x180c186409588ee 0x2486163830c923f)) (q (w 0x1e6c3cc4923821a 0x249e06a82e4924b 0x24ae304892986fe 0x54e16c82d702a5) (w 0x93a496c6170cf1 0x219a1edc3db07c2 0x2252497c87309e2 0x2342498c8a109e2)))) (q (q (q (w 0x1f4a499c4f509e6 0x24ce49987df09e2 0x219a36dc7910db5 0x1e6c3be493589e6) (w 0x228249bc64b0f32 0x24e646f881f034e 0x229249dc7910e51 0x1cf249ec9070d1e)) (q (w 0x67c40b473d8f16 0x1ddc305493f836e 0x13cc46347778d76 0x1c2a4a1c4ef1283) (w 0x24f448249458f06 0x25264898706928f 0x252e21385c90ae9 0x2536423833b10f1))) (q (q (w 0x253419b83491089 0x1f1c19a87cc929b 0x1d6a4a6c94d0f96 0x2546396894f8eba) (w 0x93a4a9c93b0e11 0x25560ea81dd11ce 0x235a4abc79b0e4d 0x6ac3f249598b32)) (q (w 0x2576489872692b7 0xbaa4afc3f50616 0xfbe1f7872b128a 0x1faa4b0c1d5049d) (w 0x1874180496381de 0x259e157824e92cb 0x62a4b4c2bd081d 0xb1c173496b832a))))) (q (q (q (q (w 0x25be2e4867e92db 0x1b724aec95d07e9 0x3bc43b46dd8d6a 0x192c35a878492e3) (w 0x1d543a046b58eb6 0x1d6e12084630df6 0x25ce07282d50601 0xbf24bac0e50021)) (q (w 0xedc192497783aa 0x18e41cf867c92f3 0x90435786fc92f7 0x1c243c8877e8dfb) (w 0x25b44bfc64b12fb 0x260e10383209303 0x18e433e498587be 0x198412749878756))) (q (q (w 0x258e07589629313 0x262e421833b10bd 0x262c1a283311089 0x263612f824e9317) (w 0x424c7c7910e11 0x173c33f48bf917e 0x1d74386453d8a7a 0x264e16c80109323)) (q (w 0x1e624cac2010641 0xd1c329479992ae 0x77415e823a92af 0x6b40ca8816932f) (w 0x266e3c187809333 0x17242f9499d8e56 0x1bee37d8240933f 0x179a4d0c20b0471)))) (q (q (q (w 0x264c19349a38942 0x264e10486450886 0x8ea4d2c6150cf1 0x10324d3c2af03aa) (w 0xacc2fe49a9857a 0x204c00849ab8ba2 0x46408980109027 0x26be15e8238935b)) (q (w 0x26b646289ad111d 0x26c635d8711061d 0x1e4a4a2c9450f25 0x251433749b38f06) (w 0x25d607b8974936b 0xc2a4dbc5d70bed 0x24ec3c749b98786 0x1caa4ddc3f31277))) (q (q (w 0x15ea376c6ed0f06 0x198c31549bd884e 0x1db24e0c4d1137f 0x1cf62ee84630e7a) (w 0x1f8a3a4c7830e91 0x1e0c38a49c38a8a 0x1843d047158f3a 0x1bdc3bd86a480c3)) (q (w 0xea412747a18006 0x65c0a949c5872e 0x271e19281910326 0xc0a4e4c5bf0cd9) (w 0xb1c171496192c2 0x273616883029397 0x15d24e7c2d3049d 0xb1c18545d38ba6)))))) (q (q (q (q (q (w 0xe641d6824e93a3 0x62c1b383e693a7 0x1abc35649d58322 0x1abe16a80c88d5b) (w 0xc041f18265049d 0x275e16887590606 0x1d2a4ecc2d70c55 0x93a3a5c7190eba)) (q (w 0xf0c4e849db85ae 0x277e32b866e93bb 0x102248dc91b0ab9 0xdc420549e187b2) (w 0x27964dd866e93c7 0x17ca4a9c95307e5 0x194a4f3c5fb04c6 0x13c422349e98c62))) (q (q (w 0xa04115821293d7 0x24ee49d866c93db 0x17ea4f7c74b061d 0x13c422389f1893a) (w 0xce4109828113e7 0x27ca4fac04d0836 0xa5c1fb49f38836 0x19c448c86cc93ef)) (q (w 0x14641c389f9826a 0xccc402887701aa 0x93c2df82130286 0x17ec4f385f30502) (w 0xc5c0c949fb9202 0x27ec14082130636 0x18c2a388230bf6 0x111c46a84a3093a)))) (q (q (q (w 0x151442e88a509e2 0x162c026841b13ea 0x27ee11589f293eb 0x27d62c5804d13ea) (w 0x270a36ac6b70da9 0xe841ed49f593ea 0x27f60cc840f081a 0x27a24ffc0fb0265)) (q (w 0x15724fac64113ea 0x18cc4ab4a018952 0x1a9c352800292af 0x1a9e31785748d4b) (w 0x322501c4cb0be5 0x12142eb4a058a16 0x632242c5f50bf6 0x1740994a078286))) (q (q (w 0x282e2df85f69413 0x1fd2506c0fb025d 0xc92507c7e900c6 0xbfa508c20d13b6) (w 0xda43154a1385a2 0x8341278a1105ae 0x1bc635b86f0942b 0x4238dc6b70e35)) (q (w 0xc040788a1785aa 0x286e102824e9433 0x1c3a50ec3b70d11 0x1e8412046b78d6e) (w 0x287e2df866a8f43 0x9024e6c3331399 0x1cfc23146f78dee 0x28861c7824e8e7f))))) (q (q (q (q (w 0xe9e1d38395049d 0x285a50cc3471432 0x285e183830103b6 0x16f4311836512c1) (w 0x288e25887be92c3 0x2762512c68b120d 0x8ac12782130cc2 0x27662fd89e70502)) (q (w 0x1b32513c1450a19 0xc02514c7090f22 0xd2c3294a2b84ca 0x26e2516c62d0d1e) (w 0x1ce24dcc3c312ba 0x31c16e47398eea 0x18c02f87a8818f 0x28be199875885bb))) (q (q (w 0x4ca518c5d50aed 0x1a7c0014915922a 0x1dd4377469f8d42 0xb1c4f784e88d43) (w 0x286410946ef8212 0x28660d1840493df 0x1cac519c7830d9d 0xc4251bc12f146b)) (q (w 0x151c4114a398782 0x28f6081880c9477 0x27ca4f5c41b13d5 0xa0451fc58b009a) (w 0xd8c13683ae9483 0x135c33e867913a6 0x28a41734a438c56 0x151c2d48818948b)))) (q (q (q (w 0x73406a83ee948f 0x205446487f50792 0x274c523892f11aa 0x290c33e819306e2) (w 0x27642e4862109ae 0xc5c18a831b0be6 0x21721f7c2970426 0x12741f784d78a8a)) (q (w 0x106c22384710946 0x162432484f1009a 0x290410983331386 0x162c3168653009a) (w 0x64a1f7ca3f0c82 0x151c310880f1486 0x111c251849d13b2 0xc541f7889f09e2))) (q (q (w 0x84c199831b062e 0x16242c5804d0836 0x290431686410ca6 0x194c2c5804d13f6) (w 0xc3a18ac62d0c82 0x27b44f94317858e 0x190432983150672 0xc56316858b009a)) (q (w 0xc521f7c4f111a9 0x8c00843158d16 0x8ec31482d509c6 0x285c0ea82610606) (w 0x134c008492f92ea 0x25d4181862b03b6 0x27bc29f892f139e 0x111c232846f08e2))))))) (q (q (q (q (q (q (w 0xd1c50b896109e2 0x16243208209040a 0x106c02689750c66 0xc542ac84d7125f) (w 0x13a4304830e92c3 0x11bc18a8664939f 0x2766026841b088e 0x26dc4f7c42f0af5)) (q (w 0x18ac26989f38022 0x190417682f513b2 0xc5431985890b16 0x119414082490486) (w 0x13c420d8447093a 0x27ca176c04d0496 0x11944ba830305aa 0x18cc20d8447093a))) (q (q (w 0x440f389b693b3 0x119431584d3136f 0x18cc20d8447093a 0x13c417689d905e2) (w 0xc54121824b0502 0x1904026858b0b12 0x276630484e885db 0x1c463888747139d)) (q (w 0x92418a866505d9 0x13c420d844708de 0x27c2176c04d0496 0x106c223858b0ca2) (w 0xb544db49f1809a 0x27c4319830105fa 0x90c18a89750b16 0x127423282ed0502)))) (q (q (q (w 0x92c278841b088e 0x28d409942ed809a 0x1bb411149b787ee 0x229446a83f700c6) (w 0x27c603181328ddb 0x17dc14b85450dd9 0x134c00881e70bae 0x93c1c783650c56)) (q (w 0x111c2328471093a 0x71c13284f106e2 0xccc16889cd0602 0x24bc4b082ed0426) (w 0x1564320841b12ea 0x16242c5804d03e6 0xbb631983151386 0x1bb632b83c313c9))) (q (q (w 0x27aa497c0d70269 0x5040bc4961809a 0x27ce301866e93cb 0x1c243c789fb85ca) (w 0x28fe3ab8a178d62 0x282a520c545111d 0x282e1fb866d052e 0x1c4435d87270f1a)) (q (w 0x127437781090c02 0x162c0f9843312c2 0x1bbe1c089c31482 0x1c46369899105c9) (w 0x22942a286ef1449 0x5fa377c6990a8a 0x1b6c36649918116 0x1514452415f82be))))) (q (q (q (q (w 0x228a523c6991487 0x15145124a498d32 0x285412286649497 0x17da50ac6210b7a) (w 0x1cac5054a4d852e 0x1b3c35886b30f1e 0x285407d812f0d9a 0x18c42c486410ca2)) (q (w 0x127423786550702 0x1bbc5238a4b12c2 0x282e2c589c3062a 0x1acc3958a4d07ed) (w 0x2ac0bc4a4d8d9e 0xd941618a0f02fa 0x17dc332824506da 0x143c2df8a4d0266))) (q (q (w 0x16f41f6866f0cda 0x2022055c0fb0caa 0x28ea507c81500c6 0x175a507ca0f0792) (w 0x16f42fb8665048a 0xb8a527c42f149b 0x29342bd81c713b2 0x283c08d8011149e)) (q (w 0x4cc1f983f7052e 0x1d1c36687290e16 0x1e4c35d86b10d66 0x3ec055878d0f1e) (w 0xe0431884330836 0xdb406480108157 0x16f45268665085e 0x2852359c6230c42)))) (q (q (q (w 0x282c06580ab0ca2 0x1194237849d087e 0x162c026864112c2 0x82431883150b12) (w 0x292c4e186ef041a 0x15ec47640ab948e 0x21740e381cd0d77 0x19b4301865705c6)) (q (w 0xfdc14b85f70b7e 0xe0438387270f1a 0x6440cb87be8e17 0xfcc1fb83b70542) (w 0x16a40e386ba92c3 0x1ca4358870905c6 0x180c27480fb12c2 0x20142ba89c90c02))) (q (q (w 0x4d42d480d511da 0x1e443c1878f0d9e 0x18c1c087290e56 0x2dc00e80108d63) (w 0x25840cb811b016a 0xfdc15087bf052e 0x35428c89f88d77 0x17dc2df86bb100a)) (q (w 0x18c35883f7052e 0xe0442e88d51476 0x1ac6385879b0e8e 0x1ac235dc0cb09c5) (w 0x128c21f86ef0a8a 0x162c4e18631093a 0x10cc20d804d0b12 0x151446a46b19496)))))) (q (q (q (q (q (w 0x1eda385c43f0d9f 0x10bc01180290166 0xb1431584d30022 0x32c10f86b305c6) (w 0x16a4099813501f6 0x135c150870b00c6 0x19c43cb87310e1e 0xfdc14b85f70b7e)) (q (w 0x106c32087290d9a 0xc542c58589009a 0x127423784650c62 0x292c1c089c30946) (w 0x16a4476421f8d62 0x1c3e42e88d50d67 0x16fc17181c70aee 0x19bc33886030cae))) (q (q (w 0x87c3c887090f1e 0xe0421f86310b12 0xb64315421f9496 0x1514476470989a6) (w 0x1c2c26b85a90e8f 0x2ac3848011085e 0x292c358821f0a32 0x13420d86410dde)) (q (w 0x322055c6310b12 0xb6410fc0e30282 0x151443b458989a6 0x291c17680ab0d63) (w 0x82437786b08157 0x241a055c2ed0156 0x2ac4fa82ed8a8a 0x2ae02689eb062a)))) (q (q (q (w 0xc563ca870d13f5 0x17ea055c4f50155 0x5140bc46ef8d16 0x1e0e060818a8e17) (w 0x18aa3c7c95305c5 0xec24a9c36d06d6 0xa2c04f496186c6 0x27d615083f69393)) (q (w 0xc4e189874b09d1 0xeca3a5c39b1441 0x1743da49f984ca 0x282e27688e093f7) (w 0x238a4a4c94905c9 0x194a507c0ab09da 0xfda50ac6330666 0xe1c1fb4a21946e))) (q (q (w 0x188c12f82fe946f 0x2da523c2630cf6 0x1a5c3294a4b812e 0x9141f44a4d8c82) (w 0x159c2c94a4f8486 0x1408f4a518c82 0x1743d9411f800e 0xe841274a5380c6)) (q (w 0x7b417f43918722 0xc9a52ac24505a6 0x25d252bc04b009a 0x159c2c749758836) (w 0x103c1ee839094b3 0xe444f04a5b881a 0x296c15b82ab049e 0x103c15b83da93c3))))) (q (q (q (q (w 0x1dd43b24a5b8812 0xc041af89f88ecb 0xad41ed49f98606 0xa5252ec409081e) (w 0x188c1804a5f812e 0xf7415b824e94c3 0x298e204840f07b2 0x1e02532c20d0645)) (q (w 0x26ce33787819366 0x1df2533c69b0be9 0xf641274a699222 0x29b60a1836e94d7) (w 0xc02537c52d0cfd 0x5e2538c63f017e 0x16844654a738286 0x172433d4a758b56))) (q (q (w 0x29e633d88fc94ef 0x164a4c6c2831319 0xb4c4c64a7b8086 0xc1e2078301060e) (w 0xbfa53ec0230af5 0xc0a53fc6110c4e 0xa540c6110c4e 0xaac3a546ad8d5a)) (q (w 0x2a1610883269507 0x103c20683dd0e95 0x2a2604b8190950f 0xfa2545c093016d) (w 0x9241d943e986be 0x2a3e31f8302951b 0x2a4631e81e70605 0xc9a549c28d0645)))) (q (q (q (w 0x2a5616887590512 0x299254bc63f0601 0x19143ac4a998c8a 0x1d6454a83e89537) (w 0x28ae515830287d3 0x49e0038005024d 0x2e2397c7310e5d 0x9c0bf47318992)) (q (w 0x2a544eb83e8953b 0x4821f4c2d10602 0x1032090c1250016 0xc8a092c1a707b6) (w 0x10942ba49d78092 0xe4c1274a9f8b96 0x9241da4aa18746 0x159c2c643b58486))) (q (q (w 0x2a9632b86889547 0x2a9e325899d07e9 0x2aa644683870fd9 0x2a0e5438a8314c5) (w 0x2a1e1cd82b7081d 0x15f633c861f0af9 0xc1c31185b70cf5 0xc1e1cf84090602)) (q (w 0x2aae013826703d9 0x2722487c029121d 0x16f43324045808a 0x179e2dc85e68ccb) (w 0x10c2223c41b088d 0x106c22444318832 0x175e2db85d68893 0x28ba4d1c5b91345)))))))) (q (q (q (q (q (q (q (w 0x18cc4e649c98c86 0x31e1b580c6939b 0x171a1b5c6431429 0x7040ff45c78b5e) (w 0x10f6209843c83ff 0x15922eec5b10bb9 0x6fc0e945658b66 0x261608e898483a7)) (q (w 0x269a50ac06d1341 0x18ec4de49a7867e 0x28be31a8a30937b 0x28e24f7c63b13dd) (w 0x18d42be4a31821a 0x28e61d48a468afb 0x2972508c6451421 0x106c4c94a478346))) (q (q (w 0xa16142890c9327 0x15fa04ac00d0129 0x1aac001457f837e 0x1a8e35180028d57) (w 0xea001c6a90005 0x1bcc120403b8d72 0x1ae637a82408d53 0xd72120c6f90481)) (q (w 0x1cec231435d8e3a 0x1bd63a084628de7 0x1592231c74308c5 0x1de430545658ec2) (w 0xee3cd803a8c17 0x182a1aec79106b9 0x1dd4360460b8f22 0x1b4e3ae86d28d83)))) (q (q (q (w 0x1bca354c7890d51 0x1e2c37046f38f12 0x1a8e3c586a28dc3 0x1b1235cc78b0d71) (w 0x1dec37146c58ef6 0x1ba63bd86e88dc7 0xa37cc77b0e65 0x1dbc12040038ede)) (q (w 0x1b263aa86c88483 0x1cd236cc7550db1 0x1d543a7471d8eaa 0x1aae3aa86aa8e67) (w 0x1c1237ac7550de9 0x11b400847058e4a 0x107620e801088db 0x4220cc4190021))) (q (q (w 0x22ec0084725905e 0x104620880108e6b 0x4220dc41b0021 0x119c008441f883e) (w 0x11ce239801088cf 0x4239dc84b0021 0x22a400847419162 0x1d3e44980108e87)) (q (w 0x423aac8c10021 0x21f4008475d918a 0x1dbe45a80108ec3 0x423bac7d10021) (w 0x21940084779915a 0x1e263d880108ef7 0x11da008c7f30021 0x2423b400f801e))))) (q (q (q (q (w 0x3600684768013 0x159223bc3351309 0x18e451c4565838a 0x1e4650883208f17) (w 0x252142c00b0509 0x169c4644095800a 0xb243d0479b8b56 0xb940e587a18596)) (q (w 0x840f647b185d6 0x22fa3e8c3031456 0x23e4004800d001e 0x46408984188fe7) (w 0xf04086830c905f 0x212e3228592821b 0xacc1d748658412 0x19fc33c85fd0cc2))) (q (q (w 0x7c21d7c6350b92 0x248a43ec23704be 0xb54181489387a2 0x153c37a48a983ba) (w 0x76c181454f8aa6 0x23542d288ec8aa7 0x20642d28814915b 0x220c2d2887e9163)) (q (w 0xe041c387ea916b 0x219c2d2886a9177 0x23ac2d288d29183 0x24364ce864a918b) (w 0x1dea484c3871212 0x163a491c1190226 0xad453549858412 0x267620784090552)))) (q (q (q (w 0x19f2508c3dd0819 0x17643444a398a76 0x297630f86550b2e 0xb4c535c02b05fd) (w 0xa0c1278a5594aa 0xc1c20784090f16 0x19f413189888f17 0x18e43c542638cfe)) (q (w 0x9a40f6478b873e 0x188c17f83010056 0xc024c4c67f0cfa 0x93a52ac2d314aa) (w 0x1a9215ac2b50552 0xb3c1864aad81fa 0x208a07ec0fd155f 0x284a558c88f07be))) (q (q (w 0x18241864ab3865a 0x2ade330867c956b 0x7b2001c0030d8d 0x65c3f746c784be) (w 0x3343554ab98f5e 0x34007874e9577 0x180c1854abd8012 0x2b060fb830e957f)) (q (w 0x2404004800d0eb9 0x21403880b89587 0x2a2e0348a8a958b 0x2ab2563c32d0649) (w 0x19b447d4aad820a 0x1c8a564c5af0b6a 0x2b2e1ad83d50482 0x122c566c0290861)))))) (q (q (q (q (q (w 0x18fc07a817f09c6 0x2b462da866a959f 0x1a22569c65b0cdd 0xd5256ac27704f2) (w 0x2b5e17e830505a2 0x9dc13a8abf15a9 0x1bfe35486fe957f 0x12ce25986f30e89)) (q (w 0x1d16168832d0601 0xc4252fc3e514bd 0x2b4213ac27704ea 0x9543384ad18b5e) (w 0x2b661bb8ad284ab 0x1d12001c00301b9 0x1e1a06ec639073e 0x1a9438147458daa))) (q (q (w 0x18e41cf8a128e07 0x1a4c43c4adb865a 0x17441ed4add911a 0xc14311867c95bf) (w 0x2b8e34988a495c3 0x18e45704ae5920e 0x2b9e1de83f295c3 0x1062563c2d1158d)) (q (w 0x18c09a4ae9805a 0xddc1dd83f295d7 0x2bb62e881ec8777 0x24007800d0e81) (w 0x95612b825495df 0x552578c0f70ea9 0x227c55e4af38332 0x2bd616087be957b)))) (q (q (q (w 0xc3a57bc65d0d11 0x12ec05a41018202 0x176450e4af98132 0x1bd43b485c6943b) (w 0x1dce3b985dc8ed3 0x17f2194c3290265 0x2b9a56fc40b15be 0xa7437d4ae786ee)) (q (w 0x8342c74afb8532 0xf7c2034afd8bc2 0x1c8c1eb4aff865a 0x2c061c388008e47) (w 0xfca581c72f07e5 0x2342582ca330e56 0x2c264748b078b52 0x1a0251aca350269))) (q (q (w 0x24541884b0b8cc2 0x2c3632f87f2922b 0x2c3e16081a30815 0xb0426381a315bd) (w 0xa341274adf8d26 0x187c33085930b1a 0x2c4633f867d0ba2 0x2c2589c5ed0cf5)) (q (w 0x26425d853f032e 0x26ec4ef4b1588de 0x2c5e330867a9377 0x2ba258cc5e10b29) (w 0x242184b1b801a 0x2c7e2d488d4963b 0x225249dc93b07e5 0x2b0a590c8990b52))))) (q (q (q (q (w 0x4aa561c901001e 0x12bc2ae412b8da6 0xadc155824e9647 0x3d407b8010964b) (w 0x1c9c489830c964f 0x2cae1f986031653 0x84a593c0e5164d 0x2cb62c9858d051a)) (q (w 0x1992535ca6b0601 0xf9453245058a0a 0x3d41d3830094cb 0x2aac3148304965f) (w 0x29ac57682fe9663 0x2bb630b861d0cf6 0x220a599c5a51099 0x10c259ac851065e))) (q (q (w 0x1bfc1514b378912 0x2ce602882348dff 0x2cee1df81fb0615 0x2ab459ec1fd061d) (w 0x2cfe37d86f70d56 0x2e404980850e9d 0x2ccc4284b41816e 0x2d0e2cc88529667)) (q (w 0xc8a5a2c29f07ed 0x169444a4b478402 0x283c2c74b499132 0x2d2e1c0866c941f) (w 0x171a5a6c94f0f09 0x15cc2714b4f8ece 0x2dc00e809096a3 0x18e4183401d816a)))) (q (q (q (w 0xc1e34886788123 0x28425a9c5c90cf1 0x298c1c98aa1164a 0x2a163228a8494c7) (w 0x15e25aac49d088d 0x10453d4b578b7e 0x2d662e585fc94f7 0x214a5adc69314c5)) (q (w 0x15ea5aec84d0b3e 0x246c3384b5f9502 0x2d8626884e29237 0x2d8e2e681e30aed) (w 0x163a5b2c6410ca5 0x15da055c58d0156 0x159c3534b678ace 0x2a4e1488a9296d3))) (q (q (w 0x2dae08d811d0e75 0x27225b6c21114a1 0x275e168864313ae 0x2aa5b7c68b0ca5) (w 0x2dba5b8c6410ace 0x2dce31785c9125a 0x9561c2825507ed 0x24de32b89370d11)) (q (w 0x2dd60e081c30615 0x192a5bbc10909d1 0x104c5bb8a6994d2 0xcfc4b44b79882a) (w 0x2dee489877c92d3 0x2dfe1868b7d8c96 0x159c3154b81858e 0x2e1606a812e9707))))))) (q (q (q (q (q (q (w 0x22aa5c3c5451185 0xa4c0c84b898a8a 0x2e363be864a9717 0x229a5c7c4ef1155) (w 0x266c3254b9189d6 0x1a4426485609337 0x13bc5bc87ce9727 0x29a4274487b90f6)) (q (w 0x2e5621f858c94d3 0xfca5cbc09d0321 0x1e1c3254b998702 0x2e7631e88a89737) (w 0x7a25cfc7850c95 0xe9433f4ba184d2 0x2e9634d85609747 0xbf25d3c3a50cf9))) (q (q (w 0x1a025d4c1dd067e 0x2d4a5d5c6370a76 0x1dfc3254b538c76 0x2ebe2b389bc975b) (w 0xc025d8c4270af1 0x1dc09d4bb38686 0x2ca41f9419d833a 0xad615a840a976b)) (q (w 0x15da5dbc5c90aed 0x17c0994bb985ea 0x2ece3198bb29777 0xb925dec4270ae9) (w 0xd2411c4bbf858e 0x180c5bf4bc180d6 0x2f0e2cf88b296ff 0x229a5e2c3db0809)))) (q (q (q (w 0xe1c1f94bc78b3e 0x2e7e3698b9e9793 0x14bc2b04bcb8266 0x2f3e15e85fc979b) (w 0x2c5a486c90d07ed 0x12411b4b178b92 0x2f4e2b3857a97a3 0xc3253bc63514ed)) (q (w 0x2f5e1638bd58786 0x13b445e4bd98212 0xe04171487b90f6 0x2f76270830297b7) (w 0x2f7e26080890171 0x2f8631983430ca5 0x2f8e2f184b50bf5 0x17f45f2c49f0be9))) (q (q (w 0x2fa6163892697cf 0x1bfe45b882d0dfd 0x17d25f5c5670ae9 0x2e1c4554bed8bc6) (w 0x2dba43dc87b17df 0xb641934bf18c5e 0x15ec5d0857497e7 0xfca5fac6130c4a)) (q (w 0x82411b4bf786fe 0x230c2a28b8e97f3 0x2fee348896e971f 0xc9a5b7c62d16dd) (w 0x3bc5474bfd8412 0x2ffe07780dc951f 0x3006168863d0605 0x18f40ee80e10605))))) (q (q (q (q (w 0x301613381e89807 0x301e43d82091785 0x6440cd89290fe1 0x164c2508447008e) (w 0x189c2cf88b30b1e 0x1f3c43d832b058a 0x1fc64538c07171e 0x24a643d86451785)) (q (w 0x159c5e1c5cd0aed 0x93c0ec8bc71166 0x24a43f883e507c6 0x13ac45385ab1092) (w 0x22e431d8b871156 0x3ec3c386b710f6 0x244427481031022 0x104c20a864b0efa))) (q (q (w 0x2fba3f8cb8f0f9e 0x1694494c8a709d6 0x24a23f8c7f1115e 0x2e444554b878b3e) (w 0x2e4642485450b56 0x218c1688327065e 0x2e1c45986450fe2 0x2e423f8c0fb10f6)) (q (w 0x22cc43d87f10412 0x104c53488c3170e 0xcbc18047f1882a 0xcbc0ee8c0094d3) (w 0xc841ef8810970f 0x13a460380fb0206 0x1f3c20a84131222 0x105643d8335171e)))) (q (q (q (w 0x1df25c8c4e10af5 0x16ac424864b082a 0x105649487f11122 0x1fc60ee82d305fd) (w 0x17d2494c2a512cd 0x19fc4e985e1054e 0x814153823892cf 0x2fbe3228322978f)) (q (w 0x118a600c4470b21 0x7a2603c47f09fe 0x1a9c1328c09805a 0x25bc33c861f0aee) (w 0x2192605c68b0b92 0x1a4c33f4c0d8ace 0x274c5854c0f874a 0x3c3ba4b0b849e))) (q (q (w 0x30463ee8009001a 0x304e26980e50d5d 0x93a3c1c0bf0f05 0x1ab46034c1586be) (w 0x19bc172866d0036 0x1e841724c1785c6 0x43c56081d28f43 0x1bec37b86ab0dc6)) (q (w 0xb8c12d86709833 0x306e48c898f0716 0x2444187803909d1 0x43c3c3877d0e36) (w 0x307e2a28840983b 0x2f6a610c4ed1065 0x20925edc1bf0386 0x13cc4184c238446)))))) (q (q (q (q (q (w 0x20945c38834984b 0x1c92613c5a10b32 0x2c140974c2981ca 0x2d1e1ee8b46960b) (w 0x2ce05b816b0165 0x1a5c0b5cc1f1065 0x190c3198c2b8ca6 0x13d43e24c2d8666)) (q (w 0x18fc07b8552985f 0x46408987248aa7 0x20f40778c269863 0x309e3228837185a) (w 0xcbc16885531861 0x8ec1308c149863 0x20ec0ed807305fa 0xcbc1688a8e9867))) (q (q (w 0xfa430980c8986b 0x75412783d906ce 0x20ec6198725186a 0xc9c1038759152a) (w 0xcbc61382d11862 0x38407687248c27 0x30c419382070c26 0x184e19782d1184e)) (q (w 0x1c923acc7450269 0x81c0728a958aa6 0x309e19782d1064e 0x30c60ed801f046d) (w 0x30ce40385551081 0xc746188725023a 0x2a5218ec0bf065e 0x2fc18e83230092)))) (q (q (q (w 0xc7619782d1184e 0x77454ac5991069 0x1c9401f8237184f 0xcbc05f831f1862) (w 0x20f418e8645106e 0x309c41e431f985a 0xc743228837185a 0x1d2c1ee89949863)) (q (w 0xb4441d8c3105fe 0xc7c18e860d065e 0xa5c028823a863f 0x1cbc36a83f7026a) (w 0x1f14065864b0f0e 0x20f418f882b0c26 0x183417f8371185a 0x309c19782d1063a))) (q (q (w 0x20f418e8645106e 0x1694418431d985a 0x277c28c883309d6 0x27141d3883f0fce) (w 0xc7e1b889191076 0xc8408d811d0e49 0x76c18f820107ca 0x1dfc31f83010606)) (q (w 0x20d419782d10c96 0x30b441e831d170e 0x154a18ecc331082 0x17da18fc32f05a2) (w 0x83452c46138986 0x15d42878a1e94b3 0x15142758832943f 0x151c4034c279082))))) (q (q (q (q (w 0x30ce32b88409863 0x20942d58c271061 0xc76616883d063a 0x2d9a613c05d0269) (w 0x30d60ee8c2d8b92 0x16942cf8835106e 0x16ac4124c378c72 0x13ac4188c371873)) (q (w 0x30dc276883c986f 0x30ee084830e986f 0xc3a61ec19f0811 0x192c41e4c3f96fa) (w 0x310e143891c9883 0x30dc622c5451065 0x1c543444c379082 0x30ea623c3c30e2b))) (q (q (w 0x5aa624c1c30382 0x14642ae4c4b89da 0x6543d387e70962 0x1aba626c13b033a) (w 0x1c943f384d30282 0x1574039806b0a32 0x6743d384b1189a 0x3ec3c2894f068a)) (q (w 0x192c3c3871b061e 0x312c41e8c37107e 0x70c0e0831d1052 0x31243e280ef1872) (w 0x1e1c38d8a31100e 0x312c41e81c10c96 0x1f120cec31d1052 0x1e1c38d8c4909e6)))) (q (q (q (w 0x312c41e864b0f4f 0x674418831d1052 0x30de2778832833b 0x312c620419d833a) (w 0x1f145be8c48989b 0x20a4625883d033a 0x169441a419d863a 0x1d2c3f8824e96fb)) (q (w 0x8cc2bb82050b9a 0x18f42b3833f03ba 0x16ac41a8825057a 0x312c41e883b0b4a) (w 0x2c62627c19d1056 0x1e9c4144b19840a 0x31346278831063a 0x164424e8c00863b))) (q (q (w 0x2f160cf8bc48f4f 0xcfc31e838f0fe1 0x2a0453e87248fe3 0x8ec020863d1152) (w 0x20ec3f889290466 0x7740ce882b067e 0x22a400f8c289153 0x24a411d82330082)) (q (w 0x20ec19f81dd0fe2 0x209200fc19d1056 0x312c41e801f0b42 0x20dc54a831d106e) (w 0x7e625883d063a 0x3ac174838d0fcd 0x209c0df81c30196 0x1284223419d803e))))))))) (q (q (q (q (q (q (q (q (w 0x4ea18ec58f05d3 0x1c92454c11900d6 0x4ec193807305b2 0x29f632282091152) (w 0x112453e81171861 0x2df253ec8a90896 0x29f42cf8837181a 0x30fa53ec4ef1066)) (q (w 0x308a54ac1c30382 0xedc2028297057a 0x1e1c38d86f116ea 0x3ec09d80510c96) (w 0x70427a883d152a 0x1bc641581ab037e 0xd341a48c391079 0x2092378c82b0de2))) (q (q (w 0xcdc0d585ab14fa 0x13d441e4a7d9056 0x1f9c378882914fa 0x2f6c1718371071a) (w 0x263c0df819d184a 0x6760e1801f104e 0x194a378c1991861 0x29f632186310d32)) (q (w 0x2a5600f8bdb104d 0x263c54a8a7d1055 0x219422b89ae94fb 0x169c41b88250412) (w 0x184431d88350b32 0x116c4d74b7589c6 0x169c41b88250412 0x2dd421388350b32)))) (q (q (q (w 0x2dd4297816a96eb 0x20ac0e2860b099a 0x3543f380cb152a 0x6fc0e1898f05ce) (w 0x20f4418801f104e 0x5ae0ce87c514fa 0x2df631d842709c5 0x8e42ef8a7b088d)) (q (w 0x82460682bd0b1e 0x20dc41a88250ace 0x112c2cf85a50b56 0x308e18e88649803) (w 0x2a544158c0102d5 0x5ae4c78a7d107a 0x20d45ba8427143d 0x20dc2cf88310b32))) (q (q (w 0x5ac30686190c8a 0x29f441e82e70196 0x182c2668919037e 0x70c0e2801f104e) (w 0x5ae4c78a951056 0x109c5be8567143d 0x20c441b88350c76 0x32c2d585a10b4e)) (q (w 0xce41738825107a 0x24640df816b066a 0x7c413860b099a 0x2a5441581c3038a) (w 0x1bc4207416b931e 0x30841a58699057a 0x27c441246f19882 0x13c462046f18de2))))) (q (q (q (q (w 0x1b4c3be86f11062 0xdc438c89130fce 0xb9c171830f01aa 0x20ac0b588290212) (w 0x7040ce87c5152a 0x7c41381bf0386 0x75c11d416b931e 0x5ae619816a833b)) (q (w 0x1bca378c3391881 0x16a42e387670aa2 0x20b411e84f11062 0x19b4280847f1072) (w 0x210432b89df0eee 0x1c1c1c081c50386 0x20f45ed86b70f2e 0x209c0b5877f0c96))) (q (q (w 0x20f419e8825003e 0x1dfc378882b0c96 0x30ec414423d82d6 0x1c4c0e181c1047a) (w 0x13d462041c182d6 0x5ac0e087c50efe 0x8f60b58bac8383 0x20a432186311855)) (q (w 0x7040b587131892 0x20f4617823d107a 0x25f4173416b847a 0x209c0df81c30c96) (w 0x14ec3f341c1803e 0x8f61b8837f0cfa 0x138a378c4dd16d1 0xd2461e482d8c42)))) (q (q (q (w 0x7c11e8826906b 0x25fc171423d8c6e 0x1f1460f8c369073 0x1954348823c8f8b) (w 0x192c3c386b705c6 0x70c0df801f104e 0x20942228c0c847b 0x167c031800d106e)) (q (w 0x122c41884310e4a 0x138c09984eb0052 0x8f43bb84cd09ca 0x1df431b81c51076) (w 0x1c6c62488290daa 0x5e40a2814102fe 0x5ac41f853b0336 0x1adc17183710196))) (q (q (w 0x70c0df864b0f0e 0x209c0e080d50fce 0x20f42aa8807003e 0x151441987c51896) (w 0x138c15a890e838b 0x20a4310826f07be 0x312433e867f0286 0x1c6c1d2817f02f2)) (q (w 0x32c06a87870fce 0x18dc41d81c10c96 0x20f43e2801f104e 0x20fc29686951896) (w 0x20920e0c1a702d6 0x20a42d58a63066a 0x20ec38389131892 0x20f43e2816b107e)))))) (q (q (q (q (q (w 0x2b34271423d9896 0x25bc29e817f0c42 0x3541b887e70cfa 0x8f417382e30196) (w 0x6fc0e184eb1062 0x1f1400f88270c6e 0x5ac41f852d0d2a 0x3545228b8482d7)) (q (w 0x40c0b581b30fce 0x6fc0e181c1100e 0x31143e2801f104e 0x296200fc1c51056) (w 0xb5c536416b8c8a 0x7e00f8840837f 0x17d42fe849f0bcd 0x70e210856e8383))) (q (q (w 0x7162e784bf0bf9 0x18aa11ec3a50a79 0x254c06381450cca 0xad65c787ce818f) (w 0x275a20bc4170ac9 0x1a4c11e44218666 0x2ae32080aa847b 0xad2245c64514c9)) (q (w 0x18d458b44e596f2 0x1c963458b728acb 0x300a3e2c5af180d 0xcec45447cf868a) (w 0xa1623782848fcf 0x2cba403c32d1505 0x183457648258c7e 0x20a631c8988904f)))) (q (q (q (w 0x2972415c62f1815 0x119458a48318c2e 0x20de0cb8b409067 0x16462c886190b29) (w 0x23922cac2d50f9d 0x26023e7c5a10b4e 0x75456d483b839a 0x7c0698aba907b)) (q (w 0x2b843108b5081a7 0xeac29d867d0cfe 0x3c58d483f81ea 0x11642fd85e31083) (w 0x12240f68431045a 0x138c180824f005a 0x188c330865f04d2 0x2b8433f85bd0c42))) (q (q (w 0x14ec07a83ab130e 0x29d45ae48a98c6e 0x294c03087d292ff 0x105e20b877680c3) (w 0x194a4c3c1d105cd 0x17f24c4c643067a 0x19fa15cc5d10572 0x290c44b49d78912)) (q (w 0x13a2522c4ed143f 0x1c0a52cc4cf01fe 0x1bfe00f82a30dfe 0x843e8806b0839) (w 0x42409847038c52 0x29764738aee8fa3 0x298e2e883a90cfd 0x29960358207046d))))) (q (q (q (q (w 0x157253ec5a710b9 0x80c11c4a83969a 0x7543ae824f00d6 0xb541a0890103b6) (w 0x3bc17e4a9585a6 0x13a254ac341152a 0x11542714abb886a 0xb3c187497592ea)) (q (w 0x152c40a4acd8216 0x100411d4ae191aa 0x76c17e80730803 0x8ea576c34101de) (w 0x100e0ed89a90806 0x8c21fcc3f90475 0x16e43a58929051a 0xbf41fc84029353))) (q (q (w 0x3bc0398aed03b6 0x14fc27143f98682 0x119c23984190807 0x18a416a8bd115db) (w 0xe741cf863f0606 0x2c5621884e295df 0x2c5e2a385451045 0x2c6e02482bd1781)) (q (w 0x2392597c5191235 0x16942cf8955040a 0x2b861c7823915c2 0x2d0640f854b1209) (w 0x2bb408882bd15c2 0xe741cf863f1636 0x13cc27a813715de 0x2b86077834107f2)))) (q (q (q (w 0x2b842698b1b0839 0x167c4774ae187f2 0x165c49488cf11f2 0x2bb4024804b0462) (w 0x2a0430e86291352 0x2b842ca81dd0606 0xd04077863f026e 0xe7c27a84f307f2)) (q (w 0x4ea4d4c39d071e 0x1006576806b0802 0x16540ee83030c52 0xfe41a080ef0c7e) (w 0x2b864d4839d073e 0xc0c31482d50801 0xfe41a080ef0c7e 0x23e2200c39d073e))) (q (q (w 0x13cc47388cf0b4a 0x23ca58dc4f515df 0x80c5e04b4d8b3e 0x2bb25aec41d16a3) (w 0xe7c31f8b5d16a2 0x2c6c494874b073a 0x3bc570838f07f2 0x11a42838b1496a3)) (q (w 0x5462698c1302a2 0x18fc09d819f16a2 0x13cc1fc834101de 0x2b844d4839d071e) (w 0x54631f8150962b 0x3bc31f870315d9 0x100e21884028e07 0x120c576cb8b0bed))))))) (q (q (q (q (q (q (w 0x14643de4483891a 0x1204576448d8f46 0x100c24184e30912 0x304c0a8814d07b6) (w 0x4e4035870309a6 0x2c6c3a58929162a 0xe744d48ae10802 0x18fc1cd839f071e)) (q (w 0x13cc1fc834101de 0x10045d48aee8803 0x22c2201c4f501de 0x13cc5a08a950a96) (w 0x18fc07783011752 0x2f141a082bd09ea 0xbf40ea82bd0806 0x10061a0840101de))) (q (q (w 0x2ea4201c5a511ad 0x237c27988c701de 0x542241c4f50802 0x4dc03587790b2a) (w 0x8e209bc4f301de 0x167c46c41518682 0xfe409b8151040a 0x1d2c1ce84f3118e)) (q (w 0x120c46e838f1252 0x4de27a840111be 0x1ac3bc85950805 0x13d446f84f3118e) (w 0x1de20a8c3f90802 0x4ec241c1150222 0x100409b819f02a2 0x4de1fc834101de)))) (q (q (q (w 0x1854306833b17f9 0x12fc299856082a3 0xf7c19a832087f3 0x12261688a688803) (w 0xfc22cac9b30c95 0x1c0e1e182c71652 0x5e4147826b1829 0xa3e0c6896b02ee)) (q (w 0x10f23decb7f0d11 0x15443ad47378e6e 0x138a4d4c01f0a9a 0x4ca4d9c6110c4a) (w 0x7c3d84a698206 0x1a7e00f869e8f63 0x1ab2351c01f0d45 0x7c35246ad803e))) (q (q (w 0x1aae00f86aa8d4b 0x1bf237dc01f0df5 0x7c37b46fd803e 0x1aa600f86a88def) (w 0x90235cc01f0d71 0x7c3ad4241803e 0x2a5600f8afa8eb7 0x2b2a001c01f0005)) (q (w 0x7c5564acb803e 0x2b8600f8b3e955b 0x305a3d0c01f0f41 0x7c60c4aed803e) (w 0x2bbe3208884803f 0x7fa57dc68b1311 0xc9a58ac6ab0dd6 0x159c4c24b1b923a))))) (q (q (q (q (w 0x2c0e581879e9653 0x1af6032869f0d79 0x2cfe0e986ab0dc9 0x23d257dc62d15f5) (w 0x343bc4b418c82 0x2d4646e800f0012 0x2a525aec6ad08c5 0x2dce1f983f70772)) (q (w 0x176c1e7871513a1 0x121c4eb471583f6 0x275e0e682e6890f 0x2dd611c80210465) (w 0x5fa4d2c6231349 0x16425bcc26f04da 0x1d3428e4b7f9436 0x6c59f46f38de6))) (q (q (w 0x21da3a6c2e305ca 0x19bc301865705ca 0x2e2e1978a12967f 0x2e3e2a185410e7d) (w 0xc84192820113b5 0x2ff24edc33d0c86 0x3dc2714ba98c8a 0x4241864bad8c7e)) (q (w 0xaf442b4bc1858e 0x2f425edc5a717a3 0x19145944bfd8b56 0x16dc31d8bbc9653) (w 0x10c2234c018b76 0x261632289849807 0x18aa603c4330b21 0x1342c644db89b6)))) (q (q (q (w 0x16ec2dc8c0b8b1e 0x1cfc37c843c982b 0x2f462d08bd0982f 0x15da60cc5a111f1) (w 0xb045014c1f8c76 0x16dc238846b0b72 0x2f465e888f89407 0x17cc22c84ed1405)) (q (w 0x16dc2dc86990d4e 0x2222501cbd10b76 0x30044674bd18646 0x280e50188e69843) (w 0x280e501859d10ad 0x239a612c6870621 0xaf45014c219842 0x163460a84469407))) (q (q (w 0x19042dd84710b72 0x2372614ca0311de 0x16e461480ab09ee 0x280e50188ef0b76) (w 0x19aa39bc6ad0e6d 0x2eac3ff4c298cae 0x2ff447c47ff91fa 0x2f6c52e4bfd9406)) (q (w 0x23e45fe88cf1802 0x11ac23884751406 0xc3c3048b7688d7 0x15dc604857488eb) (w 0x182e267860a9407 0x17ca073c0e70275 0x2ac46e86970992 0x2f6e2dd85b70b72)))))) (q (q (q (q (q (w 0x27525fec5ab119d 0x239a615c04b008e 0x215c5fe8c010b4e 0x91c1618bdb11f2) (w 0x2a3a123c46b0496 0x2a9a161c2d10662 0x2f6e4448a8f8786 0x92c47389550aed)) (q (w 0x9362dd85b7049a 0x25562dd85b91309 0x2ac47c890117b6 0x237414b85bb0b72) (w 0x2616123846b113e 0x4245edcab516ed 0x1df448887870e36 0xa5c547890097fb))) (q (q (w 0x2402547c46b113e 0xdfc3ff4c018786 0xdc42db85bd0702 0x163427b84468fff) (w 0x2a3c47c8641182a 0x26142dd84710b72 0x11c44aa888888e3 0x45c1904247848e)) (q (w 0x11ac4fb889e88e3 0x23bc2cc824c89ef 0x13da4c2c60d048e 0x11ac44f872f0ffe) (w 0x192c4c288710f0e 0xb141638bd089ef 0x307c0e3822d05c6 0x16dc3ff83f1076e)))) (q (q (q (w 0x1cbc27b82970b76 0x227c32587870d6e 0x166447744f788d6 0x13de27b88e7048e) (w 0x9323ffc2d10645 0x1664126c8e70c7a 0x91c47784f710e2 0x16642cf8c2089ef)) (q (w 0x13dc27688f8930b 0x27de2a288dc89ef 0x2bb227bc90109ee 0x168c4674a8f8aa2) (w 0x91c2d188ee95db 0x13c427b8857119e 0x215c12388ef1832 0x3ec19544f789ee))) (q (q (w 0x1b8c37b4bd1876e 0xdc41c08a78982b 0x15da53cc5b70b7a 0x13dc2dd85b7044a) (w 0x91c4c288ee9833 0xb4426d89cc930b 0x92c2de82150c86 0x18cc11282470b76)) (q (w 0x92e27b898511f2 0x13d43ee81091441 0x23e4235889f052e 0x92c1038889130a) (w 0x136e1b880cb09ee 0x22240f9829712bd 0x11ac44f824b040e 0x136c31982ff058a))))) (q (q (q (q (w 0x23e427b822b044a 0x11ac44f8c01130a 0x13dc12582071112 0xa5c4dc890089b7) (w 0x22240f9846b113e 0xc0c162824b040e 0x18cc112822b09b6 0x8964c288f909ee)) (q (w 0x8ae4c284f511f1 0x92e4c2863111f1 0x222408487031201 0xa5c125898914f2) (w 0x11ac44f822b0fba 0x261447c822510e2 0x13c42cd88ce844b 0x3064473824711de))) (q (q (w 0x8944c288f90c9e 0x23bc2788aec844b 0x215c4c288f9048e 0x195c3364225844a) (w 0x91e4888aba8457 0x92e48084ed13ed 0xb8a235c3b708e1 0xdc41724471839a)) (q (w 0x936126885689b7 0x1d9a27bc2c905c5 0x46c10f45bb8d52 0x1c0210fc4d305b2) (w 0xa8c02d80570d46 0x1bdc0fb86a48b7b 0x196427f866a8c9f 0x3fc08386ac8ecf)))) (q (q (q (w 0x196c1bd866c8fbb 0x257e025844691cf 0x11d24c2c3350819 0x26e608480350066) (w 0xfca4e6c6b90dcd 0x27340ff49f7876e 0xf1c1de86fa939b 0x26161ef89849443)) (q (w 0x29e634a85351745 0x5fa576c1f30621 0x13242fc4c018052 0x16ac2d2824c9833) (w 0x184a126c24b11f2 0x237411285b70b72 0x233a126c24d119e 0x16e42d586138c26))) (q (q (w 0x92c47c82250b6e 0x167c30948cf91ba 0x23e411285b70b72 0x2a3a309c8dd0496) (w 0x277418680370216 0x1dfc38d86b71232 0x195c1c0864b0f0e 0xf0c2fa869111fa)) (q (w 0x22e42db85ad0b72 0x222416388dd044a 0x215c30988ef12aa 0x23e41268871119e) (w 0x16e4533424b8496 0x89646e82250b6e 0x2404112824b113d 0x1b1406d42258a8a)))))))) (q (q (q (q (q (q (q (w 0x1cc073424b8dee 0x93628a8b2281cf 0x1a922d6c54108c5 0xee437b45b7821e) (w 0x1a7c36180da8b73 0x215e0f882348c27 0x4c2112c2251201 0x13a2438c055020e)) (q (w 0x22263ee86ad0876 0x19b244fc5030eed 0x17842c848b98b86 0xedc49b48cf841a) (w 0x23be38f83d491bb 0x205a32dc65b0cd9 0xc4247cc1990366 0xf0c3de88fd8b0a))) (q (q (w 0x1a8c39b87530aae 0x73c17545578932 0xe1445c475386fa 0x24061bb865a9173) (w 0x93a4aac2110b25 0x89419283d907ba 0x16d42d9877694cf 0x7241be82ea8b67)) (q (w 0xb1c0e4857e8eef 0x2a3e160840a8aff 0x13a2bfc1cd0afd 0xe9443c4b238126) (w 0x17242bc4c1f8fda 0x13de1bd84f69843 0xbf2617c6030cd5 0x6843f24c318682)))) (q (q (q (w 0x1a4434988968343 0x30160138c049867 0x30de0e4838905d5 0xc340fc8685082d) (w 0x1a444344417861e 0x30e630f85748d0b 0x2aba61dc6911101 0x17540f44aaf8216)) (q (w 0x30fe0fc843c987b 0x252127c225049d 0x8941ed4095844a 0x1e46112879087b7) (w 0x12124fec22513f9 0x8944e94485844a 0xe9e11283a693a7 0xe423a5c2250e95))) (q (q (w 0x89452d4391844a 0x201e112880694b7 0x291a4c6c2251319 0x8940924a47844a) (w 0x2a861128aa0824b 0xfa24e2c2251389 0x89400443e9844a 0x1e2e112878a8013)) (q (w 0x98a4cec2251339 0x8940064263844a 0x3e112800e801b 0x2c4256fc22515bd) (w 0x89458e4b11844a 0x20961128824963b 0x2d6a592c2251649 0x8944f04b5b844a))))) (q (q (q (q (w 0x24a6112892893c3 0x2c2a4b3c22512cd 0x8941474b0b844a 0x2f161128bc4851f) (w 0x276a420c2251081 0x8945bf49db844a 0x8961128a1a96ff 0x4ea50dcad111f5)) (q (w 0x1f8c4478b17022e 0x1f540d387c29883 0x243bd4c45927e 0x312e08e83209893) (w 0x297a626c3bf0df5 0x297e10682ad0bc2 0x1d52627cb930f59 0x343b74c51801e))) (q (q (w 0x1e8a629c009001e 0x1e8e55c81a30332 0x13a255cc2bd1309 0x18f45af4c558866) (w 0x69c3f24b5f83ba 0x1d2a47cc8f90fee 0x346244c578402 0x7645e14c49801e)) (q (w 0x7642e6857898b3 0xf6c494840498b7 0x317e1c9892898bb 0x3186004800f0e75) (w 0x256a631c9290819 0xe7c4b4495b833e 0x10241ec892898cb 0x24a45084c67881e)))) (q (q (q (w 0x284663383931542 0x19c24b2c60d12c9 0x180c1714c698702 0x240068c5098d7) (w 0xdcc1be86fa98a3 0x31be1c387e898db 0x13a2638cc6b0cdd 0x31d60878c73886e)) (q (w 0x6864cc81a10fed 0x2f4a4ccc2bf0471 0x2ba63bc63d03ba 0x14c09940af812e) (w 0x260e08c898280a7 0x31e615382b3049d 0x21c63dc143049d 0x31f64e9817f02f2))) (q (q (w 0x31fe0cd81b3101d 0x2e2a640c1a71019 0x93a5c5c63d03ba 0x2612641c3e507c6) (w 0x99433f498598be 0xa3e0a0828e98bf 0x3182642c2d91751 0xf641274c61801a)) (q (w 0x32261688ba8990f 0x322e5d4862710c9 0x2abc646c27b03fd 0x8245f74c8f959a) (w 0x31760a18c5c9923 0x5e2649c6270645 0xaec0474c9598ba 0x32540ba8405091e)))))) (q (q (q (q (q (w 0x220215dcc5d07b6 0x1a54632448f9902 0x31961038c4a98bb 0x26ba4c2c98518cd) (w 0x29844bd4c6780da 0x8e2530c639073e 0x69c4c24c8198f2 0x45409d49858d2a)) (q (w 0x4441474c9780d6 0x326615783da851f 0x49241ac835081e 0x326e1d183931252) (w 0x321a64ec207135d 0x4743bc4c8787ba 0xf944ca4c9f8236 0x271414182309943))) (q (q (w 0x32962f585909947 0x2ea422b82d71901 0xb8a640c2091916 0x12dc2b04ca784b6) (w 0x1a6c4f04ca98d22 0x320c503824e93c3 0x1a6c34888a2940f 0x2b5656a83f09957)) (q (w 0x2d4c2e486351871 0x2dd40f882329873 0x264e4c98c8a995b 0x22fa657cb250815) (w 0x164a658c11d0236 0x299c1f4431d863a 0x1d2a659c2d11456 0xbec6514cb5968e)))) (q (q (q (w 0xc044e289f89947 0x32e66438994996f 0x1f9a65ac2d11969 0x300c11c47e7832a) (w 0x93c1598c811977 0x247443282910942 0xc9c16b86270642 0x7645174cbd8c86)) (q (w 0x44408a88be997f 0x3c44bb82ba9983 0x17842c740f1873a 0x330e084812e92ef) (w 0x2d4a662c041117d 0xe9c17e4cc78d22 0x1a945c740e981d2 0x1a242ec858e9993))) (q (q (w 0x3336139824e9997 0x333e5e384571631 0xbf416981d5049d 0x9942074cd18602) (w 0x7c2669c1a7024a 0x170c4d44cd5800a 0x148c299800e99af 0x21f643e82388a67)) (q (w 0x23c266cc27d0d11 0x10942bc4cdb8b22 0x8944bb4cdd8b96 0x187c3308cdf849e) (w 0x128463c8cba99c3 0x2ea464582d7123a 0xf1c56a4c8b8412 0x41c02b813095ab))))) (q (q (q (q (w 0x338e2ec85909977 0x15e265ec2091979 0xc72672c1df0856 0x320c4ed4ce78412) (w 0x183430c857a99d3 0x454088875c99d7 0x15744a883f6822b 0x33b6514812e92a3)) (q (w 0xc3c565c27b1595 0x16ec2e34cef9782 0x33c625b87f28b77 0xcaa679c4a11805) (w 0x190c6734cf587ca 0x33de51a83f299cf 0x5da67cc62f1311 0x75c6414cfb828a))) (q (q (w 0x33fe317865299fb 0x8e218ec6410639 0x3406104886508ae 0x10e621d843916b9) (w 0x2da21dc43319c5 0x30540e94b5d8132 0x165e2238596982b 0x318a626c3b91899)) (q (w 0x20d41d1839307b6 0x187c5db4835833e 0x98a631c635198e 0x31e45f64ce3854a) (w 0x2f9a1ccc39913a6 0x17241cc856518f2 0xb5c4bb824e8733 0x1914641832b0c4e)))) (q (q (q (w 0x12dc25f884097cf 0x318c1d78c390cbe 0x5c17543af998e 0x34162a289049a07) (w 0x278a683c5551209 0x321c20349e3876e 0x342619a82bd0ba2 0x2c4265ec33d1979)) (q (w 0x4ba685cb1913a6 0x71c2bd4d0d8206 0x326664c84089a1f 0x103a688c19913fa) (w 0x32660d38c9b1932 0x98a2bfc1cb0afd 0x12944ea4c9b8506 0xba459645e58bca))) (q (q (w 0x27561ed840a85d3 0x294621981f314a1 0x209a596c37105d5 0x209e3478343073e) (w 0xbaa689cc370f61 0x177c2c84d158d6e 0x5fc0c1817c9a2f 0x346651481308307)) (q (w 0x19ec20385d107b5 0x34760d388089a37 0x15ea68fc5df0bf5 0x30f631a8575187a) (w 0x15ea690c5a911d1 0x17f2215c42b03ce 0x2c942128841096a 0x348e2bb85750cbe))))))) (q (q (q (q (q (q (w 0x213c692c5a711ad 0x2ede31a8bb69a4f 0x2fba694c5c903e1 0x24a411c4d2b85ae) (w 0x159430f8d229a5b 0x348e2e4863514ee 0x210a53eca7d11d9 0x30d2697c86b0b4e)) (q (w 0x169c4764c358c7a 0x261619a89849a63 0x32ba41ec83d190d 0xfc03f4caf87b6) (w 0x343a14d3396ea 0x102a69ac00f0012 0x40c2474ce399c6 0xcd4203448f8212))) (q (q (w 0x34e668a87869a6f 0x32b619a82011959 0x202a69dca2905d5 0x9cc6894d3d930a) (w 0x34fe2b28b249a27 0x17d432f85df1579 0x99412f848714ee 0x159c2bb8a030aea)) (q (w 0x226444d86350b92 0x29de10b85a70b42 0x174a21fc43f1a2d 0x12d468f45d3884a) (w 0x345e2e785fc957b 0x198405585e1049d 0x2b0a68fc5d10c3e 0x17441274d418bbe)))) (q (q (q (w 0x198457e867f1a87 0x17d26a2c67d0c3e 0x292a6a3c5d104c2 0x47422342ad855a) (w 0x834654859117ce 0x2c6a525c9d30336 0x177c5ca4b1b8c8a 0xa0614085f4972b)) (q (w 0xa020dfc1bf049d 0x97c2fe4281851a 0x15da6a4ca030aee 0x1a026a5ca0304be) (w 0x10ea294c65f0a52 0x3504055443b83e6 0x198457e824e9a9b 0x17845254d4f8c3e))) (q (q (w 0x5d2525c9d3075a 0x320c3c84d5184de 0x35563558c6c9aa7 0x1a042ea8c83037d) (w 0x19e430f8a02837f 0x356602a81329aaf 0x28ba67ac20d19e9 0xb8a517c5d518be)) (q (w 0x191467a4c5f8392 0x26c149859699eb 0xcec4c14d5b813a 0x32261978c889307) (w 0x20fa532c33b14c9 0x1a440e2483f8c7a 0x10ae31e842a838b 0x1cda57ec64515f9))))) (q (q (q (q (w 0xcfc65a47378826 0x265e19f8996996b 0x20d24f0c1b313c1 0xcd450848358692) (w 0x25d631f89749423 0x3c260bc413182d 0x104c21c40f1867e 0x34263498d088873)) (q (w 0x328a145c28b1ab5 0x464742f785ee 0x32560cc8c94991f 0x6fa15dc1990575) (w 0x104c2ab41bf8c6a 0x155e41f88a88827 0x3c206fc0df051d 0x1a5464c40f18332))) (q (q (w 0x6fe4e981be851f 0x2db231ac64116dd 0x18c3e8483f94ae 0x19fc3308d429153) (w 0x32664e98b6f8cfa 0x187c3308cbf049d 0x110422f41bf837e 0x350e02f81349947)) (q (w 0x356e30b86230655 0x303464584a112bd 0x2bac42c495f9652 0x320c5448a0695d7) (w 0x35760a7836e9513 0xb9a6afc9b10d95 0xcdc5ad4d618396 0x4cc028845e866f)))) (q (q (q (w 0x358e0cd856096b7 0x4ca6b2c4b90ac1 0x24445198d679372 0x35a6393872b1226) (w 0x271463c82010471 0x35ae31c8489072e 0x20626b6c9c519a1 0x35c64048d6f8b4e)) (q (w 0x1f3e3e78b4310a1 0x213c5a1c5a111b1 0x1f1c2d087d89ae7 0x2cce3cd8b329aeb) (w 0x35de42e85a111e9 0x35e642285a71105 0xc926bdc61712ed 0x280a6bec6190c4e))) (q (q (w 0x35fe2b38b6704ca 0x3606476859911e9 0x257a6c1c95911b1 0x20be19d882f1326) (w 0x1a442e4853512cd 0x264e08e875c8a6b 0x36163258745025d 0x2f1c6b6c6391ad9)) (q (w 0x2adc1274d8780fa 0x232a55bc639138a 0x23926c4c5a50b32 0x36266c488c90b3e) (w 0x17845e38c0316fd 0x2420f4b7f8492 0x19f26c5c00d001e 0x1d326c6c61f0c22)))))) (q (q (q (q (q (w 0x24126c7c23f06e6 0x14ec6a24d9189e2 0x13c446f4d938c8a 0xfcc5e8812e9b2b) (w 0x365e2a28d9097a3 0x36566cb84eb1b29 0x2162387c5450e1d 0x13b44824b099612)) (q (w 0x231a6ccc8e31b2f 0x36764688d9b89da 0x213c6cfc5a911ad 0x7344c78b2c9b43) (w 0x216447486cd1a8a 0x19142768aeb0a5a 0x21a2575c6371b42 0x2bae575887309da))) (q (q (w 0x32626d0ca4b1a89 0x1ed43fb853b14be 0x2bac6ce4a5f902e 0x1a2c34888de95d7) (w 0x1c3e6ca870f15d6 0x1f1c3eb85a90fa5 0x18d2387cd950e1e 0xfb4387888b069e)) (q (w 0x2bae67682e68e1f 0x1d4c17581d10f41 0x33b651083f28ea7 0x367647484ed11ad) (w 0x368e42c84ed109d 0x36962e486f11055 0x18dc4a54da78e1e 0x35fc5fd494b8ace)))) (q (q (q (w 0x237c2968da98b92 0x1c3c6d386371a0a 0x2c8e0348b228e1f 0xce444185a910fd) (w 0x18dc590868f16ca 0x2d92590c70f09e2 0x211c19c8da78d1e 0x36945904dab908a)) (q (w 0x1c3e38786371b56 0x17ea590c53b1745 0xb045508ba38bc2 0xac54e4adf95be) (w 0x14ec21389bd187a 0x1c3c6824a9d8ace 0x2c1e2758b069b57 0x216431b8da911d2))) (q (q (w 0x13ac4684dad8a5a 0x102c15482629b5f 0x36ac6d688de9b63 0x354c411470f8e1e) (w 0x149429b8d4113ce 0x143c2a2855d0952 0x243410e82ea93cf 0x87632587870d6e)) (q (w 0xdc46d5c6451a89 0x3ec4f38637043a 0x253c6868135025e 0x192c3c387850daa) (w 0x131c15c8d5293cf 0x309c09787ab01f6 0x36126d6c9e7173e 0x36b44054db38206))))) (q (q (q (q (w 0x16ac4f388671b66 0x2a9c1e3888e93cf 0x1aac1b98a9518da 0x4bc02c821d01fe) (w 0x1e1c36a8871026a 0x21ec42f88870c96 0xfb41ab84d713ce 0x2b7a4f3c70f0c92)) (q (w 0x208c46a87bf098e 0x1e1c36a8c270a8a 0x279c53b85ab0c96 0x279e26b870f1b66) (w 0xdc460f8d131541 0x3264155840a95bf 0x15144024d13874a 0xc940a9818c9b5b))) (q (q (w 0x1e1c36a812f01f6 0x210461e81ee82a7 0x29c04c82710012 0x35f40de89c7014a) (w 0x3ec322855902a6 0x2963c386d5025e 0xedc4528bf710ed 0x29c0528790814f)) (q (w 0x14ec29285451b5a 0xd5c33b86750a6e 0x1b5409780fb0e5e 0x296324864b0f0e) (w 0xfd435583731529 0x21dc47f88c307e6 0x29e1db8545114a 0x354c4e985d10d01)))) (q (q (q (w 0x21dc3558cec82a7 0xb94437886310c2 0x188c2e8868106e2 0x18dc3228325058a) (w 0x2946a980a704a2 0x21c435b872f13ce 0x3ec07f813500b2 0x192c3c386d5025e)) (q (w 0x296387864906ae 0xa645538a211045 0x1ddc355821d18da 0x203c408880b103a) (w 0x4bc02c80ff014a 0x1b5435b8871026a 0x1c3c6d9864b0f0e 0x2964f3869309ae))) (q (q (w 0x1fb40cb8a9d1af1 0x211410e837106fe 0x1eb456e81bd90be 0x1e1c36a8c27026a) (w 0x20342d5887f0c96 0x199c6d980a5108a 0x2c8a052c9e70e1e 0xcaa138c2110886)) (q (w 0x28e43e04675858a 0x321c10686748cef 0xdc41d18aa105ca 0xf7c54746758c8a) (w 0x29605289c29023 0x87240ec4eb11a9 0x14ec44b87f706fe 0x8841fa49c78a5a)))))))))) (q (q (q (q (q (w 0x19f43118325076e 0x29dc10e83710c8a 0x3ec1ab8637138e 0x1e1c36a81350e5e) (w 0x29ba110c6490c96 0x26944bc49c78ba2 0x271c1b8826d07e6 0x20244278d530a5a)) (q (w 0x3ec0818221108e 0x1e1c397864506ae 0x238a110c6490c96 0x2a541fa49798d22) (w 0x87435583731442 0x30cc46d88ab0eee 0x1e1c35b872f0d22 0x3fc02c89790c96))) (q (q (w 0x1e1c36a8135020e 0x213a10ec2210c96 0x294110821d0d22 0x13ac433421d8e1e) (w 0x210c43485ab0443 0x87638780a5043a 0x17443f81bd0f59 0x211440688790b56)) (q (w 0x4d40978103043a 0x1c3c32587870daa 0x18a424589d2837b 0x21407984e302fe) (w 0x231c64f853b0852 0x18dc40b87b50fee 0x214079817e843b 0x13a424c87368c53)))) (q (q (q (w 0x6423bbc6090596 0x18a43bc49a58132 0x1a4c40846298b12 0x1b5409a805d0f6a) (w 0x1adc07d8675109e 0x205c434864b0f0e 0x8346ad48118206 0x98e205867d04c6)) (q (w 0x1c3c05288110379 0x7345d788d69023 0x1ddc46382e7038e 0x1604098806300b2) (w 0x27ec09a49c790e2 0x40c40888170346 0x1b544278869138e 0x1df448887870d6e))) (q (q (w 0x1c3c05281bd0c96 0x271e33a82629023 0x93c53785d51add 0xf7c1ee83d91542) (w 0x18dc07d8103138e 0x36c24f3c6950a5a 0x27ee34a852d0c6e 0x321a51cc4eb00c1)) (q (w 0x13ac4fd88c90baa 0x7341b88a6f1472 0x1643bb82e705ca 0x16044f3813100c6) (w 0xa2a3bbc8710d2a 0x33d4313819109d6 0x202c1ef82631542 0x18dc32280fb0206))))) (q (q (q (q (w 0x882131c6950a5a 0x1ddc131813100c6 0x271c1ef880884c7 0x210c09780fb0206) (w 0x1e1c35b86d504c6 0x18dc325877d1222 0x1e92131c6950a5a 0x4bc081880900ba)) (q (w 0x98c0d381b9026a 0x192c3c386d51022 0x2b7a131c1bd0e1e 0x1dde443887b07da) (w 0x1e962048c9b081d 0x1ddc3d2848f025d 0x21c431b852d0d2a 0x211442f83531102))) (q (q (w 0x1b5435b81bd04c6 0x1c3c324864b0f0e 0x36a43eb41bd814a 0x36aa131c2eb039a) (w 0x98a3bbc52d0c6e 0x1e1c35b852d0c6e 0x1c3c05287d50c96 0x98e0de87c70f92)) (q (w 0x98c1b886910eed 0x6f405287d50f96 0x6f63338a24814b 0x98e673804b10c9) (w 0x8cc5ba826903e1 0x90612087228e1f 0x1c8e0528afb1a09 0x237a3bbc283049d)))) (q (q (w 0x1c8e052872315f6 0x2202408cd1f0cf9 0x1c8e39189c79482 0x26aa346c68d1311) (w 0x130e1048be70986 0x19e40e284b71619 0x2f9c13682b31356 0x1a3410486451a8a)) (w 0x40c40f80fb0a5a 0x4f3c6370d1a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,515044718053547161499015979150),(15,3456759802112509794809503356645026060241616900),(29,124824173590529663033212935),(34,113260906021007),(41,1261021641035620359),(48,900803498021822473),(72,77380587377133459514589332),(74,4422080338314117699579800034803847),(82,76473081297127651217424404),(83,6490846499876469273025465257345028),(85,1121527164602957921),(87,53199193144132843315757192),(89,62870636581021727692275848),(99,41875671944170399535920279178701938843),(105,14942159953224739758086),(110,1139516820879220884),(111,8117288055794293743763),(115,55616823422432118175875205),(116,6789217066326187810969),(120,7121258456903845126292),(126,1396149973036507155),(128,11437229051169768464409),(134,1396151622304153631),(138,716156463525953662),(143,86871620378757),(144,100066162573463),(146,77379554359465331444252831),(147,100066162565253),(149,1932057985513848840),(155,1008912431551160473),(168,9039945028248259469462),(169,344407298648337941732830080699845615788182),(175,10367484533577781297172),(181,1071983720276615343),(193,66497856770734981949587596),(206,6789194547778630516869),(208,725163659088871452),(222,141304224751742),(223,626466878998967003452074614941),(224,1153051262415405230),(225,13134969048988199436324),(226,139103322087600),(233,10773348923201055662084),(255,10847144907794660253702),(270,2821358725743275073023641850874749855432146960),(271,100615985537171),(272,123707138310196),(274,1040433780048076967),(277,1711437685778645052),(286,139101979811997),(288,311992928758686608703401328670),(291,1860043276456370198),(293,2150079032935904534211003999731716),(294,1585335794821341201),(295,12483674284),(298,14020966716625669070893),(305,75264155684696199169122455),(312,69822882498108619129757831),(314,1396146124343336982),(320,140753327480999),(322,62871780369240584889786503),(325,74357461319985226751139983),(327,9335065917328412975263),(342,7674633752569565028488),(346,548888),(348,1153060606787821713),(349,3914970574576477838235238428475524),(353,100617461989529),(366,756683907134595081),(372,609138741169542754876534358150),(374,16912449633),(379,626455393059973521956687487112),(382,846777897163456660),(387,9335178535360133865692),(393,24785562125523634241191958),(394,15790975927630359339028),(395,1396146124611698710),(398,9187519004479516360838),(399,100617462030469),(400,855785096552431766),(404,194065480204296),(411,1139516820879048857),(430,126035017979635242799349786),(437,140754199961781),(456,106115557081245),(460,9445872502352989462685),(467,103915996954781),(471,5192923325414011229617768054988956),(474,1135011022027219100),(477,1441220604597854239),(493,106115691282591),(500,609140250887782074883392061588),(503,16711139400),(508,1153045213423599773),(512,7121267464103569645718),(513,1026943868463743049),(520,80273342496835),(521,285874654179276370493265493027395410252429997002244100),(522,991299),(523,68629671273075783261618685030531670038),(524,108311694327940),(525,109411205955716),(526,116008275722372),(527,124804368744580),(528,1121500773102297223),(533,1031448572972146821),(536,1026932878649892996),(540,32040334654432609967423492),(541,127001042673703),(542,12027736546106405347334),(543,127007486189734),(547,113263121064070),(548,126457260597382),(561,15053020595190753755202),(563,112709740839044),(565,6789226069127060463679),(566,113809252466820),(568,11363649245956354228265),(569,120406322233476),(570,103374594873658707395420182),(571,869295344739147911),(577,8264857501485405077600),(578,9445868003702573760684),(579,1153060606586691772),(580,9002857885317668872340),(581,8523224525002509770911),(582,9297861653862831333392),(583,7121262956101197045783),(601,262470492148165809933201719312),(609,5192923326018474053851741181698198),(619,11275083816),(621,1387212592636117012),(626,8120721463),(635,1387177408666705956),(642,138555311235258),(660,9335151509363181977757),(665,1013431426018943123),(666,9335092958720137961629),(670,1153060606586618013),(679,1824016128302137375),(681,828761849185247365),(683,140754468380829),(690,1153060608197230779),(700,129757741613220),(702,77380587570812985120686244),(703,421971238626495623837783361260723659489286),(708,824246153520529555),(712,130857387475110),(714,563017031751532604),(715,609138438938087854518983508102),(726,15053020599039044452418),(729,227056332455986),(731,14647012062338903851012),(732,119687567144360528807575596),(733,32947139744644019507281964),(734,12130544221903226470881691335905116169),(739,1639370194458083372),(745,9335151505515361181897),(747,1135037413527748780),(750,1648378493358686254),(754,591805161882311353947127013526),(755,131407076245678),(773,1878068121399869459),(777,19948309149407446254534660),(788,304929558344591088353480548183939574972512),(794,139104932913336),(807,17613609726801645310645872814238875652),(813,1711436585125773371),(818,138555311210682),(826,6247608625407180270233084032884756),(827,633901773896676344571799765016),(831,1153060608667254972),(833,73751596286481079238598804),(834,1157564204535513140),(838,9335174031759767953577),(847,1751936540138848260),(848,3481897),(849,1769950938648330244),(850,1787965337157812228),(851,1121526064957112516),(852,1751958533056086060),(853,1823994134176776196),(854,1842008532686258180),(855,7748447747163028619411),(856,12080390196),(857,125352781881385),(858,2891897),(859,3547445),(860,1769972931565568044),(861,1098999269451923477),(862,178283314408939000453610389508),(864,3481873),(866,3252501),(867,1026918033095172228),(868,3318037),(871,13422567496),(873,3514649),(874,3547417),(876,3318043),(877,3416349),(878,3514653),(880,3219749),(881,3252517),(884,3252519),(886,4686035995257544867895),(887,1139547610896007344),(888,1121526065091354845),(889,262472305979671133941301526556),(890,14942340130748496445506),(891,1783483730447679532),(892,3252551),(893,1819512527466643500),(894,1842030525603495980),(895,1176501089039917271056484411686916),(897,38385793119740276307787798),(898,3350833),(900,9224480056518695641235),(901,66499000599473590939918484),(903,71637267356225689452093606),(904,1265544484197122068),(906,4686022490505305563183),(909,3547447),(910,3318087),(913,626467483609437240459539169300),(914,1139547610292125880),(919,3547457),(920,8301827554674377588872),(921,3318109),(922,80273342496875),(923,30830486416546749686530052),(924,3481929),(925,756685010740740136),(926,274854729019115366590001463342),(927,14610298737421724516418),(928,1026900988382969956),(929,900800198816596040),(930,3088665),(931,15301640289),(932,3449175),(933,106115557138606),(934,51177306242105847302383458256748167174),(935,864771401797632064),(937,51177428023221085793878941840464576518),(938,1134987379439861884),(940,207259619721224),(941,262470492037476332793191841836),(942,80273342496894),(944,819735405523927094),(945,3416421),(946,3481959),(947,208915598770267),(948,269902968788186869195566759980),(951,1035908187637710950),(953,1837529677708247086),(954,684627416702812184),(955,105015844151468),(956,1008886589873487968),(957,810728206269186100),(960,3121529),(961,720663361554112654),(964,657604719426961424),(965,633901773084789919550507647136),(967,2398355985748044693540),(968,8523251547150365327510),(972,3137857),(973,125357748330537),(976,51177427936563469212387987540404125700),(977,725166955476254736),(978,633901773675207332047424520352),(979,71939609680760917881831558),(984,51177427936563469212387987541813526534),(990,115457101791187840623108118),(994,1837528577592639554),(999,126459139391609),(1000,1261038133911388168),(1006,1842008533156159492),(1011,55314591963024861254811783),(1016,1031430430090764457),(1017,1117012568181407864),(1023,9076653869361651949734),(1027,1153027619761332384),(1032,5192923331459341380548351718031457),(1033,711649014467035166),(1038,15100526664),(1042,828761849185288349),(1043,76473745681688467896443048),(1044,633901773084911518939671339176),(1045,9335174023513095176360),(1046,1130537661654139028),(1047,69823915578840337062502532),(1048,115461677079162465094197310),(1049,623989487800123290906336002184),(1050,9445872482559229943961),(1051,4219216619733235869011128433573952),(1052,544968543817842724),(1053,4464566959640202780692),(1054,9334921801040758481065),(1055,616568497025452864129841119367),(1056,981897982156251301),(1061,1040455772025577638),(1067,564555066070044689668406050948),(1074,1040455772025577641),(1080,1261030437329993735),(1085,1491011),(1086,68915560930593840873668740),(1092,1012738319093416726301094592516),(1097,1396185707164639263),(1103,15237452008780970213426),(1108,10330505474289468383252),(1110,125357748371577),(1112,1026930676807442462),(1114,1026930678418055222),(1116,14020088513049668362285),(1117,810733703222796349),(1119,1116972980930379896),(1120,1026930678283837492),(1122,1135032463845720185),(1127,127006882062511),(1134,860257356205727854),(1139,1711436585125765173),(1143,118479379190005248588890142),(1148,869283245211238428),(1150,93695846661227923003334678),(1152,1711436585125814331),(1156,4612230989720118878237),(1157,6383316631413488566420),(1158,66524816048176),(1159,108313439240333),(1160,3383639),(1161,3383607),(1162,2287643984011888607240),(1163,2287643992258225815572),(1164,3416445),(1165,4612172460519632535612),(1166,130857387319462),(1167,1396183508611162134),(1168,1396149973036736534),(1169,6752319063033396625460),(1170,3383679),(1171,11363464594523139842073),(1172,106115355779241),(1173,11363568183911840456729),(1174,9445872512251077689564),(1175,1261037034399662085),(1176,105561169920064),(1177,8053653528),(1178,98966314745908),(1179,572025880273862718),(1180,9150310206077084893214),(1181,4612235516959917588540),(1182,1157562001888608320),(1183,869283249036984350),(1184,123155570753608),(1185,10268442696),(1186,3121461),(1187,1157494381789249600),(1188,1400652473018236948),(1189,139103724937417),(1190,833201119059836952),(1191,3514721),(1192,3579082725450198777904),(1193,9076897086833086128283),(1194,9076838540037124972679),(1195,1153058410314768553),(1196,1026943868463800416),(1197,869283249036443676),(1198,170978420703280),(1199,8523427196331992998057),(1200,9298023808193998979227),(1201,84122639171612),(1202,1112492474403037332),(1203,77380587570814084632092829),(1204,9445602263833614033056),(1205,5866771765253798805646),(1206,1387138925356941332),(1207,1153060608197492924),(1208,84122639777844),(1209,1098981675520925843),(1210,8117513258868225253510),(1211,1108012517094187174),(1212,141304223744096),(1213,9445872513898734166197),(1214,3088693),(1215,126457260343417),(1216,544965795038658580),(1217,855784545856987271),(1218,9335065917328345866399),(1219,11363649242107861958661),(1220,1153058410180567209),(1221,833250047327371304),(1222,105015844151461),(1223,3416373),(1224,66497856833787026402869381),(1225,6752224486341374673022),(1226,7010591510958125162646),(1227,1031430429688012936),(1228,828755251309977736),(1229,3448953),(1230,77378373745326616365760657),(1231,1153060608801546448),(1232,8523224521153614774407),(1233,131407076188334),(1234,7637807818416556523665),(1235,869294245496037512),(1236,38387305824817962178428972),(1237,1153060606787821737),(1238,689133764974985270),(1239,869295894495019144),(1240,1860016886029533206),(1241,124809335308436),(1242,1391681012522254396),(1243,2398346971949840908296),(1244,12618969092540065718279),(1245,4686035995257544884284),(1246,125909249630372),(1247,74357940935341590908985522),(1248,9076897086833690108082),(1249,10201341976),(1250,139100905971886),(1251,15033876534),(1252,1121500773102297238),(1253,1387141674270367780),(1254,262474118076930293647676858374),(1255,12618969100788416430102),(1256,1396149973036736550),(1257,139100905914525),(1258,77378373745322217581052063),(1259,11363649242107862130708),(1260,188021186387990),(1261,9187334333253415149718),(1262,11437553318590417379366),(1263,1711437685778513980),(1264,1013416031379972253),(1265,9445602257235134111805),(1266,66497856775239681491239059),(1267,5192923326018473972779248018202647),(1268,140754200477880),(1269,136903023714438),(1270,833265998501306502),(1271,125909249327237),(1272,1261048030589820950),(1273,1711436584052031539),(1274,1441187618913329169),(1275,175934678769724),(1276,5111771392894879038909064716451988),(1278,9445602261634255151261),(1279,153941761531912),(1280,193528073035868),(1281,73753182891143742128226472),(1282,75868175800576053846638739),(1283,55314776489014043176312982),(1284,1261030437330010129),(1285,138555176222816),(1286,153941761531924),(1287,75264709141078651300274302),(1288,9445872482560169549984),(1289,9002857885867559002276),(1290,8523301086745796616327),(1291,15385147558008749203476),(1292,58337681405931764137058449),(1293,208924121587804),(1294,1720506462113882234),(1295,15033958464),(1296,14905541226988472623148),(1297,648587622084124745),(1298,141303955308668),(1299,9224362949183414722717),(1300,2531609),(1301,9002839869819446468756),(1302,1139547611432755369),(1303,9445872502354264948909),(1304,1396151622304055327),(1305,3449113),(1306,176473294143496),(1307,1441220604597764125),(1309,10604232801),(1310,819741997224108055),(1311,13023964316573926596628),(1312,12214607926),(1313,12885696576),(1314,16711680064),(1315,9445602263833815277713),(1316,1157563659410440256),(1317,5132021626032217284484822855835805),(1318,1121530463137833144),(1319,105565935476894),(1320,1121523316176773159),(1321,900799093062967305),(1322,73752887558569537844977832),(1323,9076694401758298259591),(1324,188021186174995),(1325,9445602263833815285919),(1326,1026940575633997924),(1327,42540427918931594707852960101417844752),(1328,77380587498735597457416340),(1329,1153060607593193645),(1330,824251651548455047),(1331,74356059178275094828253334),(1332,153933708468232),(1333,9002857885867424759941),(1334,75564874335441879278280861),(1336,6936804533563976507539),(1337,66497856896837421320347796),(1338,126457259958313),(1340,1139540463197888669),(1341,1108012517093875847),(1342,125355600887929),(1343,1022420481855627428),(1344,1022418282630906004),(1345,207264452149328),(1346,8523224525002509566087),(1347,9445602261634590810272),(1348,55314702647994002919571601),(1349,62871559003799854343397511),(1350,9298023808193663434908),(1352,8449437547608159715461),(1353,9076874545743393079471),(1354,14905446628855839596585),(1355,846777897163571348),(1356,8523251547150365376687),(1357,8523251547150365401238),(1359,1099004218328064201),(1360,139101174472878),(1361,1108016365720871110),(1362,1720444885033402430),(1363,66524816064560),(1364,9297978754048064987190),(1365,125355601207437),(1366,14647012062339038109700),(1367,170428463505427),(1368,869299739899117598),(1369,9002880406064719110308),(1370,1396161518378606614),(1371,9445872497403442348204),(1372,9445602261084029583519),(1373,1540287702913064982),(1374,1153048512093036720),(1375,14094708658021262041135),(1376,11437229051169969717255),(1377,119860593524862),(1378,62871559003799854209179781),(1379,9076667383459068944534),(1380,208924121587772),(1381,311992928795602618697113722910),(1382,170427993604115),(1383,564567156582745544208336289949),(1384,208915598762076),(1385,1711436584052031547),(1386,115464222261428487545389103),(1387,5030641754480161663230886806749332),(1388,1711436584052072507),(1389,1139516820879220900),(1392,3456759802610970293228846808983953707041439748),(1393,141304223744064),(1394,141295700901952),(1395,1441221708136063035),(1396,108312969494662),(1397,1955580071587468197908),(1398,1396207697866973206),(1399,1121532109115932726),(1400,9297974246605583335548),(1401,65893578449967793822720146),(1402,106114751381520),(1403,1720444884026376251),(1404,7637744768021773295756),(1405,139104932520105),(1406,127008761110703),(1407,77378373745326066475860127),(1408,9150287690829337731133),(1409,210560839303228),(1410,2398355985746165415956),(1411,1117016410699898921),(1412,1117018065336598648),(1413,76473561164703735578198173),(1415,9445602264933595340945),(1416,633901773749102415626188144828),(1417,77380587633871627516084401),(1418,252559716987521837668862312452),(1419,1294433),(1420,1108012515215138985),(1421,8781690611767021191318),(1422,8412697195593711812805),(1423,109959619321897),(1424,1153060608667033757),(1426,12953534641),(1427,99515802632220),(1428,1071983720276615337),(1429,4538191810197216223254),(1430,1387212592636002324),(1431,4612172460518827065373),(1432,604183655728356383366185123981),(1433,125357748715641),(1434,8412548563055132721192),(1435,1067478469435760772),(1436,792726454291169289),(1437,11437445232199360462895),(1438,11437445226701466550279),(1439,114859316868455835258814484),(1440,136905774579814),(1441,1035951067718484009),(1442,1441187618913361937),(1443,74356059178275094828277929),(1444,1026930679089143872),(1445,14020088513050138124341),(1446,1135033558257049673),(1447,1747456585514975276),(1448,1008926177124515936),(1449,1153060609606852828),(1450,114912388505734),(1451,125907236061293),(1452,1153047412648550576),(1453,84632482123891095309066262),(1454,62871780364728738858016904),(1455,8449491592453157101716),(1456,1098999270055903380),(1457,1099004218327867565),(1458,1153058410180960440),(1459,1099008066954502308),(1460,1121526065091354820),(1461,6752265023136403062824),(1462,9187519006128649724039),(1463,9445872510600199241902),(1464,1121527164602982497),(1465,122113314174702019414515753),(1466,828759099802173573),(1467,1540276157235519513),(1468,8744747577974843482260),(1469,3088695),(1470,1031445275041407124),(1471,69823067042124295463862441),(1472,544969643463712790),(1473,75566940623003906559590578),(1474,1261037034668236822),(1475,1031424932129874068),(1476,15033425987),(1477,1031427681043259561),(1478,3375225),(1479,1783483733065171010),(1480,1099004218327728277),(1481,1139534415548121233),(1482,1108012517094449353),(1483,7637807826662960914582),(1484,1441220604597878837),(1485,3539065),(1486,8449437547607555735699),(1487,2302073),(1488,1067452079008948356),(1489,1153048512159940783),(1490,1013430876397641888),(1491,77380587633871626241056925),(1492,8523224525002509721750),(1493,1139548160517439645),(1494,990907379897245829),(1495,127008962584740),(1496,129757741654180),(1497,9187347846801680384148),(1498,2398355985748178911254),(1499,139103590695076),(1500,73753182891143742732312757),(1501,1261048029516054545),(1502,1099008066820260041),(1503,1387141674270367764),(1504,1396149973036736537),(1505,1099004218327802020),(1506,58337607600936672474423449),(1507,1040432680737775752),(1508,1441220604597878813),(1509,66522131382280),(1510,1153045213624926365),(1511,1153051260939149481),(1512,53174799515207471636313975693584310292),(1513,1099005318040944804),(1514,11437553318590417354774),(1515,11437553318590417379350),(1516,11437553318590417379353),(1517,103374594873662556826968086),(1518,9002898418264071094436),(1519,7563957791726800871560),(1520,1153058410314866869),(1521,1153035317550645423),(1522,1153051261006373040),(1523,8523220015354763010198),(1524,11363464595622852796441),(1525,1099008066954502340),(1526,1153051260871901359),(1527,8523251547150365376678),(1528,1139547611433050296),(1529,9076626847212990808211),(1530,8449559153044570308740),(1532,8523224525001905701000),(1533,1139536614907412668),(1534,1697895546586849305),(1535,1139516820879220889),(1536,66498188942734347585355909),(1537,113263121064073),(1538,98967322140813),(1539,130857387212871),(1540,887308094182588581),(1541,1108016365720846471),(1542,1040457421293019305),(1543,1139540462862344349),(1544,981897982155882520),(1545,99516138307731),(1546,262473513614020486333089488900),(1547,262474119257666047147497807878),(1548,9445804952208077619345),(1549,15385147558008279416877),(1550,1697902143186812935),(1551,9334903781686459678748),(1552,139103590449316),(1553,609136323133318981944056529030),(1554,11437553343879184695318),(1555,1261030437329993745),(1556,1711437685778645084),(1557,60151143895302906341220487),(1558,1139544861647347876),(1559,1711436585126035507),(1560,7121289988698641997972),(1561,141304223498304),(1562,1139537714687156393),(1563,11363433064927097757716),(1564,1153060608197492932),(1565,1157564204669730870),(1567,807160482324201356930176049158),(1568,455610296950653330972958179352),(1569,1040429932092973222),(1570,869283245211238424),(1571,11474446838077608960055),(1572,981897982156111924),(1573,7010591510957521100935),(1574,14905446628856175190060),(1575,76472860116350448915890192),(1576,1135026966690889852),(1577,1035947774888738918),(1578,188029843685398),(1579,7121294493398921978023),(1580,1099004218327802025),(1581,125907236135081),(1582,9335065917328211648672),(1583,11363464594523139973161),(1584,981897982156013608),(1585,1139536614907412644),(1586,7010591510957722427527),(1587,7416460413525734768775),(1588,14020088505352482988085),(1589,1387176309222187044),(1590,14905446628856040955950),(1591,6198808639032118452264),(1592,114859316620739711664037924),(1593,1540276157436575751),(1594,1540276157436846087),(1595,1040457421158785193),(1596,12483698857),(1597,783720903834050715),(1598,626464157218668824716580651153),(1599,1013398437381013534),(1600,8523301086746266378390),(1601,105015642783903),(1602,8523224525001905586323),(1603,106115691372716),(1604,1040432131384615062),(1605,8523296583146639007894),(1606,10847144917140509089798),(1607,11438305440069153259539),(1608,8523251547150365376681),(1609,9076820505846466666662),(1610,4462608014484834348473257982926996),(1611,55616823422433217687486599),(1612,9445872510600199127197),(1614,7121271975399979548807),(1615,8264965591174996852832),(1616,6789226074075533926550),(1617,7674777890300112208007),(1618,1067480119307190438),(1619,11363685274753373192237),(1620,1139534415548506272),(1621,141302344679488),(1622,564558995337248886891071504553),(1623,77378373745327715139190943),(1624,9150409306713055330424),(1625,74357940746170613403664532),(1626,9076667382909313130665),(1627,4949383369999090273135759551856788),(1628,58337460022479933414908054),(1629,1261048029516038151),(1630,1121523313090568342),(1631,1139536614974136489),(1632,9150301217023463555192),(1633,153935319080980),(1634,9150337241971252297848),(1635,1139548160047980764),(1636,32040113230447829554610180),(1637,945860547475350496554762846270),(1638,12483657775),(1639,9076838526292290035881),(1640,73751411801025943365296276),(1641,77379554359465331444195487),(1642,1026919682631049351),(1643,2576175537620723238057645366001710),(1644,14093884496541143916583),(1645,9150657026134043983974),(1646,125907840344228),(1647,9076838540036319576233),(1648,9335183040058936885417),(1649,5192923329947298464133601450860704),(1650,1062975419631083653),(1652,9187302802008508194966),(1653,135805055565988),(1654,122113314269300151913250860),(1655,3456787025698743909333700374361388492098052118),(1656,9150598490336890814584),(1657,131405062922377),(1658,8523220018653901873302),(1659,2398355985746165399560),(1660,1153058409173934249),(1661,66499000473372251483439244),(1662,7047480487808664330373),(1663,1153058410315161784),(1664,69823804916390844010201257),(1665,11363464594521126412293),(1666,16643981409),(1667,16643981343),(1668,9335119960524209971369),(1669,5192923330552646988809733282275485),(1670,153933708468244),(1671,1099004218327990309),(1672,77378373745326615426228381),(1673,633901773675207332047558541469),(1674,1950091627557322772),(1675,1153060606788083888),(1676,1391626030229389320),(1677,5192923331761572637269983491391647),(1678,8301904120267162320926),(1680,1117018059967111209),(1681,9445872502352587006140),(1682,1026943868463743017),(1683,1026943871618064480),(1684,9335119953376310501508),(1685,8523251548799699968166),(1686,7121280983148990349448),(1687,1026919682362253364),(1688,125352782274601),(1689,4056937535863762914952321812267145),(1690,981897982156275784),(1691,77378373754336014643888297),(1692,1697890048424574996),(1693,1265544484197007380),(1694,626465669077023212141118128158),(1695,9445872502352050094257),(1696,1076487319165960318),(1697,1261048029516038161),(1698,633901773749102415626188062903),(1699,1153060608801218733),(1700,633899053297005844492358942888),(1701,73753182891143742128267432),(1702,75264155684706096182706273),(1703,9335183040058936975532),(1704,71635791567149200395419796),(1705,8523224525002106986646),(1706,2150098845719558045365482201071620),(1707,5192923329947888922090038879420584),(1708,1261030437330010119),(1709,1130507972356915350),(1710,75565944255605904046964895),(1711,1265541735216627734),(1712,11363433067675876753413),(1713,9445746396615687790749),(1714,9445746396615620690065),(1715,103374595819414628270784519),(1716,1445685718633594887),(1717,76471347316702669368885384),(1718,9334881263145949929620),(1720,1026913084621398046),(1721,1035951070872805472),(1722,1035920283473485848),(1723,126455112515705),(1725,1130530515231039654),(1726,1022421581367271574),(1727,73753182900152591254454440),(1728,126459139047545),(1729,1035953273654157408),(1730,66522131382292),(1731,626467482760905043413617025172),(1732,126459139653753),(1733,124809201172684),(1734,1153060608063275196),(1735,51177306242107358681032419525148164102),(1736,13489913976),(1737,77380587606842879503687837),(1738,1646712),(1739,15100526712),(1740,8456700000),(1741,136902620217416),(1742,125352379449440),(1743,1026943866785833001),(1744,348491185552484631612226479253472207429789),(1745,92367030583336),(1746,9335174024613210783912),(1747,9335174031760170688696),(1748,626471412876826121556918173864),(1750,10469777436),(1751,136354542321736),(1752,5192923329947298464133601450786961),(1753,66522534060052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724715,get4 s2724715 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724715 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24443a9892b18e5 0x1b2c1e388e9131e 0x2c141d788010d9a 0x13ac4688a4b025e) (w 0x23dc3228d4506e2 0x21cc450852d117a 0x18dc346890513ce 0x8243228c2293cf)) (q (w 0x341c4f3881e93f7 0x28d2346c6370d1a 0x22c66649e780a2 0x5e40bf8c6d0286) (w 0x22e00980f30d56 0x222a346c6910d19 0x294391868d09da 0x1a3e34789888d1b))) (q (q (w 0x321c33d82690465 0x2ea4190862307f6 0xfee5088209066a 0x237c31b868f1a09) (w 0x2a8233dc6370d1e 0xaf44af83a3195a 0x191419a84eb1a8a 0x18dc33d86950a5a)) (q (w 0x1a3e1a58da68cf7 0x18dc346867b1116 0x36b43fb467b814a 0xdfc6a2868d8a76) (w 0x1ac443447238c8a 0xb941628bd0946b 0x1cbc36a86b71473 0x28d432587230f0e)))) (q (q (q (w 0x1c8e50f82090c8a 0xfdc09a82971671 0x1adc537c2eb038e 0x192c3c3872f0daa) (w 0x202a53bca350412 0x29dc50f4a8f9b66 0x22b2391c72306e2 0x187c3ae88650886)) (q (w 0x6fc11a868103ae 0x162412182b30ba2 0x1a34104880517ce 0x14409780fb06fe) (w 0x34342a28823026a 0x29bc32587870daa 0x1adc36a872f0412 0x163a0dfc64b0f0e))) (q (q (w 0x187c32a8d5b143a 0x19145f385d10d02 0x24943468a0d14ef 0x6fc40b82090efa) (w 0x192c3c386d51a1a 0x28e61bf8a38953b 0x28e40df8a9d12f1 0x1e1c39786d50d6e)) (q (w 0x6fe32282090c96 0x1adc0df837114dd 0x192c3c3872f0daa 0x27ba0dfca350412) (w 0x1c8a51cc56703be 0x6fe052867b037e 0x6fc44b854515c5 0x18dc052867b0e46))))) (q (q (q (q (w 0x19142968d44837f 0x1b5453783710d22 0x192c3c386b70e5e 0x106c43247238412) (w 0x75c5fc4a9d883e 0x46c54e83191906 0x13243d54319823a 0x2f9c43389ab1a86)) (q (w 0x283434882090986 0x1c8c32587870daa 0x351a261c723151e 0x19145f3832b143a) (w 0xb143018a0d0e47 0x1a446a2837105ca 0x14b445282090c8a 0x24943c386b70daa))) (q (q (w 0x2e8a4d5c64b0efa 0x1a4464c82bf0992 0x203c2aa88a4941b 0x19ec26188611356) (w 0x6fe31b81bf014a 0xdd61ba83830df5 0xe0e1bc83890df5 0x2ea433a861507f5)) (q (w 0x1b5435b812f01f6 0xfee19a864b0f0e 0x1a5419a828f151e 0x28d434983fa851f) (w 0x19ec05281bf051e 0x1694275887e837f 0x14d41d7428f9106 0x14b4147869107f7)))) (q (q (q (w 0x29433d81bf138e 0x21fc6a18c4e8987 0x14b46c2848f09d6 0x192c3c386d50ab2) (w 0x19ec0df84c3138e 0x123e27587d2837f 0x318c21b87530fad 0xf1c30481c709d2)) (q (w 0x24441f982e505d6 0x1e1c3be872f0d6e 0x14b43ed82b50c96 0x1a446a28371091e) (w 0x14b431b87cb0c8a 0x1f343f181bf0f92 0x1c8c3e144c3837e 0xb9416286030aaa))) (q (q (w 0x1e1c3be86b7124a 0x1a446a2864b06e2 0x2943e582090c8a 0x6fc29687c90c6e) (w 0x6fc26187e301f6 0x19d616482e48987 0x130c33dc9c30fa9 0x257c3eb44c3837e)) (q (w 0x1c8e19a844b0b4a 0x13ac4afc5450fa9 0x130c3f187230fa6 0x130e05281bf0f96) (w 0x1f2c2618afb0fbd 0x2ff2052c0a5037e 0x1ef432585d9180e 0x244c5768109124a)))))) (q (q (q (q (q (w 0x2e7c66141bf8212 0x1c8e0df8b8c8987 0x287643089ab8786 0x1ae2261c4c30149) (w 0x2c5437384cf0b66 0x26e412c835b03fe 0x1f445df827b002e 0x1adc4888bc1061e)) (q (w 0x1e1c3be871b0daa 0x21ec16389810c96 0x27921adc1090612 0x330c05249e581c6) (w 0x2b7627688a0951f 0x2a3c365891317ae 0x2b7e26180a50212 0x2f5c571c545112d))) (q (q (w 0x2b7c66186cb1226 0x114a56fc0a50212 0x7fc2ae843708fa 0x1bdc3ad86e9095a) (w 0xfda229c5410a86 0x2bb61be82eb04a6 0x1ba40ff89b908a5 0x23fc184887b0dee)) (q (w 0x424187858115da 0x2f041df83b9058e 0x1ce4396875f11c6 0x1b544c789131222) (w 0x1b3436586d10da6 0x2b7c6cb82171986 0x2b7c45280a50986 0x244c5eb890488a7)))) (q (q (q (w 0x364446a47398d96 0x1b2c489810917ae 0x114c05284c3151e 0x114e26184531262) (w 0x338a498c34b16c9 0x15541db893909b6 0x1b2c4c789131782 0xfb41638cc30d9a)) (q (w 0x1a54498852d0ab2 0x151446f44db8c6e 0x1a3c48284db151f 0x294261863708a6) (w 0x136e2768a3488a7 0x130c229868f90e6 0x1b4c4548dae88a7 0x4ba56fc8590e32))) (q (q (w 0x1ce608488a10e72 0x1ce257dc4f1118d 0x294184834f0c6a 0x2c9239cc4530986) (w 0x24e43d2840d0726 0x2b7c5e083b707a2 0x241434a855907da 0x237a56fc6370a5a)) (q (w 0xd4c56f8b0d9a0a 0x29422984c30612 0x2b7e27687398e72 0x235a591c4d7109d) (w 0x36944764b399b4a 0x263c4eb8b390a8a 0x114c59188a90d9a 0x2b7c39c80a5058e))))) (q (q (q (q (w 0x22a62a283ee88a7 0x2b7c39c845315f6 0x1d6a229c4c30d1e 0x154413e8c1108f2) (w 0x20c434484450a9a 0xc2443d86550cbe 0x130e0f983c30fb6 0x1dd426186910cf9)) (q (w 0x2774087810b0116 0x66c3f189e517ae 0x18dc3ed830910f6 0xdc4163810d0f86) (w 0x1f0429d837d06e6 0x24945df867b06fe 0x1e1c3be871b0d6e 0x2943e687df0c96))) (q (q (w 0x2c52086c4530f92 0xdc13e87d7130e 0xc3455786890baa 0x338c1db83db13a2) (w 0x19fc1a98655042e 0x31141b887a50cfa 0x24944498bbf0f86 0x1e1c3be871b0d6e)) (q (w 0x18dc163830910f6 0x14b43f1864b0f92 0x2942c085590d2a 0x29608684530fbe) (w 0x257a086c44b09f5 0x114c3f18453014a 0xdc41bf8676814b 0x1756276895e8987)))) (q (q (q (w 0x355a052c453014a 0x18dc2614677945e 0x114c05287e28987 0x81464c87ec814b) (w 0x195466544538412 0x164233dc6170c3e 0x17c42f582351806 0x712347c5611952)) (q (w 0x138c2ef8b1d18f2 0x1884330865f0b1e 0x14b431b86170c3e 0x20c62d288008e73) (w 0x22c60cd88b1103d 0x20c24afcc7f0fdd 0x335422348319162 0x15846528ca90d1e))) (q (q (w 0x19e413688311163 0x32c22987390cfa 0x14b42aa863701aa 0x19f2418c44b0ad2) (w 0x21fc3fa88151496 0x20c427584530e72 0x18dc06a80cb0ad2 0x111a418c52d0aaa)) (q (w 0x164c2c784a1001a 0x197c2718225085a 0x18dc30b86210cc2 0x19146d049878ace) (w 0x275e44187f91032 0x29406a844b07f6 0xfee29685550c6e 0x13ac4eb85350fe9))))))) (q (q (q (q (q (q (w 0x354296883107f6 0xfee2aa8637014a 0x20c62668c5510c9 0x17ec08e845516a9) (w 0xa9c2f08be71366 0x342c64c83ad15fa 0x82432286371a8a 0x1fdc40b88658a76)) (q (w 0x32c2aa83fb1102 0x1ce21fdc0a501aa 0x6945c9473989d6 0x2b7e2d587f4945f) (w 0x138a59cc7e91002 0x18dc310865f163a 0x169c5258844963b 0x32a458e867d13ae))) (q (q (w 0x13ac31b819b07f2 0x18dc6d48d710a5a 0x247424549d78a5a 0x207c64c820d0bc2) (w 0x13ac59c89d71116 0x29406a80cb0aaa 0x275e29683570c6e 0x1062525cd2110b1)) (q (w 0x10bc216800d001e 0x2d5620e84e29673 0x32a4313811d0b2d 0x19140cd848b1aa6) (w 0x122e2f0820d0486 0x90c02e89ff1aa5 0x205c36a8c9914be 0x192c29d85550f0e)))) (q (q (q (w 0x220446f884f0fee 0x3541fd835713ae 0x1c3a1fdc637014a 0x15141fd4597854e) (w 0x1c3e025832087f7 0x2f9a4ebc42f0831 0x27fe1048a77075a 0x10a427189b31061)) (q (w 0x13ec4ff80fb193e 0x231a418c53b0c6e 0x297e46f89ff8b56 0x354c13883ad0c51) (w 0x14ec3da8197043a 0x87622588170fee 0x4cc1e381071aa9 0x1741508aa7121a))) (q (q (w 0xd5c4278a5f043a 0x1b5448889251062 0x15543c3877d102e 0x22ac46d87f70c96) (w 0x30cc3488c3b11be 0x33c06b80d50196 0x1a0210ec3fb014a 0x25dc2c789d30bd2)) (q (w 0x13ea138c6210c4a 0xd439b43ad8ab2 0x8762a2821c87f7 0x18a6508855511f1) (w 0x14ec39bc1b30f49 0x1fb44408c1f06a6 0x19f422987389063 0x220460f853b0a6a))))) (q (q (q (q (w 0x18dc1f686290fda 0x13ac6d4879a8c53 0x18dc3f487f70a5a 0x297c1d28d9294bf) (w 0x35410e86290c6e 0x18a441880a50196 0xfb405280d50196 0x18a62a28637043a)) (q (w 0x2de44878c871b61 0x13ea418c3a502fe 0x1fcc41881b3172a 0x188432f84e3090e) (w 0x14ec5908d8d0cfa 0x222c4008645074a 0x35406586290c6e 0x874349821d014a))) (q (q (w 0x26cc0168234843b 0x4cc4fd877b00a2 0x3ec275811d0236 0x243436a8be7052e) (w 0xc1c1b8878704da 0xebc39c8d450c96 0x218429686450412 0x18a66d48d2e890f)) (q (w 0x18dc05280cb090e 0x21cc2aa880b10be 0x122a243c21d0a5a 0x2194275848b86ae) (w 0x32c29684871932 0x202c42f8637014a 0x21a2243c21d0aaa 0x874243877b8a8a)))) (q (q (q (w 0x243e0838d58890f 0x87424385450d09 0x155469e8868890f 0x20c441646858d62) (w 0x1a540d98a790cfa 0x18a2418c53b074a 0x28d434286370a5a 0x874439885f090e)) (q (w 0x197c2688a26843b 0x90c45844878a76 0x14d463f8c9912ce 0x151444b8c3309d6) (w 0x18a629d863703e6 0x1a1629e8ca91639 0x36a463f84eb0cfa 0x14ec31b88971866))) (q (q (w 0x15fc17183710a8a 0x1fbc314884703ee 0x224c18783cb113a 0x1c6c35b8bc117ae) (w 0x21ec084864b0f0e 0x165a0fbc2c70612 0x14d464c8967040a 0x33c46b145978d22)) (q (w 0x14f440f865f0c53 0xb8c1b88d070cfa 0x21646d488e9039a 0x151446f86910b2e) (w 0x14ec5eb8713131e 0x7dc31b88011142 0x32c16380d5019e 0x287443941f78212)))))) (q (q (q (q (q (w 0xc24052835103ee 0xcc09941f7843a 0x21ec10b853d962a 0x42418786d50612) (w 0x1c6c5e083cf058e 0x72400f4a1d8f0e 0xb8c3fe87e9039a 0xc2443d8371074a)) (q (w 0x1a5439b41c9858e 0xaa463e4737874a 0x151447c47fd880a 0xf2c0e4840914bf) (w 0x2f0444983b7079e 0x287438d86b706a6 0xc242c0864b0f0e 0x33c06b80d5043a))) (q (q (w 0x7260fb8693014a 0x13ec59b81b31801 0x197c27187f3172a 0x363433e86170c42) (w 0x14ec11e8b2112de 0x72431b8801074a 0x29406580d50d26 0x81439c41c983ee)) (q (w 0xe9464c85350cfa 0x22c229ac52d0d26 0x197c1128307198e 0x338c62483a30726) (w 0x202c27581a71952 0x18dc0df8555076e 0xaf40e2852d0d26 0x192c3be854510d2)))) (q (q (q (w 0x13ac4f88866838b 0x14ec3fe43939086 0x21a239cc1a3074a 0x1e1c36a86b10726) (w 0x72443981c50c96 0x71610e810903ee 0x14ec0e4c5450fed 0x10c400289ea83ef)) (q (w 0x172437789b3093a 0x87615389770b9e 0x32644b38d0b0bc2 0x262427884530fda) (w 0x32c27681f70d16 0x18b405280d50c82 0x16a46ce41f7838a 0x13b457d8da31b4a))) (q (q (w 0x15140fb81c50c92 0xe4e4088c0e83ef 0x259c68582050439 0x32642f084f10c82) (w 0x876316868b0a76 0x2c442fd849d1639 0x8f41d282ab0cfa 0x178410e834f1b4a)) (q (w 0x19043fb853b1932 0x13c4276868b0c6a 0xe941c9423d8c5a 0xe4e345862d0a76) (w 0x71406585450479 0x7dc18480a501aa 0xfcc1de8a9483ef 0x13b43bd423d87ee))))) (q (q (q (q (w 0x1cda0e2c1f7038a 0x31b45b941f786a6 0x3264432848a88a7 0x1efa245c6370a76) (w 0x18c02f885d141a 0x165c2d5885c8c5b 0x29a4411848b06a2 0x1b54482844b0196)) (q (w 0x18dc29d862d0f0e 0x20c429a81f68b2f 0x32c482864b0b2e 0x201429d863712f2) (w 0x20740e280a501aa 0x2c520fbc1c511c6 0x150c1fd45359372 0x42451e43fb89d2))) (q (q (w 0x274c2f485288b2f 0x10fc58c85911586 0x138c27d84550846 0x18dc104886504e2) (w 0x233a138c53b0c8a 0x65c2718c7d08aa 0x28241fd87bf099a 0x14ec31b85810266)) (q (w 0x29c19243fb91aa 0x354c12181530c46 0x4341fd80fb020e 0x18dc06780d706ae) (w 0x24443c386d50e5e 0x14ec322864b0efa 0x354402827110ba 0x29406581f70ab2)))) (q (q (q (w 0x66468940a7838a 0x14ec05386931562 0x3540e28181100a 0x2c5c1848637014a) (w 0x1c6c6b340a783ee 0x1df448887870daa 0x114c452410d8212 0x28241a987bf0e72)) (q (w 0x4343558b15042e 0x2f0418783b704f6 0x20144478109058e 0x714065858111fe) (w 0x29406780d701aa 0x1e1c36a871b0e5e 0x2c5c053887b0c96 0x29e0e2890503ee))) (q (q (w 0x26cc016802317f1 0x46c131811d0eba 0x43619e8cbd09e2 0x43442e8da50d65) (w 0x201429d84f111aa 0x29406580a701aa 0x13b44718b17038a 0xd3a086c1c5014e)) (q (w 0x43431a8393043a 0x3540e288e3100a 0x29406580a709da 0x29c0e28876814f) (w 0x1f5c1d787c6821b 0x32c24585a50b56 0x4343ef852d014a 0x54e1f6844b0d22)))))))) (q (q (q (q (q (q (q (w 0xb8c55f821903fd 0x1b9c06d837f154e 0xad434f86a30d86 0xb1c3be89250d6e) (w 0x1e1c38d89dd0786 0x2fec34241c58c96 0x1f041b884c30336 0x71400d80d905c6)) (q (w 0xb1c5eb810f0216 0x32c2c081530f96 0x1adc38d852d014a 0x1f243ef864b0f0e) (w 0x54e2258691021a 0x4344c285ab0f8d 0xd4c112868e83ef 0x2cdc1ed840d005a))) (q (q (w 0x138c0a783a30be2 0x143433e8679198e 0x12fc608865f09a2 0x32a434886370ac2) (w 0x1f340fb852d034e 0x294065844b02a6 0x1f8c247810d0fbe 0x184a052c10d0faa)) (q (w 0x15543e14153856a 0x29408687e303ef 0x29608687e30a8a 0x7fe1e781f513a1) (w 0x4343f185d50149 0xcec0898c84814b 0x9c62aa8816843b 0x13bc052434f822e)))) (q (q (q (w 0xe4e277886886af 0x3ac5df837f0fed 0x9ec37e43af8196 0x42c5668aaf082e) (w 0xb1c41d857f099e 0x2efc12c877d0e36 0x260432587870d6e 0x105e0878ac087f7)) (q (w 0x1e1c38d82c707f6 0x320464543fb8c96 0x16ac4a144238676 0x108c229c84f087f) (w 0x1dca1a7c0a5069e 0x15540d044238dfa 0x321c3c841a186fe 0x2eac1338d2888ab))) (q (q (w 0x31e4035867b046a 0x22c0a1877908a6 0x14ec0bc89e502fe 0xad41b8837f0fee) (w 0x1df449288db0252 0x1adc1d78893102e 0x43c1e18aaf014a 0x1c6c4ee81f317ae)) (q (w 0xd3c440864b0f0e 0x6c0e2408b91be 0x1e1c35b8bbf05c6 0x22a0e2c2c70c96) (w 0x2abc08781c50342 0x4a42c083c317ae 0x192c3c3871b014a 0x22e46f834f1102))))) (q (q (q (q (w 0x19fc33085d1195d 0x36435541a18cfa 0xde41c183fb01a2 0xdc40d0853b0fee) (w 0x224c40b88db0c6e 0x1c6c0ff82c7082e 0x235a0e2c64b0f0e 0xb8c23881c7185a)) (q (w 0x24fc41a884f038a 0x205c0458c33112e 0xd3c44082c71126 0x192c3c3871b0d6e) (w 0x18dc0528129056a 0xe4c1ab88e311be 0x22e05284f5014a 0x321a0e2c2c708e1))) (q (q (w 0x7fe20385fd0ba2 0x2f0418783891595 0x1b2c4c78913177e 0x424163812f0d9a) (w 0x28a45df434f81aa 0xaf41194379825e 0x354388812e8707 0x6821c4c2c70212)) (q (w 0x68631b853b0332 0x265408d8b750eb9 0x223c19a84770402 0x2a8440283db069e) (w 0x23fc1f683a50746 0x2ac469b43938302 0x684402834f111e 0x20d415e87e30726)))) (q (q (q (w 0x6860c088ff07da 0x13cc1a7c59f11a9 0xebe22c85fa8727 0xfee15e833f080d) (w 0xbfa20bc5991131 0x188c229c33f03aa 0xcfc1fd8d1b07b6 0x13ea22cc39f057a)) (q (w 0x23421d7c4e3075e 0x25223bc7bb00be 0x9141f5409580ce 0x1c59b43eb8486) (w 0x123e3218aee8917 0x354261cd3b0269 0x166c46a44cd86fe 0x18dc29d8ba68a53))) (q (q (w 0x174626e86a68aff 0x2ce22eac5c90e4a 0x184e5a98c390cbe 0x197c5a943998732) (w 0x2da42ef84dd1672 0x1efa316c5c916e2 0x13d43f1467b80be 0x1a3e2cd88508d0b)) (q (w 0x1752377c82717c1 0x1bbc2eacbf10c32 0x1a0a1a1ca450686 0x16944a1468381de) (w 0x2a845b746ef91ae 0xa3421488568e23 0x138c1d784fb08b6 0x8146c1428d8486)))))) (q (q (q (q (q (w 0x205c1ed809d052a 0x173c5a885e30aaa 0xa3431084d10cf2 0x1c4412182bd11c6) (w 0xa3646f86ef0c6e 0x2d442d28be3118d 0x19fc33e85cf0cbe 0xaf4084837906e2)) (q (w 0x32b444043af8e22 0x90c15e88d7075e 0xa3406588690e22 0x18dc46f86ef0faa) (w 0x12ec04a8778851b 0x173c07280f716a2 0x19fc530865f0376 0x4dc22c897b12d2))) (q (q (w 0xa342ab839f067e 0xaf431b87110486 0x360c55e88c6812b 0x7fa146c8d70b4a) (w 0xde20ffc2bd096a 0x14dc5a843798212 0x10a630983af8a4a 0x32fc63c8bed049d)) (q (w 0x11662e4861f0cc2 0x1f4a22dc5eb0ac1 0x129a292c7d70b4a 0x116430944498892) (w 0x173e05f80f888b3 0x5f22f5c9491781 0x804550466195e6 0x20ac30f8bb88cf3)))) (q (q (q (w 0x17245a9872512de 0x1c9621a88d88e23 0x2aea39bc59d1099 0x10cc5ed47398c12) (w 0x1b2c2c889131222 0x42448a813303e6 0x1dee5318ab68ee7 0xcda3fec3cb0df5)) (q (w 0xdd45b941b5836a 0x145e28b855c866f 0xa641fa4811895a 0x1bd419b83bf104f) (w 0x20142a185411022 0x169c26b433791fe 0xf1c41348318e8e 0xe8c1cf8d56904f))) (q (q (w 0x9ac00e483592de 0x172441a401d816a 0x15f417d84e2906b 0x16ac46a457d8c6e) (w 0x21462df85749077 0x138a42bc21117dd 0x2cc40bf486581de 0x1643ee4893959e)) (q (w 0x16602c892e9163 0x2d6a467c4f311a9 0x13ea273c43309ce 0xbcc5be49158c92) (w 0x2ef446a42f38c56 0x25266bb85ab0ace 0x151431b85c909ae 0xe4c47a48319062))))) (q (q (q (q (w 0x259e3498bce8727 0x1ae2085c10b0b6d 0x4245c245b78772 0x35c06786ac92d3) (w 0x26164088b8e92f3 0x1945c784af0a2d 0x1a9435186bf130a 0x682257c015019a)) (q (w 0x20c433388a515ca 0x21dc07a80f08343 0x145e41188a5100a 0x10f621e871d0dd5) (w 0xfea375c42708bd 0xfee1cf883d0d26 0x319238ec11b1325 0xe4c3f1483d9906))) (q (q (w 0x1f621c9c5450b02 0x68458b4993814a 0x36020d0c54510ee 0x27762c089d38a8a) (w 0x23d24f5c545119d 0x13cc45649f18a8a 0x264c50ec545141b 0x261c5d54a3d8726)) (q (w 0xdc41bf88050a76 0x26042a282e30196 0x192c3c386b7058e 0x29044188567197e) (w 0x27c42798b67038e 0x68431b8a3d0b92 0xe4e35883931326 0x32c4c3c9b30ae9)))) (q (q (q (w 0x2354097868d084e 0x18dc2a2810912d2 0x192c3c386d50ab2 0xe4c4ee85c91482) (w 0x4ca51ec6b10b3e 0x244418785358a6a 0x1df41df871b0daa 0x2e0406b80cf0f0e)) (q (w 0x424163835b0c96 0x28f443d888510da 0x6841c98129021a 0x1b3a086c831042e) (w 0x27740ee8c21084e 0x686086859f1062 0xe4e1a280ef1b0d 0x270a4eec5451159))) (q (q (w 0x30d441889dd0726 0x684086883113e2 0x323c21e8b768727 0x150c2578003099e) (w 0x253c09980151372 0x1e1438d86d51222 0x361432587870efa 0x23b221ec1090b4a)) (q (w 0x151447f843d186a 0xb7c418821713e2 0x21ec0d083931482 0x105c44d410d821a) (w 0x7fc2f385f48343 0x1a4c1008aa11a12 0x68403e89af057a 0x434418833b1b12))))))) (q (q (q (q (q (q (w 0x184c29b84ca8343 0x259c0da85f5093e 0x6d62e482bd0d26 0x6d444d859f1129) (w 0x20c42ac81a109e6 0x19e469141a1821a 0xcd43498c870646 0x15d430c86271486)) (q (w 0x172448a842718b6 0x156431b81a113a6 0x2d220d0c10d1062 0x46454e8b75057a) (w 0xcec10e82091916 0xa9c5d141b589e6 0xfec52141ff8ef6 0x4340d081b5014a))) (q (q (w 0x20bc05241b59062 0x159c51c8c350aea 0x6840da83938b92 0x68608688310c6e) (w 0x23d20dac0090839 0x105e2a2834f869e 0x10f6436859f10cd 0x34e224fc59f0fa5)) (q (w 0x21dc06a864b06fe 0x89c19544af8fc6 0x14de31386191afa 0x12be0e38545095d) (w 0x1b5435b80cb14dd 0x26cc10083710e5e 0x14ec5858bab0f0e 0x1f8c43b88050c96)))) (q (q (q (w 0x2cb2309c61f0c6e 0x18dc4d986810196 0x1adc34686798c3e 0x1a062ac864b0f0e) (w 0x38c29b811d083d 0x14ec40589b31906 0x184c34087eb0aaa 0x30842ba81c7095e)) (q (w 0x109c2798ce518b6 0x6840868637082e 0x105e41889d30b92 0x271463c82010465) (w 0xcbc0ee8b8b072e 0x43441889d3082e 0xe5c50e80a4872f 0x87408c8a9c882f))) (q (q (w 0x353c2f78b12895f 0x164411c8d6b05ee 0x474025803f149e 0x2fbc6448645153a) (w 0xbde104832f05a2 0xbdc0728ccf1ad9 0xc7c19786450c6e 0x322425784fb05ef)) (q (w 0x15643248417063e 0x4341cb81a107da 0x18dc1cb83931062 0x1aa2086c10d1062) (w 0x74c36f869f116e 0x9dc16482cb020e 0xb940978aed05d6 0xdfc06a890d07e6))))) (q (q (q (q (w 0x1e1c35b86d50e5e 0x340c09a41a18c96 0x1b541bf80d50342 0x68632587870d6e) (w 0xc7e69683d91a55 0x25fa1c9c10d1ae5 0x211a1c9c39309d6 0x6942b043979a3a)) (q (w 0xdd6069837487b3 0xcaa20bc9710fc5 0x4346c144af823a 0x184e2758d888a6f) (w 0x2ad455d45378a6e 0x1aac0858b3c8d03 0x42e1dc8c4d0dee 0x1a3625a84bd0011))) (q (q (w 0x1b7e3ae883d1045 0x1a442968459198d 0x231c27987d488b3 0xe4c086859f08b2) (w 0x2f9421447eb8a6e 0x172461982bd12ce 0x1adc33c4429912e 0x192c3fb87870a76)) (q (w 0x71c0ee88690342 0x10a421385751842 0x18dc2cf88c70b92 0x10a62b48217021a) (w 0x10a2417c2c91b1d 0xe4c29b87eb08b2 0xe4c22c85368853 0xe4e086842911b2)))) (q (q (q (w 0xeba214c4a3031d 0x30cc15e8095051a 0x4346938649112e 0xa361e181be812b) (w 0x2204325877d11c6 0x29404a83ed05ee 0x169446386ef0faa 0xe4c08688d71a4e)) (q (w 0x12ba17bc4ef012b 0x9243bd44a38422 0x300c17a82348493 0x178425b859116fe) (w 0x19f43bd81ff18f2 0x298c12482250c6e 0x2ada0ffc6910a5a 0x7fc30b861f12ee))) (q (q (w 0x14b45318249044a 0x19143ff41ff8d22 0x292124c209065e 0xe4c0ff839305ee) (w 0x2542758b33012a 0x54e05e8152812b 0x231c08685ab109d 0x43404541ff821a)) (q (w 0x2540ff8c350726 0xd5c1c9408b8726 0x17241408d7a821b 0x27143488567198e) (w 0x43429680950726 0x22c2968bfb0116 0x2541c9894b012a 0x232c39b88c88117)))))) (q (q (q (q (q (w 0x4363478852812b 0x4342d185a911c9 0x22c5844095812a 0x23440458a4a821b) (w 0x17841d7877a83ff 0x18c1e187730bbe 0x2bec42787d51102 0x13d4052836b0a8a)) (q (w 0xa06086868b012a 0x1b54396875f066d 0x18c08481330da6 0x1a1442e88d5111e) (w 0xdac43d82811b32 0x1a2c27a80a50aae 0xa0604a810d0116 0x1a2c1a184f50149))) (q (q (w 0x43604a810d0502 0x7fe04581ff09da 0x1e541f982551899 0xa0636d86dd0e52) (w 0x2a4217bc1b10ac1 0x1d40ce433781ee 0xd0e3c08b4a833b 0xd5e4378b4b1139)) (q (w 0x2a8a1c9c7990d11 0x1a2c31643af8bbe 0x7d60fa864e895f 0x2ae229bc5bf1695) (w 0x295c223462d8d36 0x193e2c785930bbe 0x163c2c6804d0425 0x4941c78b248427)))) (q (q (q (w 0x2652092ca8714b6 0x134195468f866a 0x1e5627688008e6f 0x1e2a3ccc4ed0fbd) (w 0x2523c5ca11065a 0x2563c580a509d6 0x10223c5c6951422 0xcb41cf81e3190e)) (q (w 0x14b45a947eb95b6 0x19da3c5c6950f16 0x187c3078a110ce6 0x2fec29686950fd6) (w 0x284404a878b0a5a 0x341c49c40958d2a 0x13b4045855907da 0x99c5014095812a))) (q (q (w 0x9404746738aee 0x2132012c17b02f2 0x2520bdc2dd00c2 0x1834496409589de) (w 0x204403183288cef 0x1e2e1c683888653 0x4ba3f5c38d17d1 0x1ab400ac133002a)) (q (w 0x1cac4898a3301fa 0x2b6437b40fd8e4e 0x6e405b46ad84aa 0x20463208aa28fff) (w 0x317a1d1c3a307b5 0x2a044f748318716 0x52c1d9483d83ce 0x444609814110db))))) (q (q (q (q (w 0x22761b183b28223 0x2a9c3258b7b04e9 0x192c3a2892e916f 0x239634e85fc8e8b) (w 0x2c6a496c0cb1985 0x90c10687910522 0x252e19e8bf88f23 0x320a316c1a70c59)) (q (w 0x1f124b3cb750566 0x14dc2bc49718aa2 0xbac17281c70c06 0xb1c2f545378702) (w 0x29940398a9c8bd7 0x87419d8209046e 0x24444958aba843b 0x4bc36686cb131e))) (q (q (w 0xe0441c492b81aa 0xcfc3a58cd09073 0x15ec5d086a693a7 0x11fc37949dd8c5e) (w 0x28461e187bc9407 0x2bda50ec50f0ce1 0x25741864a398796 0x28f62a6851c92bb)) (q (w 0x2ed2399c73301aa 0x1652522c2c70702 0x1d2c5d94a4b8a1e 0x26342074a4f85a2) (w 0x150c3ad4a578812 0x299628a851114c3 0x143c28c8b2709c5 0x180c2ca4a6f8c7e)))) (q (q (q (w 0x219631f886494ef 0x2d8253cc60109d1 0x31341fa4a878c7e 0x2dcc1bb8385152a) (w 0x42409986d30e5a 0x2174452888f00c6 0x255c5f0836b11aa 0x3bc54b43f589e2)) (q (w 0x2a5e06786a29523 0x21ec5578bc10005 0x27cc2384a9d8612 0x31c2238c98f1232) (w 0xd3a4f9c98f1232 0x27cc0e38d811762 0x24641c686710b7e 0x2a8e28c864b0efe))) (q (q (w 0x23b455bc63b16cd 0x71c2df8aa30ada 0x14641c689f30ce2 0x2a8e325877f1232) (w 0x157413b83b914c9 0x2352532c3f707e6 0x146c3ad4ab98b46 0x2afe38e8ce8957b)) (q (w 0x2354560c59b11d9 0x2afc58b4acf89e2 0x2b9627688e3111e 0x20124ccc3471331) (w 0x70c5374aef8a32 0x1d7c532855d0b86 0x1b4c36a87630e5a 0x1a6445281330d9a))))))))) (q (q (q (q (q (q (q (q (w 0x241446188ff144a 0x70e1b8810911c6 0xa8c2e1844f0add 0x1b2c3b1891304ea) (w 0x26dc38281330d9a 0x1a642a088a508c6 0x70c25584ad144a 0x238c48288c311fe)) (q (w 0x22920e1c3710212 0x113e48282758d32 0x158c18781f30639 0x244c10b81c30c0e) (w 0xd1c5b281330d96 0x42446a89050c62 0x158e03389a08387 0xc446268083171d))) (q (q (w 0x1c644a789848107 0x60409f81610106 0x304c28c81210502 0x1b5c1ac8363100a) (w 0x1aac0f98225104a 0x16c11c8bc70d4a 0x134c0e1805100ae 0x15042b1875d0176)) (q (w 0x230c47f8a25057e 0xdc43df81090612 0x18c41a38b65089e 0x1f8c46a88e3120a) (w 0x7540ed81c705e2 0x13b427881dd11da 0x82c4cc4083920a 0x20c4b9875d00ce)))) (q (q (q (w 0x18c41a381db0f7e 0x310c6684083920a 0x26dc49e40bb8602 0x28c2ae851902b6) (w 0x1b4436a86c10ebe 0x32c07a812d100a 0xd1c5b282970176 0x146451240a38c62)) (q (w 0x201436a875f0aba 0x42406580f5025a 0x8e205dc05f0962 0x189c1028a7b0146) (w 0x25cc1808cd10eba 0x2992051c3470c62 0x1b4c36a872d0ebe 0x26dc14f8133144a))) (q (q (w 0x2ec0518371089e 0x42404184b100be 0x23d45a08b6515ca 0x13b446a88e3159e) (w 0x7740ed81d509e2 0x18c446188ff068e 0x241427a87e310ee 0x251c1ce8aee8107)) (q (w 0x299451240a3914a 0x157405189b7053a 0xdc448288c311fe 0x1b543af86d30e5a) (w 0x2dca051c1090266 0x1a642a088a50dea 0x1cb405184ab095a 0x18c08481330da6))))) (q (q (q (q (w 0x13c427688d511c6 0x18c446188ff16ca 0x2c7a051c371120a 0x48648280bb89e2) (w 0x28e42e82f50145 0x1d720adc5a910b9 0x32dc1b284210e12 0x2a4c5278825049e)) (q (w 0x23b40f3856716e2 0x2354178826502b6 0xbec320863109e2 0x1f8c051888f05ea) (w 0x293447140a3920a 0x241417a86310146 0x21742788ab88147 0x241405188f502c3))) (q (q (w 0x70e38e83268147 0x23b45b885e916d1 0x138417c85a916ca 0x13c446a885d0c62) (w 0x1bd2140c4ed11c6 0xca42a083f50a86 0x223c2b28109120e 0xb4c18083330ca2)) (q (w 0x78c5b885e1049e 0x230c47f85a911da 0x235427688e30c62 0x2d04140885d09e2) (w 0xbc63f1816111ea 0xbee25685150ab9 0x15043af85430dea 0x241c09983f50daa)))) (q (q (q (w 0x194444785570212 0x235446188ff0666 0xca627688e309e2 0x178412781e30d65) (w 0xc0431382d30156 0xa0417888050652 0x18c27688e30c62 0x23d442e84f111aa)) (q (w 0x5863f181611682 0x90c12f82690381 0x20c05181608383 0x20e482887709ea) (w 0x14ec483838113e5 0x28e28784cd100a 0x2da40b0c5a311e9 0x7bc0f482690503))) (q (q (w 0x235416f802b09c2 0x2352178c85d09e2 0xa0613484f10502 0x2ac6a081451475) (w 0x20144718ab911ea 0x235403188a5099a 0x15c4216817d0fc6 0x994133828109ba)) (q (w 0xbc427682df03d2 0x71c45284cd100a 0x1f8c27888d500c6 0x35340b0428190ba) (w 0x26cc26886a70b96 0x10bc46a863109c6 0x1efc41988228653 0x1b3400489f514d2)))))) (q (q (q (q (q (w 0x28c29385390e52 0x238c33383810652 0x235403184cd100a 0x14ec41540a38fc6) (w 0x8401380a3120e 0xbc427682df0502 0x71c45284cd100a 0x1f8c27888d500c6)) (q (w 0x13c446a86b310ba 0x35042fa40a390ba 0x1a64134825f0382 0x130a0e0c5270a72) (w 0x70440280d5071a 0x71c08681eb120e 0x235403184ed05be 0x28c42e87e309e2))) (q (q (w 0x241c0528160821b 0x1b344c782eb071a 0x18c16f80d5026a 0x1a6467f41c18fc6) (w 0x272c51481328503 0xce414043298212 0x35045b842818c86 0x149c29c816182c2)) (q (w 0x71c08681c1100a 0x13c446a84ed11c6 0x13440b0410d90ba 0x235442e863109c6) (w 0x66451d416189e2 0x3024132826702fe 0x15d20b0c8e302c2 0x10b44d983398b96)))) (q (q (q (w 0x2bca0b0c63102c2 0x5f40bf84e30a12 0x9141328007005a 0x58455581eb03de) (w 0x18c40e381c1100a 0x2354276885d05be 0x43405182f109e2 0xe043c740a3920a)) (q (w 0x241427a80a2821b 0x58627a89048147 0xdc41c08c951149 0x19bc28a8b8e8383) (w 0x24443cb86a514f2 0xca438386b700ae 0x19dc48381c11396 0x230c47f84e30ae6))) (q (q (w 0x764084861b038e 0x1e5c53c866a8383 0x7be38386b71222 0xdc41c08d111149) (w 0x241c2df81ef1396 0x143c26e853b0aea 0x42430c81c70382 0x35406b88051582)) (q (w 0x238c57580cb019e 0x13c446a843509da 0xb1c5a08631038e 0x706321888f0212) (w 0x7020f7c5271585 0x2baa0e0c7e30c9a 0x1f8c0e382c70212 0x70c67e8322848b))))) (q (q (q (q (w 0x18c44c4888e8387 0xd666af813285e3 0x241a1fac05703fa 0xe6628785150732) (w 0x15743af86b71395 0xca42288b8f0732 0x23fc2cd88ed18da 0x4241fa86a50d56)) (q (w 0x161a1ccc8c3058e 0x2574302876504f2 0x2cec1df83130e2e 0xe64189c10903f6) (w 0x26c21ccc2c7086a 0xefc02b8707162a 0xe0408683291396 0xe6447a80a5120e))) (q (q (w 0x23541a588a50212 0x13b4278865311c6 0x33c06a80d7100a 0x70417882c7048a) (w 0xb7c31881c71186 0x9d40e0c7e3042e 0x91648280a302c2 0x2c52178c4f10a51)) (q (w 0x544dc8399819e 0x424194812f061e 0x2dd438e4421858e 0x223c19e8209197a) (w 0x230c17888f50842 0xe044888913042e 0x9dc14b88ed038e 0x28941c08b9907ee)))) (q (q (q (w 0x1c344c786d30e52 0x9143f181c10e0e 0x241404180a302c2 0x81c2c4875c8843) (w 0xb141bf8327100a 0x70a227c2e705d6 0x1d741718207058a 0x201448385890702)) (q (w 0xcf422780d5037a 0x28920dec1c70c86 0x6f20e1c9cb0702 0x71c0e1888f0e3a) (w 0x201429d8182837b 0xdc41c0837f120e 0x82417888f48307 0x60c17182c50646))) (q (q (w 0x190c19e8c8313b6 0x75c01581c3111e 0x23b421081bd004e 0x9143f181c1038e) (w 0x241404180a302c2 0x2d2c3008aba8307 0x2d1412b8a2500ca 0x2c54351810b0d7e)) (q (w 0x4cc00a80cf1372 0xb1c084830f025e 0x1b4c38389111226 0x9dc35b87970e1a) (w 0x263c39483f307ee 0x1f8c46188ff1396 0x9140e08217038e 0x76455f888f02c2))))))) (q (q (q (q (q (q (w 0x20c051818303be 0x35c6aa4065920a 0xfd45758313019e 0xfbc08482c7086a) (w 0xe0448380a511ea 0x76455f888f00ca 0x23fc122818303be 0xb7c48281c71186)) (q (w 0x20c0b087e30146 0x20e58b88e280cb 0x196032890509da 0x28e02b80370265) (w 0x42e29c85270011 0x60e12e82571219 0x9c483853b02fd 0x272c0f883710716))) (q (q (w 0x201428b80f10332 0x208c12888a5038e 0x3c6186830f1596 0x6f64b982070eb9) (w 0x321c0e0c2491b01 0x1d720e1c1dd03aa 0x2bf442b874b12e6 0x78c0f38567190e)) (q (w 0xcb40e18a7d1aee 0x70e032863f05a2 0x75e275854711c5 0x16ac2b389fb10b9) (w 0x208c0eb88d5069e 0x159c42542458e3a 0x35dc19a89ae85e3 0x12401f804b05e2)))) (q (q (q (w 0xb5c3318d5c8843 0x2e542e5824f1586 0x19145f588d515fa 0x35dc64385ab0ace) (w 0x77c0f2811f10ba 0x18ec2108245005a 0x1445e542458252 0x360419a8209135e)) (q (w 0x91607d824514fa 0x12c64880c30eb9 0x76419a8c0d190e 0x3541c682ea8187) (w 0x27cc3e2866c8843 0x222447a444f9232 0x12642278afd0596 0x18244d9839109d2))) (q (q (w 0xb8c28788050c06 0x1adc4f989110842 0x192c3c3877f0efa 0x230c009802d0056) (w 0x3ec0458907038e 0x70c122837110ee 0x1264227445180ca 0xb2c06b84e91112)) (q (w 0xb8c17586030c12 0x1dfc3be86b71222 0x30c47a864b0f0e 0x99422881f103d2) (w 0x70c43b824506e2 0x241c0e388c301f6 0x2c5a061c0650116 0x151c55841c38332))))) (q (q (q (q (w 0x278447181c3080a 0x201419a8309057a 0x192c3c386b70842 0x71c045890710ee) (w 0x99465c83908387 0x108440283350386 0x21dc32587870d6e 0x70e0e3808b120e)) (q (w 0x18ec4d988510cd9 0x302428786030196 0x27cc17182eb03d6 0x1dfc48c837104ca) (w 0x21dc32587870d6e 0x7ae0e3808b120e 0x208c3df81031411 0x93a0d7c199035e))) (q (q (w 0x151c4118143172e 0x14bc29c88e31586 0xac0ba817f0a0e 0x9166028c8703d2) (w 0x9343a287dd0b59 0x2be43df805d1412 0x2b0c2a384951046 0x141c297853911c6)) (q (w 0x230c47f890b02fe 0x20140d78785129e 0x22c48386b70842 0x192c3c386d5038e) (w 0x309c42e444f84be 0x2ac4049819088a3 0x131446a44959046 0x14403188e30172)))) (q (q (q (w 0x6040818131162e 0x1d7422887bf092a 0x113c065802b01c6 0x7ac0d7824504be) (w 0x20140e1885d180a 0x1e1c36a86b70842 0x241c0e388770c96 0x35da0d7c3090116)) (q (w 0x4bc0658cb30c8a 0x70e196863f0206 0xc245588a9b1aed 0x70a0f5c1af065a) (w 0x70e0d781eb173e 0x2654190874b0379 0x70c0ea81db190e 0x30c0d7863f065a))) (q (q (w 0x82c6c040c380ca 0x319c45641af83ba 0x1d740ee8065035e 0x76c19f863f12e6) (w 0x178422b8590835f 0x36041128bc7037b 0x6bc3a5838f115a 0x1940ee81d5067e)) (q (w 0x70e13d8534835f 0x1b544888bc1061e 0x1e1c3be80cf0e36 0x424461864b1302) (w 0xdec5708217058e 0x9ec06780d70716 0x2f04187896d1396 0x230c47f871b0d6e)))))) (q (q (q (q (q (w 0xb1c084808b120e 0x9163d385fa83d7 0x21dc0e381eb1735 0x194061888f035e) (w 0x7ae1bd81f4835f 0x272c41880cf01ae 0x1c6c35b830f12da 0x23fc43b8b9b058e)) (q (w 0x22c48381c71186 0x2a1a0fac85d0212 0x1a422f425f8a3e 0x17a42c8438f8886) (w 0xc3c205843303e6 0x68c1ed8a7906e2 0x208c3358671185e 0x1d7426981d714de))) (q (q (w 0x1efc57a84c7071e 0x16fc27588e31412 0x79c2b384270aea 0x16ac53e88d503c6) (w 0x42404589071aee 0x1b5438d863f10ba 0x24443bf89190f0e 0x113e0fa864b0efa)) (q (w 0x1efa1c7c4c7071d 0x305a1c7c38f1412 0x6bc22744518932 0x30e03280c3111e) (w 0x6be5be83711439 0x1d7426980e512e6 0x109c5f5838f0b7e 0x1b546bb8a7d03ce)))) (q (q (q (w 0x192c3bf89190f0e 0xd54084808b120e 0xc2406186490252 0x19410b81f50c7e) (w 0xd5637e87c483eb 0x7d603281f51075 0x22b21c7c2c71071 0x22941c7887703ba)) (q (w 0x19404589070186 0x113e0fa885d038e 0x140c53c8c1d08a1 0x19c4336847d0c02) (w 0x24443bf89190ad6 0x17fc2b744518efa 0x359c64644958cda 0xee418786b90dce))) (q (q (w 0x12ae084830d077e 0xe142e184510929 0x1e1c36a871b0956 0x24443bf89190ec6) (w 0x1664084864b0efa 0x1d6c62688b688a3 0x1d9c23e83850dea 0x23fc617866d0ade)) (q (w 0x1dfc48c87631186 0xe3c43b81dd11da 0x180c0fa885d038e 0x13a424c82cd0c0e) (w 0x1df448881090c12 0x229404589070c96 0x239223ec0650186 0x8b427588e31402))))) (q (q (q (q (w 0xe1c40280f50602 0x229448383710cd2 0x8b62df88770c7e 0x1bf424ac3bf116d) (w 0x170c11685950f8a 0xb34274849908fa 0x114416286030c12 0x244432488c311fe)) (q (w 0x192c3c2894f0efa 0x21dc0ee88ed0212 0x241c06188a5071e 0x21740e380650116) (w 0x7d6227844b03ea 0x32c0728d0d0dbd 0x27dc124422d865e 0x8b424483711b02))) (q (q (w 0x21dc31f81d503b6 0x192c3c386d50e5e 0xa8a124c569114a 0x1aac380810700a6) (w 0xfcc13b86fb0d72 0xbac06b805387ee 0x9241c082cb0592 0x71c46188ff10ba)) (q (w 0x1e1c35b86d50e5e 0x229404589070c96 0x22c48385c30b4e 0x7d444780650186) (w 0x85c31d89488493 0x23b42df80650547 0x153c1eb444f8492 0x9dc37d86b90e3e)))) (q (q (q (w 0x11fc0c183f707e6 0x21dc1c082c913e6 0x23b4227885d03ba 0x71c46188ff0492) (w 0x192c3c3872f0efe 0x30c452808b120e 0x2b0a124c1f500ca 0xf5e5ca85cb150e)) (q (w 0x159c46a82a3084e 0x35dc2d58a7d0c8a 0x18fc07a848910ba 0xdc41c38877100a) (w 0x30bc3368b4b0a1e 0x1dfc48c86030492 0x229404589070c96 0x7d444780650186))) (q (q (w 0x23542b983d68493 0x16ac15186450ace 0x7ba1ebc85d1aee 0x159c46a8b950b96) (w 0x16ac15183d70c8a 0x122442e8a7d1aee 0xdc41c3880501ea 0x21dc31f81f5111e)) (q (w 0x241c0e382491072 0x19406188a50116 0x209438e8ca083df 0x24321ebc32f03b6) (w 0x19406188a503de 0x113e0f18a7c83df 0x16fc42e82a314f9 0x7060ee81c08547)))))))) (q (q (q (q (q (w 0x223a1ebc2d107ad 0x1efc0cb81f51512 0x22940f7885d0542 0x79c53e44518186) (w 0x1c74227845088fb 0x21dc0fa888f08fa 0x241c0e382491072 0x30c45280650116)) (q (w 0x18c0eb88d4889f 0x2174227882314d2 0x19432587870daa 0x23d40288bc683af) (w 0x2094411859914d2 0x77419783d711da 0x192c3c386d503ae 0x92441c887705a2))) (q (q (w 0x22940458907038e 0x7d444780650186 0xfcc1db81c083af 0x70632587870e5e) (w 0x217402a80d31529 0x29a41dd8d0d0382 0x1b5439788c311fe 0x241c1c3864b0f0e)) (q (w 0x904151865a80ab 0x246447f885d053a 0xe1c1f982770efe 0x15432587870e5e) (w 0x241c0e3883910ee 0x304a0e0c08b111e 0x1d7424482a3913a 0x76c632822d0e3a)))) (q (q (q (w 0x208c0e0832f03aa 0xe1c1f983b700aa 0x18fc0f781d7100a 0x223c124883910ee) (w 0x1e1c39786d503ea 0x71c06188a50c96 0x156032808b120e 0x76c24481110eb9)) (q (w 0x22c43b841703aa 0x30e02a87e300ca 0x180c12081830cd9 0x60406188390592) (w 0x24641f681c711fe 0x260c48682770efe 0x1cbc1f983b7111e 0x22c483864b0f0e))) (q (q (w 0x30e02a87e300ca 0x95c23f854f0df5 0x23fc301866d0b2a 0x192c3bf89191186) (w 0x26b4151875c8223 0xb440ea81db1522 0xeec088883910ee 0xcec4c180c31046)) (q (w 0x1543f181c7111e 0x9dc1db815707da 0x192c3c3872f07e6 0x22c4838387121a) (w 0x77450640c380ca 0x1f8c0e3838f10ee 0x194045890700aa 0xb2408888228383))))) (q (q (q (w 0xc9443b81171072 0xcec30686150c7e 0x9dc0e0888f0186 0x1e1c39783f3076e) (w 0x1f8c0e3864b121a 0x22c483838700aa 0x11ec25940c380ca 0x1964338855d0a86)) (q (w 0x165448c894f0542 0x14643bf8785121a 0x112c27588e30c96 0xe1c42e88c311fe) (w 0x21da088c08b120e 0x44441d41c1871e 0x30e03280c310ba 0x1dc03c883b10b9))) (q (q (w 0x21742d588ce80f3 0x143c06f8b168223 0x4e447184b10aba 0x192c3c2894f09de) (w 0x1f403588d50eba 0x8403c87bf0222 0x2c5c0ca80de80f3 0x37e258855d0a1e)) (q (w 0x37c09cc4ef11c5 0x233c3258785129e 0x75e277808281bf 0x325c44783450381) (w 0x1d740eb81950fce 0x22c48381c701be 0xdf81d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,153933305790469),(14,515044718533180521813973803150),(15,3456759802112509794809503356645026060241616900),(18,544755279439118145865691381904),(29,124824173590529663033212935),(34,113260906021007),(41,3568500365629460897859111363821633588982595588),(42,11073994777),(44,1261037035473543173),(48,900803498021822473),(50,11073994872),(60,6088132693587483672697),(65,15033679998),(69,2072697),(72,77380587377133459514589332),(74,139103321989303),(81,1261048030455603207),(82,139103724535960),(83,9335092931777203183641),(85,1121527164602957921),(87,53199193144132843315757192),(89,62870636581021727692275848),(93,136897654202409),(97,90718165540893),(99,41875671944170399535920279178701938843),(105,14942159953224739758086),(110,1139516820879220884),(111,3428135790686080195242980574502929),(115,55616823422432118175875205),(116,6789217066326187810969),(120,1900524964464185687976537225595211572034175697833410396182),(126,1012731970867714610003559235590),(128,11437229051169768464409),(133,121509860581509),(134,4611978786491584626724),(136,92369245421689),(138,716156463525953662),(143,86871620378757),(144,69277286441001),(146,77379554359465331779698847),(147,100066162565253),(149,1932057985513848840),(155,1008912431551160473),(156,10268688480),(168,9039945028248259469462),(169,1033125767164584837124),(173,92367433277513),(175,10367484533577781297172),(176,10268688504),(181,1071983720276615343),(189,7379454317793766481929),(193,66527768879149),(206,7416419876731310383237),(208,36573695684920389966995481),(215,940903648608599784840481448044),(218,8043730788922128744582),(222,1040442026586587273),(223,124830113842996193391992857),(225,31243054494587022070383069002168034681112586502148),(226,11363649245956488470569),(228,123155772334108),(233,10773348923201055662084),(245,170158797070203461017491916287379673071620),(251,86871620182040),(255,139103523373224),(265,74357719596934550942761128),(270,1040432130579267737),(271,100615985537171),(272,123707138310196),(274,1040433780048076967),(277,1711437685778645052),(286,122113314269300151913250857),(288,311992928758686608703401328670),(290,633897239723795456716820496518),(291,1860043276456370198),(293,2150079032935904534211003999731716),(294,1585335794821341201),(295,12483674284),(298,14020966716625669070893),(303,1013430325836423316),(305,75264155684696199169122455),(312,123155906551904),(314,141303955308608),(320,136904567169207),(322,62871780369240584889786503),(325,74357461319985226751139983),(326,124830113842996193593319449),(327,1026944422313402422),(342,7674633752569565028488),(346,548888),(348,1153060606787821713),(349,3914970574576477838235238428475524),(353,100617461989529),(366,756683907134595081),(372,609138741169542754876534358150),(374,16912449633),(376,1040457421293019302),(377,41543364945225077852526002025551798437),(379,9445746396615687774353),(381,1585335794821341257),(382,846777897163456660),(387,9335178535360133865692),(393,31132422692011236290584601),(394,15790975927630359339028),(395,1396146124611698710),(396,69822513563232643100893320),(398,9187519004479516360838),(399,69822587354720234819076232),(400,855785096552431766),(404,2213857015964125831176),(411,1031425481885761669),(412,1099004218328064196),(417,13909408048607880814645),(423,126457259999353),(426,269902968529878402369826701356),(427,114855037223830736656498795),(428,2029367048981818032136),(429,36573769426860688531464212),(430,126035017979635242799349786),(437,140754199961781),(442,2150098845719558013830939430526982),(444,270246217768968212),(449,869295894495019172),(452,270246217769000985),(455,4612230989720119058468),(456,106115557081245),(457,1445725307562475582),(459,8301791526421677801502),(460,16948995716527066676862577939511820292),(465,1139516821416157343),(467,103915996954781),(470,136352864862305),(471,1108012517295775942),(474,1135011022027219100),(477,1441220604597854239),(492,9445746396615687790737),(493,106115691282591),(500,609140250887782074883392061588),(501,105015575683230),(503,16711139400),(506,31132533327436931817193479),(508,1153045213423599773),(509,1139516820879220905),(512,7121267464103569645718),(513,1026943868463743049),(520,80273342496835),(521,285874654179276370493265493027395410252429997002244100),(522,991299),(524,108311694327940),(525,109411205955716),(526,116008275722372),(527,124804368744580),(528,11363757328497979400217),(529,33551602663459632861003820),(532,7637848367305944457370),(533,1031448572972146821),(536,1026932878649892996),(540,32040334654432609967423492),(541,127001042673703),(542,1035937877538578484),(543,84120760483881),(547,113263121064070),(548,71939572706206877658235014),(553,73751596286481079238762665),(554,8523265057949247438998),(556,139103590686889),(557,9445809456357461164192),(561,15053020595190753755202),(563,112709740839044),(565,6789226069127060463679),(566,113809252466820),(568,126035128835757662777286697),(569,120406322233476),(570,103374594873658707395420182),(571,9150485859658302169097),(577,8264857501485405077600),(578,9445868003702573760684),(579,139102919057565),(581,1067478469435760787),(582,9297861653862831333392),(583,136905774383158),(586,544971292731105302),(591,900803496478826520),(593,74357461157846294518292615),(599,1139547610426417249),(614,2398315440155648008200),(619,11275083816),(621,16711581748),(626,8120721463),(627,10331113540513914478617),(635,1387177408666705956),(642,138555311235258),(658,1026930676404789272),(665,1013431426018943123),(667,940927525594490895379565289492),(670,46525048821673617330527434279240220676),(681,828761849185247365),(700,129757741613220),(702,5192923327529778987905855465693365),(703,1153060609606557853),(712,130857387475110),(714,563017031751532604),(715,100066161532951),(729,227056332455986),(731,118780872779649556926545964),(732,119687567144360528807575596),(733,32947139744644019507281964),(734,12130544221903226470881691335905116169),(739,1639370194458083372),(743,6641530511650326749316),(744,1121526064957112541),(745,9335151505515361181897),(746,139104932896952),(747,1135037413527748780),(750,1648378493358686254),(754,591805161882311353947127013526),(755,131407076245678),(757,2287666511357753368596),(773,1878068121399869459),(777,126459139858553),(788,5192910944804508079759049199165560),(790,1013416031312748703),(794,139104932913336),(807,609136323133318982494751965350),(816,36558191927280464109599749622318907532),(818,138555311210682),(825,73753182891143742128193677),(826,1387141674538803220),(828,762647537465770515498914979876),(829,648587620473053193),(831,1153060608667254972),(832,103374595022287392314155030),(833,9002880406064584867993),(834,16711139352),(838,119860794826885),(839,7121298996998146695318),(847,1751936540138848260),(848,3481897),(850,1787965337157812228),(851,1121526064957112516),(852,1751958533056086060),(853,1823994134176776196),(854,980563370873363782899528638510),(855,7748447747163028619411),(856,12080390196),(857,125352781881385),(858,2891897),(859,3547445),(860,1769972931565568044),(861,1098999269451923477),(862,178283314408939000453610389508),(866,3252501),(867,1026918033095172228),(868,3318037),(871,13422567496),(873,3514649),(874,3547417),(876,3318043),(877,3416349),(878,3514653),(880,3219749),(881,3252517),(884,3252519),(885,1031438677367636104),(886,4686035995257544867895),(887,1026943870611431520),(888,1121526065091354845),(889,262472305979671133941301526556),(890,14942340130748496445506),(891,1783483730447679532),(892,3252551),(893,1819512527466643500),(894,1842030525603495980),(895,1176501089039917271056484411686916),(897,38385793119740276307787798),(900,9224480056518695641235),(901,66499000599473590939918484),(903,7342659926432953974919),(904,77380587629368027217887400),(906,4686022490505305563183),(909,3547447),(910,824246153117728894),(913,8522967785731103580185),(914,1035951066040574023),(919,3547457),(920,8301827554674377588872),(921,1002769818758124525847165739029),(922,80273342496875),(923,74356280566225577106915463),(924,1540287702308904982),(925,756685010740740136),(926,274854729019115366590001463342),(927,14610298737421724516418),(928,1026900988382969956),(929,900800198816596040),(931,15301640289),(932,3449175),(933,106115557138606),(934,51177306242105847302383458256748167174),(935,864771401797632064),(937,51177428023221085793878941840464576518),(938,1134987379439861884),(940,207259619721224),(941,262470492037476332793191841836),(942,80273342496894),(944,819735405523927094),(948,269902968788186869195566759980),(951,1035908187637710950),(953,8781690544688220807176),(954,684627416702812184),(955,105015844151468),(956,1008886589873487968),(957,1153060607593193646),(960,3121529),(961,720663361554112654),(964,657604719426961424),(965,562980193548083225),(968,1040432681274695830),(970,123705528090652),(972,123705259655192),(973,125357748330537),(976,51177427936563469212387987540404125700),(977,725166955476254736),(978,633901773675207332047424520352),(984,51177427936563469212387987541813526534),(990,115457101791187840623108118),(994,1837528577592639554),(999,126459139391609),(1000,1261038133911388168),(1006,1842008533156159492),(1013,11363757329598631878681),(1016,1031430430090764457),(1017,1117012568181407864),(1022,122106193731488467680346156),(1023,68009752068149049088393352),(1027,1153027619761332384),(1032,1121527164602982598),(1033,711649014467035166),(1038,15100526664),(1042,828761849185288349),(1043,1441221704109383721),(1044,633901773084911518939671339176),(1046,1130537661654139028),(1047,6247229765882245932743214602797062),(1049,623989487800123290906336002184),(1050,77380587606841782139625640),(1051,4219216619733235869011128433573952),(1052,4612230989719984816164),(1054,1031425481885515909),(1055,616568497025452864129841119367),(1056,981897982156251301),(1061,1040455772025577638),(1074,990907379897245849),(1078,623979815212817127169307402387),(1080,1261030437329993735),(1085,1491011),(1086,68915560930593840873668740),(1097,40546078805583637217761843343254593684),(1103,15237452008780970213426),(1108,16710901832),(1110,125357748371577),(1112,15089733912411485954057),(1114,1026930678418055222),(1116,14020088513049668362285),(1117,810733703222796349),(1119,1116972980930379896),(1120,1026930678283837492),(1122,1135032463845720185),(1127,10268688456),(1134,860257356205727854),(1139,1711436585125765173),(1143,118479379190005248588890142),(1148,869283245211238428),(1150,93695846661227923003334678),(1152,1711436585125814331),(1156,4612230989720118878237),(1157,6383316631413488566420),(1158,66524816048176),(1159,153934379556871),(1160,3383639),(1161,3383607),(1162,123158725329017),(1163,2287643992258225815572),(1164,3416445),(1165,4612172460519632535612),(1166,130857387319462),(1167,1396183508611162134),(1168,1396149973036736534),(1169,6752319063033396625460),(1170,3383679),(1171,11363464594523139842073),(1172,106115355779241),(1173,31132533372474577626800150),(1174,153941627559961),(1175,1261037034399662085),(1176,9445854496202427998377),(1177,8053653528),(1178,98966314745908),(1179,572025880273862718),(1180,9150310206077084893214),(1181,4612235516959917588540),(1183,869283249036984350),(1184,123155570753608),(1185,10268442696),(1186,3121461),(1189,9187518980837935972488),(1190,833201119059836952),(1191,3514721),(1192,3579082725450198777904),(1193,9076897086833086128283),(1194,9076838540037124972679),(1195,1153058410314768553),(1196,1026943868463800416),(1197,869283249036443676),(1199,8301899612812734611484),(1200,9298023808193998979227),(1201,84122639171612),(1202,1112492474403037332),(1203,57732997112669319889936517),(1204,1261038135790510105),(1205,5866771765253798805646),(1206,1387138925356941332),(1207,1153060608197492924),(1208,1837538474271154242),(1209,1098981675520925843),(1210,8117513258868225253510),(1211,1108012517094187174),(1212,15089733919008555704326),(1213,9445872513898734166197),(1214,3088693),(1215,126457260343417),(1216,544965795038658580),(1219,9003074083391167561876),(1220,1153058410180567209),(1221,833250047327371304),(1222,105015844151461),(1223,3416373),(1224,66497856833787026402869381),(1225,1139509671972618264),(1227,1031430429688012936),(1229,3448953),(1230,77378373745326616365760657),(1231,1153060608801546448),(1233,131407076188334),(1234,7637807818416556523665),(1235,869294245496037512),(1236,38387305824817962178428972),(1237,8522967785731304906777),(1238,689133764974985270),(1239,869295894495019144),(1241,124809335308436),(1242,1391681012522254396),(1243,2398346971949840908296),(1245,4686035995257544884284),(1246,125909249630372),(1247,74357940935341590908985522),(1248,9076897086833690108082),(1249,10201341976),(1250,139100905971886),(1251,15033876534),(1252,1121500773102297238),(1253,1387141674270367780),(1254,262474118076930293647676858374),(1255,12618969100788416430102),(1256,1396149973036736550),(1257,9002880402215824334996),(1258,77378373745322217581052063),(1259,125907303022726),(1260,188021186387990),(1262,75264081897717705106325636),(1263,1711437685778513980),(1264,1013416031379972253),(1265,9445602257235134111805),(1266,8117414157133750182035),(1267,176480810377236),(1268,140754200477880),(1269,10268450888),(1270,833265998501306502),(1271,125909249327237),(1272,15435874401),(1273,15385147558008749203492),(1274,1441187618913329169),(1276,5111771392894879038909064716451988),(1277,8523413685533043662982),(1278,9445602261634255151261),(1279,1008916275814727721),(1281,269902968640626434001976442908),(1282,75868175800576053846638739),(1283,55314776489014043176312982),(1284,1261030437330010129),(1285,138555176222816),(1286,125354594254969),(1287,75264709141078651300274302),(1288,115457101791187840824434710),(1289,9002857885867559002276),(1290,8523301086745796616327),(1291,15385147558008749203476),(1292,58337681405931764137058449),(1293,208924121587804),(1295,15033958464),(1296,14905541226988472623148),(1297,648587622084124745),(1298,141303955308668),(1299,9224362949183414722717),(1300,2531609),(1301,9002839869819446468756),(1302,1139547611432755369),(1303,1139534415548113041),(1304,1396151622304055327),(1305,3449113),(1306,15033860148),(1307,1441220604597764125),(1308,1720444884026351671),(1309,10604232801),(1310,12839505885237323857948),(1311,13023964316573926596628),(1312,12214607926),(1313,12885696576),(1314,4611978786491718869014),(1315,9445602263833815277713),(1316,1157563659410440256),(1317,995364245313888316),(1320,1121523316176773159),(1321,900799093062967305),(1322,73752887558569537844977832),(1323,77378373745327715944538272),(1324,188021186174995),(1325,9445602263833815285919),(1326,1026940575633997924),(1327,869283247291613212),(1328,262472608100382516163276816428),(1329,1153060607593193645),(1330,479170744280076426255537805137890456821804),(1331,74356059178275094828253334),(1332,153933708468232),(1333,9002857885867424759941),(1334,75564874335441879278280861),(1335,63475837468670134038831197),(1336,6936804533563976507539),(1337,66497856896837421320347796),(1338,126457259958313),(1339,563016480049299507),(1340,188024743313430),(1341,1108012517093875847),(1342,125355600887929),(1343,1022420481855627428),(1344,1022418282630906004),(1345,207264452149328),(1346,8523224525002509566087),(1347,990912327699570836),(1349,62871559003799854343397511),(1350,9298023808193663434908),(1351,136354475270264),(1354,14905446628855839596585),(1355,118779396986059571631013892),(1356,8523251547150365376687),(1358,767541564736407759832586698756),(1359,1099004218328064201),(1360,139101174472878),(1361,4649142523055191793693),(1362,1720444885033402430),(1363,66524816064560),(1364,9297978754048064987190),(1365,125355601207437),(1366,14647012062339038109700),(1367,170428463505427),(1369,9002880406064719110308),(1370,1396161518378606614),(1371,129757876101284),(1372,109959619338281),(1374,20771337599841348607198328976205774877),(1376,125352782127177),(1377,119860593524862),(1378,62871559003799854209179781),(1379,9076667383459068944534),(1380,208924121587772),(1382,170427993604115),(1384,208915598762076),(1385,1711436584052031547),(1386,115464222261428487545389103),(1387,5030641754480161663230886806749332),(1388,1711436584052072507),(1389,1139516820879220900),(1390,123707944009792),(1391,900805695501574172),(1392,3456759802610970293228846808983953707041439748),(1393,123158188253248),(1395,1441221708136063035),(1396,108312969494662),(1398,11807303351597028188180),(1400,9297974246605583335548),(1402,106114751381520),(1405,136904230830152),(1406,127008761110703),(1407,77378373745326066475860127),(1408,9150287690829337731133),(1409,210560839303228),(1410,2398355985746165415956),(1411,1117016410699898921),(1414,16644833400),(1415,9445602264933595340945),(1418,252559716987521837668862312452),(1419,1294433),(1420,1108012515215138985),(1424,1153060608667033757),(1425,15033761832),(1426,12953534641),(1428,1071983720276615337),(1429,4538191810197216223254),(1431,4612172460518827065373),(1433,125357748715641),(1434,8412548563055132721192),(1435,1067478469435760772),(1436,125908712800453),(1439,114859316868455835258814484),(1440,136905774579814),(1441,1035951067718484009),(1442,1441187618913361937),(1443,74356059178275094828277929),(1444,1026930679089143872),(1445,14020088513050138124341),(1446,1135033558257049673),(1447,1747456585514975276),(1448,1008926177124515936),(1449,1153060609606852828),(1450,73752592446671712483852420),(1451,125907236061293),(1452,1153047412648550576),(1454,62871780364728738858016904),(1455,8449491592453157101716),(1457,1099004218327867565),(1458,1153058410180960440),(1460,1121526065091354820),(1461,6752265023136403062824),(1462,9187519006128649724039),(1464,1121527164602982497),(1467,1540276157235519513),(1470,1031445275041407124),(1471,69823067042124295463862441),(1472,544969643463712790),(1473,75566940623003906559590578),(1475,1031424932129874068),(1476,15033425987),(1477,1031427681043259561),(1479,1783483733065171010),(1480,1099004218327728277),(1482,1108012517094449353),(1483,7637807826662960914582),(1484,1441220604597878837),(1485,3539065),(1486,8449437547607555735699),(1487,2302073),(1489,1153048512159940783),(1490,1013430876397641888),(1492,8523224525002509721750),(1494,990907379897245829),(1495,127008962584740),(1498,2398355985748178911254),(1499,139103590695076),(1501,1261048029516054545),(1503,1387141674270367764),(1504,1396149973036736537),(1505,1099004218327802020),(1506,58337607600936672474423449),(1507,1040432680737775752),(1508,1441220604597878813),(1509,66522131382280),(1510,1153045213624926365),(1513,1099005318040944804),(1514,11437553318590417354774),(1515,11437553318590417379350),(1516,11437553318590417379353),(1518,9002898418264071094436),(1519,7563957791726800871560),(1520,1153058410314866869),(1521,1153035317550645423),(1523,8523220015354763010198),(1525,1099008066954502340),(1527,8523251547150365376678),(1529,9076626847212990808211),(1530,8449559153044570308740),(1533,1139536614907412668),(1534,1697895546586849305),(1535,1139516820879220889),(1538,98967322140813),(1541,1108016365720846471),(1542,1040457421293019305),(1545,99516138307731),(1546,262473513614020486333089488900),(1548,9445804952208077619345),(1549,15385147558008279416877),(1550,1697902143186812935),(1552,139103590449316),(1554,11437553343879184695318),(1555,1261030437329993745),(1556,1711437685778645084),(1557,60151143895302906341220487),(1559,1711436585126035507),(1560,7121289988698641997972),(1563,11363433064927097757716),(1567,807160482324201356930176049158),(1568,455610296950653330972958179352),(1570,869283245211238424),(1571,11474446838077608960055),(1572,981897982156111924),(1573,7010591510957521100935),(1574,14905446628856175190060),(1576,1135026966690889852),(1577,1035947774888738918),(1579,7121294493398921978023),(1580,1099004218327802025),(1581,125907236135081),(1582,9335065917328211648672),(1584,981897982156013608),(1588,14020088505352482988085),(1589,1387176309222187044),(1590,14905446628856040955950),(1591,6198808639032118452264),(1594,1540276157436846087),(1595,1040457421158785193),(1596,12483698857),(1597,783720903834050715),(1601,105015642783903),(1603,106115691372716),(1605,8523296583146639007894),(1606,10847144917140509089798),(1607,11438305440069153259539),(1608,8523251547150365376681),(1609,9076820505846466666662),(1612,9445872510600199127197),(1614,7121271975399979548807),(1615,8264965591174996852832),(1617,7674777890300112208007),(1619,11363685274753373192237),(1620,1139534415548506272),(1621,141302344679488),(1624,9150409306713055330424),(1626,9076667382909313130665),(1629,1261048029516038151),(1630,1121523313090568342),(1632,9150301217023463555192),(1633,153935319080980),(1634,9150337241971252297848),(1635,1139548160047980764),(1636,32040113230447829554610180),(1640,73751411801025943365296276),(1641,77379554359465331444195487),(1643,2576175537620723238057645366001710),(1644,14093884496541143916583),(1645,9150657026134043983974),(1646,125907840344228),(1647,9076838540036319576233),(1648,9335183040058936885417),(1653,135805055565988),(1654,122113314269300151913250860),(1655,3456787025698743909333700374361388492098052118),(1657,131405062922377),(1658,8523220018653901873302),(1659,2398355985746165399560),(1660,1153058409173934249),(1661,66499000473372251483439244),(1664,69823804916390844010201257),(1666,16643981409),(1670,153933708468244),(1671,1099004218327990309),(1674,1950091627557322772),(1675,1153060606788083888),(1676,1391626030229389320),(1681,9445872502352587006140),(1682,1026943868463743017),(1683,1026943871618064480),(1687,1026919682362253364),(1688,125352782274601),(1689,4056937535863762914952321812267145),(1690,981897982156275784),(1695,9445872502352050094257),(1696,1076487319165960318),(1697,1261048029516038161),(1700,633899053297005844492358942888),(1701,73753182891143742128267432),(1704,71635791567149200395419796),(1712,11363433067675876753413),(1713,9445746396615687790749),(1714,9445746396615620690065),(1715,103374595819414628270784519),(1716,1445685718633594887),(1721,1035951070872805472),(1722,1035920283473485848),(1723,126455112515705),(1726,1022421581367271574),(1727,73753182900152591254454440),(1729,1035953273654157408),(1730,66522131382292),(1732,126459139653753),(1733,124809201172684),(1738,1646712),(1739,15100526712),(1741,136902620217416),(1743,1026943866785833001),(1750,10469777436),(1751,136354542321736),(1753,66522534060052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2724715 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c14d824b05d5 0x243435b82c90596 0xe0432587871072 0x37c00981db10ee) (w 0x1f8c48381c711fe 0x2014032808b00aa 0xcec62040138186 0x13bc471838f111e)) (q (w 0x241c0e381db10ee 0x19403c80eb0116 0x1f8c00987bf0352 0x37e061880500aa) (w 0x223c4d6833b0275 0x13bc08a80828383 0xe3c43b83450276 0x37c0e0808b120e))) (q (q (w 0x71c00987bf0352 0x30c402807901d6 0x4e03280550fc6 0x111410785e50b21) (w 0x15c459c862b0c8e 0xab206fc63b09b2 0x172c561808f0976 0x18ec06f89868353)) (q (w 0x1d74332824f0352 0x4540a081450286 0xcc417785471046 0x301413388e307da) (w 0x28ea06fc0eb1556 0x37c0bc4115822a 0x45409d8c0505ea 0xec206fc0eb11c6)))) (q (q (q (w 0x5fc1b1826505ea 0x4ec1f680df02ee 0x37e07588e3022a 0x264419816912d5) (w 0x2b0c41184b10f7e 0x14e429385470aba 0x13cc46a80df0a1e 0x37e27788e3022a)) (q (w 0x20e0d681950105 0x93c14b80af0f7d 0xdc4132890d13ea 0x1cbc0bb817f06c6) (w 0x1efa057c64b0f0e 0x2743ad80b1049a 0x2c646188ff04e6 0x21dc476838108e1))) (q (q (w 0x21da0cac1e103ca 0x5d41b8839513e6 0x2c40ca824f0286 0x2b0c2a085430952) (w 0x149c12a8ad90aba 0x208c057850f0a72 0x1e1c39781c70a8e 0x1e144a7877f1232)) (q (w 0x9c04589070c96 0x253c04180df0272 0x4c42e864b0f0a 0x30c40280eb00f2) (w 0x22c02a87e30c92 0x4443f1401380ca 0x25840bf402780aa 0x11541a7407982ee))))) (q (q (q (q (w 0xd244d688ad03b2 0x77c4564083911e 0x1f8a041c4f30106 0x20a057c05509de) (w 0x272a041c1270612 0x45c44782c701e2 0x4540ef80830302 0x1c6c0e388ff01f6)) (q (w 0x201407587870d6e 0x192c09b88771546 0x2294471808b120e 0x272c1b882ba8107) (w 0x10040a0888f1216 0x1ac3ae8b17038e 0x20c073813b0452 0x1adc40280eb0356))) (q (q (w 0x192c43b87871546 0xd2405788e3026e 0x1f8c032808b120e 0x9c00988a500aa) (w 0x18bc5e9401380ca 0x1adc48c8536804f 0xe0a02ac7870efe 0x283c4084065867e)) (q (w 0x14fa041c5671682 0x282057c46508de 0x2cac49d40a18526 0x30e2608d168163) (w 0x121206fc3910815 0x39e1c883a10bc2 0x3c652d82ab0721 0x27b2088c9fd0332)))) (q (q (q (w 0x4562c6858f009a 0x45e1558aa11a7d 0x258a093c2db0191 0x172c5f5413982ae) (w 0x192a0d4cb39032b 0x1d6432541ad9506 0x28625280a08383 0x75e02d80570d49)) (q (w 0x16520f2c1df1379 0x157c43441ef86e2 0x8a61e1868883eb 0x7d643b854503e9) (w 0x45a116c5cd17d5 0x25c00e41178d26 0x8a200ec2a90346 0x179c2fb4249923e))) (q (q (w 0x1b422086ea8497 0xb0434d8c1884cf 0xa8e2938a26853f 0x1012154c52719f5) (w 0x35c54b42bb8722 0xd7c130877685b7 0x35c00b898085df 0x1140c442f5925e)) (q (w 0x11616b81430656 0x24ca0bdc17b0261 0x21f21a7c59b0b32 0x184418e800500d6) (w 0x13e43208b6512ae 0x19142218954863b 0xe0e26a89be86c7 0xb44180831b0d5d)))))) (q (q (q (q (q (w 0x5ac148832a8637 0x111a0b5c645041a 0x163c250800f153e 0x18ac331800b1096) (w 0x19142b382d109a6 0x39418d43d78c7a 0x18ac4a9836507ae 0xb442b3864509a6)) (q (w 0x394182431b8c7a 0x78c2bb826d07af 0xb442b3820d049e 0x2f0a200c31b0c7a) (w 0x5ac193824f05f2 0xc6c31e82d1017e 0x105e32285670802 0x78c2bb826d0609))) (q (q (w 0x197c00744418c7a 0x14144ba44438ba6 0x314223862b0886 0x105c220824f02d6) (w 0x1004425858f0942 0x159c322800b0636 0x2d8a005c63d05a2 0xce4006416b8c7a)) (q (w 0xda431584d11672 0x162c223804b0656 0x5ac127863d05a2 0x177c322856715fa) (w 0x1cec2d588be8637 0x100610881e70e86 0x105e2bd89ef0831 0x30342f4836b0801)))) (q (q (q (w 0xc6c2c98211082e 0x19142b3863d0016 0x84420b8ae90aea 0x18f42b3831b0b26) (w 0x105a18dc6450016 0x1634108841b03ce 0x2c31e85670b1e 0x15143bc44018c8a)) (q (w 0x2ebc009841789d6 0x100418d83630856 0x128a005c00b0ace 0x78c559431b8c8a) (w 0xd8e31e8c870e96 0x15d2200c1191509 0x1cf220dc63b1672 0x1a2413c849b09fe))) (q (q (w 0x24943c3872f07e2 0x11fc3338ac90efa 0xe044ef86571696 0x2632220c77f1232) (w 0xc8411c844385ae 0x87419d807d1752 0xa861508a3680fb 0x8b631d84270459)) (q (w 0x1d6a03ec20900f9 0xfcc338827708f6 0x95612a8ad907ee 0x1c6c01a8033139d) (w 0xce3be89110f0e 0xbda01ac0d50269 0xe454e42f78992 0x2ff46618311002a))))) (q (q (q (q (w 0x1e1c36a871b0212 0x113e31d8b828073 0x11461868c8d061d 0x19b2237c335168d) (w 0xfc61c283f104ae 0x11c628f852b0fe5 0x25ca041c5810105 0xf74347447b8c7e)) (q (w 0x122631f868288fb 0x2692229c39b08a5 0x3dc41e44a1834a 0xce631783388947) (w 0xd8a151c4d10545 0x1a4c691436387ba 0x1296317871087bb 0x108a255c61719c1))) (q (q (w 0x1a4c41a44238b62 0x49634d81248967 0x19fa260c24316fd 0x4a40bd44c38afa) (w 0xbce31e82f282f7 0x193a26ac0f51125 0x4141fa44f98c8a 0xfd656886ac820b)) (q (w 0x234a12acad104a9 0x16644754503969a 0x167c442450591e6 0x9940bf450790fe) (w 0x192132cc0500f2 0x5ac0ee87f1044a 0x23e42b045098ace 0xd5a28bc5590d36)))) (q (q (q (w 0x16fc5f543578b5e 0x65621281948a53 0x2d12212c5231ac5 0x16ac42d4535870a) (w 0x2c433454f91a6 0x2c421455790fe 0x155e2ab85ab108a 0xe2c115825b1395)) (q (w 0x1dfc48c87870d6e 0x158e1218a8c8abf 0x19ba2b2c69917c1 0xc8a2b5c65909fe) (w 0x249a2b7c32d190e 0x3b46184571871a 0x147c2958d3481db 0xf0c58182288a3f))) (q (q (w 0x157e2af864a8ae7 0x189c16b8c59049d 0x5d4177818e8afb 0x216a2c3c7830282) (w 0xcf464845898116 0x1c08f81230632 0x514291850c800f 0x1fc449482328247)) (q (w 0x13e218cc33f03ba 0x8ea291c2091a02 0xd3452d458b83be 0x11c14a434d8d32) (w 0xca023c20f0b22 0x13ac47040338062 0x2df22a7c54f05da 0x13bc47045ad8a4e))))))) (q (q (q (q (q (q (w 0x82418f45d385da 0x4bc4588134863f 0x9bc24885d68bcb 0x124631d857c84df) (w 0x2ed221ec4eb0879 0x35a22ffc377059a 0x276418646078212 0x2542315c9131222)) (q (w 0x32f2323c3870a32 0x192c439426384c6 0xa8c45d464d89b6 0x11e42e08c490456) (w 0x18b44308a210dea 0x1a24128886b1016 0x93c2be854d0aaa 0x24744bb85d90bbe))) (q (q (w 0x188c30a862705ae 0x195c322886310de 0x1dfc48c82090aa2 0x21d4326877d124a) (w 0x27ea327c129014a 0x1a241db831b09d6 0x824322858f0bb2 0x21cc27588c08ca7)) (q (w 0x159c329465b89b6 0x195c2aa880b0cb6 0x21d4326877d124a 0x19363278129014a) (w 0x210a327ca030455 0x21cc434864d0b56 0x1ac4434822109b6 0x13cc2ab422190ee)))) (q (q (q (w 0xc2469784db10e6 0x21cc11087c9042e 0x169449a455789b6 0x21cc49181df10d6) (w 0x8843e4821d09b6 0x230210ec5571086 0x5445d487910afa 0x210c4c5821d00fa)) (q (w 0x21cc11087c90aae 0x21ca03ec30909b6 0x1f40a8c4db087a 0x1f643b854510d2) (w 0x2a2a10ec2550ab9 0xc92110c2c1098e 0x162a21ec47d0922 0xefc354455780ea))) (q (q (w 0x162e2778a348afb 0x852326c4eb1469 0x54451a42158082 0x21844d5885e82a3) (w 0x1f2426d887300fa 0x54643b81510b16 0x15842648bbb0f55 0x1e1c40586d5034e)) (q (w 0x217c084864b0aaa 0x21cc433887700fa 0x28d40a8869b09b6 0x176446e46538c9a) (w 0xd4c15f85fc8cb7 0x30a452d87ab0b7e 0x1b5448c81a71776 0x1e1c3bf83711016))))) (q (q (q (q (w 0x195c32585950aaa 0x219c29688750212 0x194c28781f50c9a 0x1f442f812910ee) (w 0x54434d84db10e6 0x162c3e4407d946a 0x1c6c612407d80fa 0x2c920a8c1090f0e)) (q (w 0xe7c31c811714aa 0x25bc4144117857a 0x136e348899e83eb 0x15fa2c5c74b00f9) (w 0x1f2326c637105a 0x3945ce4653873e 0xc6411d80410eaa 0x7743f889290946))) (q (q (w 0x2bc2332c33f0116 0x18fc3a589d308f6 0x8140de4669867e 0xaf450a8669178e) (w 0x199419f8505118a 0x159c0b541bd8116 0xb341e5835c8ccb 0x2e4417e435d8cba)) (q (w 0x1e9232ec63f14fe 0xe7c31f809109be 0x2abc1df85b88123 0x1b9437186c901b6) (w 0x93a2dcc01b03a6 0x25c52e82a306ca 0xd9604480870132 0x18c427184f10861)))) (q (q (q (w 0x65c1b2818e8cd3 0x13b4474436582ce 0x97a33fc08b0cef 0x12e42628a5d0862) (w 0x1d0406284e284bf 0x2dc275803f0862 0x19fc1d8863f04be 0x224043854511ae)) (q (w 0x62c0b98171010a 0xd7c1f388ed012e 0xd941ed8c8305de 0x59e043819702ce) (w 0x235a054c0a9094d 0x5ce29781718e8e 0x5c425c8285016d 0x27943a0800d007e))) (q (q (w 0x59c0cb809702e6 0x97e0a28089010a 0x2da054c0430151 0xa0c054804f093a) (w 0x97c0c882890522 0x5e43a08145001a 0x2240cb817313ca 0x13e04b8167010a)) (q (w 0x5e2054c5270e15 0x13c127814302e6 0x13e0cb8167010e 0x24c0b28197031d) (w 0x21402780e30e82 0x235c50886768287 0x1c6c2a285d90f3e 0x3ec52e8921094e)))))) (q (q (q (q (q (w 0xda40c58c2b0546 0x65c0568283049e 0x3d403e81650112 0x13c07187410126) (w 0xf6c44c83b7010a 0x50c641888311da 0x132446b40ad810e 0x62c01f80b30a8a)) (q (w 0x1d040498165032e 0x23b4042804f01c6 0x14cc0b8404f815a 0x65c04c80e302ee) (w 0x65c0c58141009e 0x12e429940938282 0x161c0bb80b502e2 0x65c0498187017e))) (q (q (w 0x63a049c141009e 0x1d1c46b85330132 0x13c0cb80bf02ee 0x632027c0930282) (w 0x24c02781970282 0x24e20a88bc809f 0x39a056c0f113f9 0x17b46a540b387fa)) (q (w 0x15c4514803481cf 0x50e2788d9a81e3 0x151446341659152 0x5c638d8ab482cf) (w 0x29da0b9cc570631 0x25f42b8838d0a32 0x2e7c61341878c96 0x243c05e8cc88317)))) (q (q (q (w 0x97e504824d184e 0x73434f847f169d 0x21c459f8c370456 0x1f406a838d0842) (w 0xa16196807c8507 0xa0a144c2cb0c15 0x72c03e85710596 0x201c03e41cb8842)) (q (w 0x10401f83208507 0xc6616087fe8597 0x25fc15e8b591b11 0x2e921afc4bf0d36) (w 0x2f2a1b2c52b097e 0xda63e9884d00c2 0x322c18f82091a65 0x40c1b48335057a))) (q (q (w 0xd940db81b90fa6 0x158218fc81506be 0x12fc34d831f034e 0x235218fc4eb0a56) (w 0x69c1afc8150aaa 0xd7e1ef835e86cb 0x5da0e5c1cb0fe9 0x1d0c06584e30052)) (q (w 0x63407d811d02f6 0x87c15181450c1e 0x132403080350fea 0x1f4316884d0ac2) (w 0x13443e9869b100e 0x34d425b8bcc80c3 0x72c34d852f00c2 0x155440a862d109a))))) (q (q (q (q (w 0x1dfc36a86b71232 0xd7c46a864b0f0e 0x25446988a70fa6 0xc7c1b2880700fa) (w 0x15644a184eb0d36 0x5de32b81ee80c3 0x231a0bdc6570b29 0x7d20e5c0610d9e)) (q (w 0x1a4c19683fb073e 0x138c245866083df 0x183c310850b06da 0x15243ad41f582fa) (w 0xd7e12d82ea863f 0x29ca1b2c38b0456 0x6641558b250722 0x5ce0b98b8a8557))) (q (q (w 0x153a1b4c06d1939 0x78407641bd837a 0x7b45258b7c83c3 0x11ec1818371196a) (w 0xcb43bc80c5017e 0x316168856f0092 0x3142a983371a4d 0xb4432b832d0c7e)) (q (w 0xbf405f8778818b 0x269c0ea819d00da 0x29c205fc39b056e 0x349a0cec2d1065a) (w 0x1de4024832306c6 0x29aa024c2d1065a 0x67402482b78c7e 0xcb4062839b017e)))) (q (q (q (w 0x143c5be404985a2 0x35cc0b98d82817f 0x1f4024864500fa 0x115423e8d728093) (w 0x316196839b0e96 0x11ec3bc83691ae5 0x114a0b9c32d0c8a 0xb441968a670c7e)) (q (w 0x5cc56383631a4e 0x12406282b7018a 0x72c030854511c2 0x12603e82d1065a) (w 0x321c54c82011aed 0xe6c168832d0e96 0x35dc0ed8064818b 0x2a641908b170e3a))) (q (q (w 0xe6c062874b190e 0x19647182d1065a 0x19431f80131565 0x12603e804900c2) (w 0x2ffc0dd84c70571 0xf7457f816d03da 0x24408b81ef14d6 0xfec1cf8adb01ba)) (q (w 0xb4402486930c72 0x72c030807d065a 0x1ae438f83d28093 0x15dc1368d5080cb) (w 0x13b444040919216 0x65c13240c59482 0x209c636823c81bb 0x17bc2488522822f)))))))) (q (q (q (q (q (q (q (w 0x159c57e833d19f2 0x8443878b6c82db 0x43457483b702e7 0x2c03e82c505b2) (w 0x190441f410d838e 0x6ee08d8b16833b 0xc941db83931731 0x4340ce84190376)) (q (w 0x15dc01680130cae 0x19042f486510d4e 0x159c05585d90c5e 0x1c22016c00b00fa) (w 0x210427084d9140a 0x17f457484810376 0x39c2ef86410aee 0x159c055800b02da))) (q (q (w 0xe0c007410d8c5e 0x17342e5824f13ae 0x2bf43178641021a 0x4362b380ab0bbe) (w 0x15dc0cec5450025 0x195449d85bf0377 0xcac1db84d9089e 0x4341088b6d0096)) (q (w 0x159c1c0862f0c82 0xb6016800b00fa 0x173400489c1049d 0xb45b489dd0672) (w 0x177c57e862f0c82 0x2c2b380ab02da 0x93c2e681ba805b 0x159c57e802d05ae)))) (q (q (q (w 0x31425782ed0c5e 0xb606282811486 0x1292086c6031695 0x159c34585c90ba2) (w 0x133406e87f68377 0x35242ef81c70996 0x159c6a585f50aee 0x231c031889700fa)) (q (w 0x32420c40dd909e 0x2f9c16b89530422 0x5ca0e5cafd049e 0x9940be8779030a) (w 0x194426687f7043e 0x35fc33980dd038e 0x327c0e585cd0aee 0x138426e84d9085e))) (q (q (w 0x18c3178641085a 0x205c42784f1118e 0x1f542b388e30aaa 0xa0427a81bb112e) (w 0x376276800b00fa 0x65c03c88330215 0x1fdc39789f50f6a 0x845a584cd0f2e)) (q (w 0x17340e38c050056 0x2da401389dd0b7e 0x1554031881701ba 0x238c46383810cae) (w 0x13c442788970faa 0x2c03e84f509da 0x6ec50585670502 0x2ca2010c02d018a))))) (q (q (q (q (w 0x86062802102da 0x1904191862704c5 0x1d4a016c209067a 0x43417240799976) (w 0x235c2d48afa818b 0x259c64f40dd8042 0x112c0168555102e 0x238c1048cbd15f6)) (q (w 0x220406e884f067a 0x66c1fc800881bb 0x13b406e410b8246 0x1a64318893081bb) (w 0x48e52080dc821b 0xacc4a5800703e1 0x13e45d4804b08ae 0x184430a85930a46))) (q (q (w 0xcf41048989063a 0x48c1b580210c82 0x5b605288d2800f 0x23b206ec54501b9) (w 0x5ce42e80bb8176 0x1e06e80070042 0x2ea0ddca7b0eb9 0x1fa010c0dd0042)) (q (w 0xafc01f8c83023e 0x252c645802d0566 0x194400984f10466 0x8442e820909ea) (w 0x1e091800701ba 0x25da010c6410ac9 0x9b42eb402d840a 0x37616a83d68177)))) (q (q (q (w 0x1a603880690eb9 0xa5c15f867b136d 0x1440f9835880e3 0x1c408fc23b0466) (w 0xb1c05289070702 0x1f8c08488a505be 0x6ee01181ba8247 0x8dc11d82610449)) (q (w 0xbf416982d50376 0x48c03e8a810606 0x18c400980070ca2 0x190427a84f111aa) (w 0x4241c080708377 0x33c12980528397 0x2efc171801507ee 0x244c4c786d30e4e))) (q (q (w 0xc2443d87130e32 0x4241c08bb50772 0x12b453241ed858e 0x94c396875f0eb6) (w 0x26dc19486d30daa 0x7cc11a80510266 0xee40e581ed061e 0xe042a08bb5077e)) (q (w 0x1f405282c7120e 0x4242a181bb12ae 0x190442e84f50fc6 0x4c47f830910f6) (w 0x238c27088a5000e 0xc3a0ddc4f111aa 0xca44db89130432 0x241c09983810d96)))))) (q (q (q (q (q (w 0x1f8c05280630212 0x1c27a807d058e 0x6ec27888d5114a 0x177c59c86b283df) (w 0xb4c331844e8423 0x11a43348665049e 0xba42f080050422 0x85c18486410156)) (q (w 0x136400384f111aa 0x142b386b2800b 0x6ec0f784f111aa 0x1627688e309c2) (w 0x1212055c38d165d 0x6ee12185e116e2 0x7be33189530a19 0x1a6432081bb049e))) (q (q (w 0x10b42e68d4101ce 0x23b42b380830aee 0x238c26c885d0b52 0x13d405284ed1262) (w 0x4c32085650d32 0x1427888d50c62 0x2ab46268bb4800b 0x170432c873f0dea)) (q (w 0x21ec634866f0b86 0x20e1c082c70612 0x56a002c4dd0009 0x13c446a86311262) (w 0x4c002802711da 0x20c2ad8a6482b7 0x73c48c872d0ebe 0x1b3436986d503a2)))) (q (q (q (w 0x8d402881330652 0xe040e5830f03e6 0x294163890703da 0x21ec42e895700fa) (w 0x9c47688ff0612 0x4242a18013000a 0x235400384f50fc6 0x190427688e309e2)) (q (w 0x23542d4815b114a 0x1401388ed09e2 0x9c0b940838026 0x47a002c013000a) (w 0x47e16282d318f2 0x1d74038820b0465 0xc0c2a9837101ca 0x48c03e811f05fe))) (q (q (w 0x13c446a863107da 0x42404186510026 0x1400384f50fc6 0x5f2002c08304ea) (w 0x14e4046817f030a 0x20e1c08bbe80e3 0x36a046c3b90bfd 0x77432e411f991e)) (q (w 0x56e2a280048247 0x5ce27a84ed0faa 0x4520bec9250451 0x1f52073c56701ce) (w 0x203a08ac4ed09ea 0xe2c0f541858aaa 0x1f20ddc30910f6 0x3bc03e41cb9826))))) (q (q (q (q (w 0x1fdc1c386ec81df 0x216a0e8ca0b112e 0x17642b941eb98de 0x7460e8800683db) (w 0x1d241888a5116ed 0x8a43cf879d0e36 0x1c0b981090786 0x8440b8879e8423)) (q (w 0x5cc08483c30452 0x120b8c657000e 0x1dca108c0070786 0x84427888c700c6) (w 0x1c0b98897109e 0x5c46cf421189da 0x231c00282110bb2 0x13b4427889709e2))) (q (q (w 0xb3c63a800282e3 0x846184887b0c12 0x77466f836117b9 0x159c332812318ee) (w 0xfcc30380fc8247 0x7443fb851b08c6 0xc2443d8371074e 0x199c08488db00fa)) (q (w 0x225c2a685510786 0x3f6276800702e6 0x1fdc605838703d9 0x334407b80f50ef2) (w 0x225c01680fd08f6 0xd1c0028657000e 0x190403e863309da 0x1fdc1c38b04805b)))) (q (q (q (w 0x17da0e8c0cb01ea 0x1304232849d0176 0x3f458c82a70bc2 0xb431381d10602) (w 0xd1c00283c30246 0x18cc320866702e2 0x42444b84f100fa 0xb6276800702e6)) (q (w 0x7fc2e486f10949 0x282c31a868b068e 0xb6278807d005a 0x86016802100f9) (w 0x6d2016c0f500f9 0x56c01040bb801a 0x8416f80a68043 0x1c62053c1730252))) (q (q (w 0x311c5eb40f58256 0x1a6405640fd8cae 0x2ab449040ad8332 0x4cc06781d68247) (w 0x19b44a28bbe8257 0x6d6276889682e3 0x74606a8d190ae1 0x7b606a838d02e1)) (q (w 0x56e053815b1415 0x8661c58ca70cd9 0x277a112c4ed11b5 0x246439e8b4b08fe) (w 0x1c4c2a6855104f2 0xe043818bd901fa 0x424184887b112e 0xa2c1c840fd8cae))))))) (q (q (q (q (q (q (w 0xf6c063840b031e 0x39c55b85cd09b2 0x71c46b80270ace 0xb7c18482e3038a) (w 0x840538007058e 0x13c434c89e90c62 0x1514086884f0c82 0x177c1094027800a)) (q (w 0xf6c03883e116a2 0x235c14b85670816 0x6ec05485a90446 0x18c184837105c2) (w 0x35c06780cb109e 0x1a843698131004e 0x1c4c38b8719131e 0x23e43fb86990c82))) (q (q (w 0x434427806303a2 0x13b407e82c70212 0x5cc010815b044a 0x15140c08581000e) (w 0x25dc06f4027800a 0x7cc6cf856701ce 0x9c5e0830f076e 0x18c0e887f711f2)) (q (w 0x1a6408689e9109e 0x1604276863101fa 0x8416382df0612 0x5cc0c080070212) (w 0x56c0028545044a 0x13c42a28d9b0c82 0x15141384007800a 0x13b400380050043)))) (q (q (q (w 0x1e1a3807c800b 0x15f2013c3c31489 0x12dc63040718772 0x31e1ce807c814f) (w 0x1cfa073c7810ce1 0x3074352874d0b82 0x180432c80d101b2 0x306c2ca8bbf0ce2)) (q (w 0x1e1c35b82c7071a 0x1f2068c77f1232 0x29ac03e40fd94de 0x16c06b8130821b) (w 0x5ce307882c82b7 0x23a0c7c4eb1645 0x66405482a90742 0x15ac12a41bb88d2))) (q (q (w 0x84e53c866c838b 0x1df438d89250491 0x2162111c3c30f0e 0x9dc530422589da) (w 0x14445cc83f70592 0x285c39682e515da 0xe0436686d3131e 0x90e4e4807c847b)) (q (w 0x1b3411e8515142d 0x95616a807c8493 0x1c9a11ec23d0269 0x6a2130c3f30c56) (w 0xfe405341a98c76 0x6cc0ab869b0a2e 0xd0403e40a78a5e 0x99606a8aec84c7))))) (q (q (q (q (w 0xfdc5a5825318d5 0x8e2129c37d0306 0x1f2138c23505f2 0xbfc03e41d583aa) (w 0x9e6181807c84eb 0x1f215bc30100f9 0xe6c03e42b98666 0xb56182807c859f)) (q (w 0x3e2170c2fd00f9 0x18fc03e40f985be 0x386070807c85d3 0x1f2072c0e500f9) (w 0x18e403e40f781ee 0xbf631e807c85f3 0x1f217fc33f00f9 0x76c03e4301868a))) (q (q (w 0xc0e197807c83b7 0x1f2182c33100f9 0xb4c03e42d185a2 0xc761ca807c85a7) (w 0x1f20eec1dd00f9 0x79c03e41e383c6 0xca616f835283cf 0x7a2196c2df06a1)) (q (w 0xb7c0f841e985be 0xcbe16f83b083e3 0x1f2198c3ab00f9 0x284c03e43338752) (w 0xcfe1d3807c8673 0x1f21a0ca2b00f9 0x271403e434593f2 0xd4653f807c868f)))) (q (q (q (w 0xed21a9ca8100f9 0x295403e435985be 0xd8e559807c86c3 0x1f21b4cad700f9) (w 0x2cd403e436b904a 0xdf64bd807c86db 0x1f21c1c2df17e9 0x298c03e4393970e)) (q (w 0x4de09b807c872b 0x1f21cdcbad00f9 0x2d7c03e439d932e 0xe865c5807c873f) (w 0x1f21d3cc5d00f9 0x3a403e43a992ca 0xeae215807c81d3 0x264a1d8c48900f9))) (q (q (w 0xbcc03e43b585be 0xf4e261807c85e7 0x1f21ebc4d500f9 0x128c03e43dd8ef6) (w 0x496092807c87c3 0x173a052c2df0149 0x30c403e43e785be 0x1056432807c87f7)) (q (w 0x1f2215c47b00f9 0x2c03e4431950e 0xd5e16f83568017 0x1f2227c50900f9) (w 0x159403e43e987d2 0x5ae0b5807c88a7 0x1f219bc33700f9 0x3b403e44578ade)))))) (q (q (q (q (q (w 0xb0e161807c81db 0x1f20dec1bd00f9 0x37403e447b8cba 0x7860f0807c81bb) (w 0x1f20b6c2df02d9 0x9c403e42df8cca 0xd602f803480fb 0x358207ac0f5061d)) (q (w 0x344325427181ae 0x16542da85430a32 0xe34184887b0a32 0x11f61b882d481a3) (w 0x1206169831d05a9 0x305200ec01d0b15 0xc3c17381fb002e 0x1226163871b0d6e))) (q (q (w 0x312245c555103d 0x1dfa062c98f1232 0x66c1fc4491942e 0xdd45a28c4c893b) (w 0x29641df80030d56 0x24443c3872f17fa 0x1a1c39143758efa 0x183430e82788947)) (q (w 0x2ed43018572894b 0x9a40f444a78786 0x12e623f85c6895f 0x9e2260c1dd0af1) (w 0x73425c44c3858a 0x1adc11f84f711ce 0x8fe3bf89190f0e 0x19b2092c1a70249)))) (q (q (q (w 0x146450b44b98c06 0x266c3c944c5871a 0x10f2266cc290997 0xcd4643855707ce) (w 0xaf42138c5b09e6 0x107425a826689ab 0x109c26980bb0706 0xe0e01685ac84cf)) (q (w 0x135c61385450f7d 0x32c32587870daa 0x270c28784d116fa 0x13cc25484c7035a) (w 0x26f4257857489af 0x18ec26b868d1b16 0x12be25a84bd084e 0x3c628841d01f9))) (q (q (w 0x12d425e868d001a 0x1f040c587e881fb 0x62c28c854e8317 0x10c4065802d091a) (w 0x6b428784af01fa 0x131c25484f3084e 0x32c05f40fd8116 0xe0429b80bf93e6)) (q (w 0x2fc175418b884e 0x6b628781ac817f 0x14644e18cc30fd9 0x2df4065802d0aba) (w 0x143c2ae443189e6 0x36b2218c3030862 0x1314246cb170546 0x10c40d68b7d0196))))) (q (q (q (q (w 0x1dfc3c286d5129e 0x17c411d864b0f0e 0x26f42bc861f1b16 0x12d425e84a9033a) (w 0x6b621380fd08ba 0x71c325897d0cf1 0x172461084c10aea 0x143c17684270c76)) (q (w 0x6b407e84a90aba 0x134405d40fd8d6a 0x81c44041ad89a6 0x155c0e387791302) (w 0x225c15e89af0476 0x149c3fb443180aa 0x1f5406580d516fa 0xdec24444a989e6))) (q (q (w 0x2efc4b687d104b2 0xcd4440810906b6 0x12a402a8431112e 0x236c22e84270ad2) (w 0x85c5a884f30faa 0x192c3c386b70daa 0x6b407e808b11c2 0x96627584bd096a)) (q (w 0x54019841306e9 0x2b340848cc31796 0xc0c0f988811462 0x225c2f8823b046a) (w 0x9640ee839d0982 0x1df438d86d5124a 0x109c225864b0f0e 0x1f5446d88ab08ba)))) (q (q (q (w 0x13f426387b509e6 0x12d40d680fd16a2 0x220212cc4eb097a 0x225c08483758092) (w 0x1cbc02e82a10266 0xa8632587870daa 0xa841c1c3830fed 0x131c3da8b510896)) (q (w 0x1f54427808b11c2 0x12f425a81ad01fa 0x702150c4f309d6 0x213c02e82a10952) (w 0x1ed45a884f30faa 0x12d40d680fd098e 0x2df2150c4eb097a 0x8ea209c52701c6))) (q (q (w 0x25a40e38881066a 0x15444b82bd0842 0x13cc3ea84270952 0x1e1c35b86d509d6) (w 0x3742df81ae895f 0x12bc0ee84c101ca 0x18ec325877f1232 0x117404588e1084e)) (q (w 0xa8412c84130fee 0x12d40d680fd16a2 0x260207ec4eb097a 0xcd411a8881038e) (w 0x1b422f8431009a 0x104c5be80f30ef2 0x225c15e80fd0a4e 0x238432584a900aa))))))))) (q (q (q (q (q (q (q (q (w 0x6be27584270116 0x180c0e38b570cd9 0x1fdc1c685710842 0x1dfc35b8919035e) (w 0x1f54213864b0f0e 0x13ac04588e109e6 0x1f414b8a36835f 0x117c1ce804d112e)) (q (w 0xe6c072877900da 0x136275842716fa 0x143c26f847d0ce1 0x1dfc3978919009a) (w 0x3f431d864b0f0e 0x16fc275808b11c2 0x26f431384270982 0x6bc1c181af03ba))) (q (q (w 0x1a745f1404d89d6 0x120417f8c79049e 0x13c431d802d073e 0x109c62d84eb0116) (w 0x1b4651407d83ba 0xe6c072846d035f 0x2d4403e80af16fa 0x3f421381dd19ba)) (q (w 0x1f602684eb0116 0x2384471865702e1 0x68444b84d51102 0x1f542b487f7071a) (w 0x13ac04588e109e6 0x11b20b8c0cb042e 0x6bc0b880f301c6 0x238a0b8c42701fa)))) (q (q (q (w 0x6865be850f099a 0x15e45a885bf02e2 0x23842138ceb19ba 0x13ac03e804d0116) (w 0xedc536881682e3 0x178c49b8555049e 0x17dc30f86270bb2 0x143c26685bf0aea)) (q (w 0x1fdc15e80e316fa 0x62c2108371112e 0x1dfc35b8919017e 0x18ec471864b0f0e) (w 0x1f462d808b11c2 0x71c27984eb0faa 0x109c07e81af08da 0x2fa0c5c17103be))) (q (q (w 0x192c3c3877f0d6e 0x157c4d440bf8702 0x11bc49b88810796 0x92c47185d904e6) (w 0x2fc44b82bd0bee 0x6542e586190c4e 0x62c5a88479153e 0x13403e8171038e)) (q (w 0x236c45580fd0c76 0x136275808b11c2 0x2a7c0f2826703b9 0x13431284d1137a) (w 0x2e546b9404d8c76 0x134c2688a9f0176 0x13431d861b0c4a 0x1346b9407d89d6))))) (q (q (q (q (w 0xac0d040bb89d6 0x2fac11685bf03d2 0x2384213863b0176 0x1f4275804d0116) (w 0xac5d78b428057 0xae275804d109e 0x117c020803f0655 0x1f60258736807f)) (q (w 0x2ee2e681e30af1 0xe1c44b8cc306e9 0x2df4065802d0fee 0x16fc266866d0a1e) (w 0x112c30c861b0aea 0x195c01584270c76 0x1dfc48c87870daa 0x22c47088e30c96))) (q (q (w 0x2fe27984eb0faa 0x93c3bc820f12ed 0xbcc5be866301ca 0x2d440d684cd0a1e) (w 0x2fac5ca83ab0b7e 0x35cc2b38baf032a 0xac05d88e3017e 0x18ec04588e1009a)) (q (w 0x1514015c4eb084e 0x2eba05fcd77009b 0x2fe02680bf0026 0x3f433584e714f1) (w 0x16fc27987e30212 0x1b5421380130af2 0x24443bf89190f0e 0x134483864b0efa)))) (q (q (q (w 0xe2c24441718116 0xb40988bbf11ce 0x14644d988050196 0x1adc48c81710a1e) (w 0x16fc3c3877f0daa 0x1f8c2bc864b0212 0x4c48388ff11ea 0x13cc21385690ace)) (q (w 0x2fc10b804d0056 0x4c4de40bf8116 0x270a05fc04d017e 0x208a0b8c02b09e6) (w 0x151c2ab843d0e3a 0x4c643833519d6 0x2fc0158545111e 0x62e15e842718b6))) (q (q (w 0x8bc15389a308bd 0x15e434e85fd0be6 0x3f4275863b17d6 0x13c40c5808b084e) (w 0x6860ce802a832b 0x117c0b4816f0851 0x87c20f8075005e 0x241a017c1af015e)) (q (w 0x362c2a2848d030e 0x13ac58b8c83005e 0x21e2017c61f09be 0x2464017888d18d2) (w 0x192c0d0877f137a 0x22c0ca85bf0b96 0x109c62d81710316 0x143c05f802b01fa)))))) (q (q (q (q (q (w 0x2234266888e805f 0x1a45ae41698a1e 0x1e8c3df8af5043e 0x149c12f88231b16) (w 0x229440282710a8e 0x13346178c6910ba 0x1e1c35b86d5030e 0x246450d8785129e)) (q (w 0xbb4287864b0efe 0x5a46ba84f10126 0x30844de85790b7e 0x3f42138baf19ba) (w 0x13cc01780bf0056 0x1a62df84cc805f 0xbe015819d005d 0x168426685291109))) (q (q (w 0x1a42604169908a 0x223c045888d02d2 0x143c05f84270c76 0x29b458b4069805e) (w 0x1a2412780af076e 0x187c14385d90bce 0x15d42fe85f3124a 0x16542df877d06e2)) (q (w 0x143c32b84cd0c96 0xdc407340af8a9e 0x15e41b4864b0b7e 0x143c0578013120e) (w 0xb44045869d0176 0x1a400580490726 0x13c4279863b0896 0x137c01580fd09d6)))) (q (q (q (w 0x2902017c427005e 0x192a034c02b017e 0x1f401f40af80aa 0x1f60d089bc807f) (w 0xbb405fc1871b59 0x320c58b40e781e6 0x107c07180be82d3 0x39c1768169007e)) (q (w 0x30842bc85cd02e2 0x1f430c86270342 0x1a401580fd084e 0x26cc0ce89bc80fb) (w 0xbc015842700fa 0xfe0b4803e80fb 0xeac30d84d3083a 0xac07e89b316fa))) (q (q (w 0xb4421380bb005e 0x107a017c06900fa 0x68467589bd007e 0xb4401780e501ee) (w 0xac034807d0176 0x2c32015c42701fa 0xac6ca402f89d6 0x1a62758a8e807f)) (q (w 0x336a03ec48b1209 0x2e3a05fc1f303f2 0x25e2071c6a5049a 0xbaa073c5e5121e) (w 0x1b6c4c7815d0032 0x3f62798b328033 0xa142aa81251011 0x28dc379415d90ba))))) (q (q (q (q (w 0x15442b5876904ae 0x1cbc42488550a8a 0x2464115847f0f0e 0x195c2ca864b0efe) (w 0x2c146884482d3 0xd520b7c64b0efa 0x7ac2ca822b0306 0x195c333884910aa)) (q (w 0xf1c325877f1232 0xac4bf4171877a 0xf5a015c5810f9e 0xdc41c0816f05d2) (w 0xae01588530b12 0x14bc01585a502d1 0x155440485890336 0xae2a2884f109a))) (q (q (w 0xac0f5817107e5 0x1e1c39786670aa2 0x2112015c5890c96 0x29a408483970506) (w 0x1ea416e80351776 0x21340b4c8470d36 0x21720b7c3ed031e 0x13ac27787c70056)) (q (w 0xb7c4ea402b908e 0x14bc01683d70556 0x1fa4174869b034e 0x296c587832902d2) (w 0x1924391869b076e 0xfb432587870daa 0x21142cf8853034e 0xac42e84eb109a)))) (q (q (q (w 0x5a61b884ef0f8e 0x5140798b6b0319 0x69c0c080a70152 0x572053c02b07be) (w 0x5a405387e9071a 0x29e1b8802b0b12 0x217405385551011 0x1bcc264816e814f)) (q (w 0x212442a85510ac2 0x1a6c287885d0ab2 0xe5c3c386d509fe 0x195c337847f0aaa) (w 0x246442e80a70456 0x13bc3e3864b0efe 0xae01583ed0b12 0x21740158545109d))) (q (q (w 0x95c573831e8057 0x2b5448685150a22 0x195c1c089df1696 0x1df449287870e5e) (w 0xac11240a78c96 0xdcc33a402b9646 0x57626483d8828b 0xde4e880371241)) (q (w 0x5a624b83810389 0x5be06a808b1001 0x361449c83d11209 0x69c2cb816f122e) (w 0x13b41f685590366 0x14b4654416f8612 0x22c3ef416f82de 0x5be277816f09da))))))) (q (q (q (q (q (q (w 0x23420b8c3490055 0x62e275808b09da 0x63e3f9800518a5 0x65647884ef0149) (w 0x168c2988521031d 0x18dc22c802b0966 0x23a42cd8194831f 0x22c0c7819589da)) (q (w 0x7fa0b7c16f0316 0x13ac0d383a717f6 0x62e296816f0ca6 0x9d4009808b0915) (w 0x2fec27681ff05fe 0x188c32982f909d6 0x1a540b7852d06fa 0xe54255416f8316))) (q (q (w 0x22c474859b11e2 0x13b429682f90cfa 0xf0c6cb418b8d22 0x15442ee418f87e6) (w 0x24141e184a70d02 0xdc4276834704e6 0x1dc448889130212 0x181c5198cc301a6)) (q (w 0x21ec0c787270e56 0x1e543cc83710612 0x2b740c583310116 0x654277816f0116) (w 0x1b9c1df85b681a7 0x405e84511242 0x22c0694001858e 0x2f422581fe817b)))) (q (q (q (w 0x34e2d5802a817b 0x27420c5c4ef11bd 0xf3c489892519b2 0x1bc03388be831f) (w 0x152c3ea41958056 0x1f5c2d28060833b 0x1f8c1ef87c3033a 0xd3c3ec419d8fbe)) (q (w 0x6763eb819d000a 0xfc62c80d30fa5 0x143ef85670c76 0xfc24f87de81a7) (w 0x67406987d90502 0xe8401540d3990e 0x5641ae801e833b 0x63c5df89cb01b2))) (q (q (w 0x1dfc3be871b0d6e 0x5ec325855f0f0e 0x7e1c682c70cae 0x1ff20acc3c30881) (w 0x8720d0c3cf0abe 0x1dfc48c87870e5e 0xaa0d7c785129e 0x113c3a041c58476)) (q (w 0x16ac2d2876f0056 0x31c17041e58b3e 0x184431382b683d7 0x7760ee802a83f3) (w 0x386070825504f1 0x3b20f0c2cf03c1 0x7943a140ed83ce 0x1042c988f083cb))))) (q (q (q (q (w 0x23a409d834f0086 0x7840f18cc1117e 0xec41698b25178a 0xfec0cf81290856) (w 0x3f413181f90752 0x98c5e281d503c6 0x10e1fd86c707f6 0xadc5e282d31649)) (q (w 0x98c02182fd03c6 0x2c92021c13707f6 0x3b45e282e906c2 0x4dc131804303c2) (w 0x840094043869a 0x10e1fd80430043 0xfec021819f0041 0x295c16983b08043))) (q (q (w 0xfec01081b70d36 0x134463402184c6 0x13bc09b404391c6 0x14642798ade809b) (w 0x31c026802b02ee 0x3b601086530ba6 0x13bc07684f51619 0x16fc2bb8a7c81db)) (q (w 0x192c3bf89190ce2 0x98c28c801306a6 0x8432985d306e2 0x201417480ed009a) (w 0x2c3401080ed018e 0xaa010c4f509de 0x13d446f8137087e 0xaa010c4ef0042)))) (q (q (q (w 0xb44200404d80d6 0x86077802080d7 0xaa076c2370055 0x7cc23a40fd935e) (w 0x4242c6858f0866 0x5de24d8422826f 0x1e820cfc6030452 0x1adc1f9826504ee)) (q (w 0x24343c380310e5e 0xdfc32581c11b0a 0x6c0a9403181aa 0xde5c0803702a7) (w 0x19320dbc59f0edd 0x15143ae41e18a76 0x16943a141e38ef2 0x7fe27681e283f3))) (q (q (w 0x11b4239808b0fe6 0x1d02107c75508ce 0x28b4015421d8b4a 0x37617480dc844b) (w 0xd5a035c30500d5 0x68c110422d8b6a 0x8be26483188443 0x35920d4c4650351)) (q (w 0xb4422b4237834a 0x11e2f080468477 0x1da2125c5af0b75 0xe04062424d8b5e) (w 0x6606c8018818b 0x11200ec0c70039 0x195c56a404587c6 0x2ce1ff80b281b3)))))) (q (q (q (q (q (w 0xaa0bfc1f502fd 0xac401541f5855e 0x97e159802a84b3 0xaa0eac1d50055) (w 0xaf40154263854a 0x9c619e802a84cf 0xaa13ac34b0055 0xbfc0154283866a)) (q (w 0xa1e15f802a850b 0xaa150c2a70055 0x1ec015407780ee 0x1ce039802a80f7) (w 0xaa037c06f0055 0x1b4015406780ce 0x76e0ed802a80db 0xaa152c33b0055))) (q (q (w 0x80401542a78606 0x80e101802a8403 0xaa102c2050055 0x824015420b8416) (w 0x7660ec802a8413 0xaa0efc1df0055 0x89c015407580ea 0x81e103802a844f)) (q (w 0xaa157c3010055 0x8cc0154007800e 0x8c6118802a8467 0xaa11cc2390055) (w 0x85c0f4402b846a 0x85e10b832883d3 0x15ea11ac3810491 0xfc3a142498c76)))) (q (q (q (w 0xbf40ee857a8563 0x143c35d89808567 0x15d413481e8857b 0x8242c941e98af6) (w 0xb4c1b5853e84d3 0x199c277838f082a 0x10740e38419041e 0xafe127847308ce)) (q (w 0x16fc3ae82bd0999 0x840f8863b0836 0x106410782bf0e9e 0x11cc20e81c7083e) (w 0x76410e41f188da 0x7c215ec4f30e86 0x6dc15e8227040a 0xd0a0f8c4f30e86))) (q (q (w 0x89e41c864b0c06 0x7c43b08209036d 0x22fa0dbc4f30e86 0x6de0db81f189ea) (w 0x19c215ec2b30e81 0x55215fc20f0996 0x2f14202817506ce 0x138c28782bf06e2)) (q (w 0x2ac00880eb0356 0x23c27787790962 0x99c11c80770f12 0x11cc113874f02e2) (w 0x7642df85cb083a 0x1d0c2ba81c7036e 0x106401f863b0492 0x7e203bc20f083e))))) (q (q (q (q (w 0x1de03b874109e6 0x169c2d582b10e81 0xaf203bc077011f 0x23c20f84190b4a) (w 0x1de03b84f30e86 0x7c2055c64504d1 0x1244325407780ee 0x1e412541558702)) (q (w 0x11fc164875d01b2 0x249417282eb04b6 0x1cbc36a86b7018a 0x192c3c3877f0efa) (w 0x1cd4208838102aa 0x1e603b8775041e 0x31613382830819 0xedc1ef8bc10ec1))) (q (q (w 0x99a0aac0770eea 0x343c175417583d2 0x18ec0ba840b06e2 0x1adc0aa85a50e82) (w 0x1a6c20f84190e36 0x22fc03c874f034e 0x2e6c275874309da 0x204a03cc4ed117e)) (q (w 0x13b445f80791b66 0x1d0a03bc0770eea 0x13ac27688bf043a 0x1e431d8b5480f3) (w 0x1de03b80cb0832 0x1d7203cc53519d9 0x14bc008838d02f6 0x13b445f80770a1e)))) (q (q (q (w 0x27a2008c1e3041e 0x246a03bc69904ea 0x55625685150b8a 0x1a9454a823f07e9) (w 0x1dac3d880cf0d56 0xe04073890f00b2 0x1e1c35b86d50e5e 0x22fa02cc77f1232)) (q (w 0x9f40cf40e783fe 0x5d61868311059a 0x1dfc48c856b035d 0x1e144a7855d092e) (w 0x1d0c20b875c833f 0x5d20d5c0e70b4a 0x195c1e182291172 0x6ae0d5874082eb))) (q (q (w 0x440d5808f0565 0x23e0738419083e 0x1fe440c804f0f6d 0x39e0148172809f) (w 0x5ce14381b10e61 0x99c0e24085810a 0x4c400b82e68357 0x82401541af81ae)) (q (w 0x2ada0f1c287036f 0xa0c07e41e98b9a 0x7e617482d483e3 0x7043c380171a29) (w 0x3541bf864b0062 0x1c24103808e802f 0x9c43218d7d0642 0xa1420340318c62)))))))) (q (q (q (q (q (q (w 0x97c150824e83ff 0x8761048238841f 0x89e2e5842d0af1 0x260444a80610a0d) (w 0x26cc065864b00aa 0x71c53a841b03ba 0x234c11381a90b96 0x10b423484650116)) (q (w 0x17f202ac4eb0a56 0x226c11fc2670d36 0x106c4d980cb015e 0x172c0ee808b0a06) (w 0x119425f82270352 0x13ac295842d08d2 0x15602a85ab0b3e 0x64a057c4690351))) (q (q (w 0x179c06082930522 0xa1c07c83e70bee 0x350c40f87bb0112 0xbac38686d31a1a) (w 0x1f7c23288a10702 0x240c11f80cb097e 0x106c30f89b3060e 0x124c0e381df03ba)) (q (w 0x168c25f82270b96 0x15446880af11e2 0x10b431d846908ca 0x13b427584ef0a56) (w 0x2e401e80b480ab 0x2260798cb0807b 0xc5a057c02d03d5 0x18140848b770b06)))) (q (q (q (w 0xb9400d81d28183 0x1ae41bd82c909ee 0xf2422040f38dc2 0x49e0a3812681f3) (w 0x25020a3c59b11b1 0x76c16141938b3e 0x89e14381c483d7 0x8fe2b381df13dd)) (q (w 0x169c6c1820903e1 0x9f44e641f191ae 0x246449281748493 0x1e1c3bf877d0e36) (w 0xc9c221823882eb 0x804127425b8642 0x13d40c988de84d3 0x7c40ef80ec8327))) (q (q (w 0x237c08c81130ef2 0x236410482a509ea 0x11ac40b41198326 0x22ac32580f90882) (w 0x3e646c8209054a 0xc9c08981eb0ef1 0xa9432282d100d6 0x1ae0c988d90412)) (q (w 0x46422a81f50471 0x225c46c8209054a 0x23840c9806b01f2 0x1ae27a88df0116) (w 0x1cc047811317e5 0xa94104806b009a 0x1ae0c988d90c8a 0x237c03584f313fd))))) (q (q (q (q (w 0x16ac46f406b89ea 0xa2c0c440f989ea 0x24430e83db049e 0x134c0a081270192) (w 0x3ac09d804d0ef2 0x1b9c647801f0fee 0x8fc07981710906 0x56444b893f01f2)) (q (w 0x236c455855f031e 0x155440b877d0cae 0x192c3c386b70e36 0x22c470806b1102) (w 0x159c2b484f511be 0x231c31d819311b2 0x302c20c401f89e6 0x77415980e1094a))) (q (q (w 0x18ec2b3823f055e 0x8a42ec85ab01de 0x231c00f8021112e 0x64c46c865709e6) (w 0x2204325877d124a 0x237c04588e100d6 0x13d446f86ef09ea 0x1ae4477401f91c6)) (q (w 0x2461bd867480d7 0xbc2064c49909d1 0x96c07640eb8412 0x466037822681f3) (w 0x49e1e385db1549 0x360c2cf803f118d 0x80411d413b91b2 0x7120a0c2cf0b16)))) (q (q (q (w 0x80c020824f03aa 0x141401f85028313 0x2cdc014817e8327 0x2c8429d81e10b92) (w 0x354402857f074a 0x82c11940298196 0x7860d983f882ff 0x8ca06fc1b301bd)) (q (w 0x2404741898312 0x179a004c00f001a 0x3620585f906b2 0x7fc1b181d5190d) (w 0x912007c2670282 0x159c2f08205008e 0x6ce0ec81e88283 0x187c312810b0021))) (q (q (w 0xa54145809d0136 0x87c06f85e1041a 0x37a04dc3df0c8a 0x1fa04ec2670282) (w 0x71411980230416 0x8e2b381dd0566 0x4602680730021 0x75419c404d85b2)) (q (w 0x1fe17c82a70666 0x227a085c22d11f5 0x1cc04741418a02 0x12041508189038a) (w 0xbf4070813901d2 0x22039c1dd055e 0x7cc11940e18132 0x1adc397825281d3)))))) (q (q (q (q (q (w 0x16e43bf89190f0e 0x1adc041838f0e36 0xaa09cc64b0f0e 0x1f520eccacd03e6) (w 0x96405c41e9803e 0x1b0a0f5c197010e 0x1c6c06d803700e2 0x400d864b0f0e)) (q (w 0x323c3524001839e 0x86c4c040378dd2 0x236400588d680e3 0x19aa06dc5a10b4e) (w 0x2b4a0e7c59504ba 0xe1448641f186f6 0xa6402c41f5853a 0x16f202cc90d04a6))) (q (q (w 0x14640cf420380be 0x5c43c419f870e 0x2da106c87b0fda 0x2de0cb8bdf01c2) (w 0x2f7c05b84bb0011 0xb5c13440b7850e 0x386192832104a2 0x2c1205bc197016d)) (q (w 0x384510412b8256 0x168c47840e1876e 0x89e4f383f28437 0x23a11dc067011d) (w 0x26441ed4245847e 0x66408880b30816 0x5bc04a888a8167 0x5be14189e0812b)))) (q (q (q (w 0x9212cc9b5177d 0x5a42ae402598f6 0x1b5448c872d0ebe 0xa7a0b4c6cd0da6) (w 0x9b401e80b50142 0x10341ef8c8704d6 0x1a6c26481b9133a 0x28610d88d0807b)) (q (w 0x1444d822511e5 0x8cc10a81c4816b 0x85655c88f48373 0x4b210dc5a311b1) (w 0xb1c677412d88ee 0x8d409742258212 0x75c4bc823c846b 0x15042a18b8f08c6))) (q (q (w 0x74e0e989f2847b 0x96e2b382090b1d 0x91e3658609048d 0x976450809509f5) (w 0x32134c28915c1 0xedc28784c9046e 0x17ac12c85bf08ee 0x3541c681ed03a2)) (q (w 0x240c48286571002 0x168c13382c70d36 0x3647888d10fbe 0x263c31589e3177d) (w 0x96609886cd0d96 0x358a136c4b71ac5 0x39c15142898d36 0x12fc3f981bb0552))))) (q (q (q (q (w 0x11dc12c80cb0512 0x1f7c2d18267086a 0x1a6c297826d11a2 0x39c264828881cf) (w 0x36478800d0a5e 0x11dc096824703a1 0x4c2073c0d511a2 0xa0c03181d1048e)) (q (w 0x35407382c1007a 0x5ba073c7df11a2 0x222c07388010142 0x151446f8939001a) (w 0x97448181811142 0x11da006c90511e2 0x324c05540e785ee 0x2ae32282830412))) (q (q (w 0x11dc2df84c90bf9 0x1f7c16381d103da 0x24410c89cc825b 0x1b2c4c78919031e) (w 0x3d409884370d9a 0x200429780e704b2 0x1a6c46888f7025a 0x195c3ef888b058e)) (q (w 0x294481858104ce 0x744088880081cf 0xb1c4688063042e 0x2ca096c7df1116) (w 0x1fca059c267047e 0x9b40f082f70376 0x14bc059869b0a5e 0x1f7c06580d51002)))) (q (q (w 0x24120e8c69b014a 0x240c09681d101ce 0x116a073c69b014a 0xebc55b858d08e2) (w 0x13a447484330ace 0x108430481c7039a 0x29448187df0ae2 0x1b2c48886cd131e)) (w 0x9b40448044825b 0x14bc1608b250556 0x116322869b0136 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,28317943562667428423004941529295202814494670782485),(1,19949194611137382822494212),(2,2040039),(3,136901613223976),(4,14631420108),(5,127008962437172),(6,5030607094575843270025388642181142),(7,77380329352404956512419880),(8,689131016530862120),(9,1351806),(10,153933305790469),(11,36573917050359472051167257),(12,15384854802590412783621),(14,62871669760841433184608308),(15,15033639008),(16,12953264180),(17,4685803655434608747365409661288488),(18,4462635249165329691952883770302608),(19,4686035980413466746902),(20,633901772051772219528344444949),(21,792724804889280552),(22,10537312308),(23,16644644984),(24,75567051060247575357587496),(25,207261632897031),(26,10330505473189151449105),(27,983018086707045130882353512452),(28,1697891148070354969),(29,124824173590529663033212935),(30,8301904129064732852369),(31,1876169),(33,1031447468091113544),(34,337598494007986640376260730899468315983925),(35,1040435979339817095),(36,869295341517209652),(38,6752314559432829083688),(39,8412377381734373883920),(41,3568500365629460897859111363821633588982595588),(42,15369773261),(44,34714868012691474802039460739067757809755853496345),(48,1013416031312355400),(50,262462633466165444101101944862),(51,79723788034088),(52,136352931766392),(53,311992928795602617047980539934),(54,110510113611816),(55,79723788017704),(56,36572035423903963441954825),(57,1031410636598706216),(58,110510113595432),(59,136905708019752),(60,1000352270494192435406595129361),(61,110510650499112),(62,16644292728),(63,1139511322648936488),(65,11363757335096324431892),(66,8301741978034516303912),(69,2072697),(70,562985691509088278),(71,9798992004),(72,1387177408666705940),(73,2031683),(74,1139547060267655288),(78,5192868856052282582814230372917288),(80,1117019164847833129),(81,1261048030455603207),(82,139103724306485),(83,7707630123941009700147670532235317),(84,8080520668986331078804),(85,8523287580895656468520),(86,1121502422436667549),(87,869295894159401012),(88,37782916652445147639242774),(89,42540407604332224344952523358534148136),(90,9187586502392256397352),(91,8043496574799511093288),(93,125907236134964),(94,1139536065150394423),(95,74962182358064795186700327),(96,103374595022301685495537689),(97,1153060606586519697),(98,9445602264933259804712),(99,106115556941876),(100,188021991923734),(104,37783396411902403402858525),(105,869299743725125656),(108,115464222261430136812830767),(109,8264965570280584282153),(110,103365100068916),(111,77379554359468629979152541),(112,67131003715517998240429095559614685224),(113,7139717697535322519683602168463364),(114,10000425012),(115,2765606862913426557962025676073538038467567638),(116,828759099465596967),(117,1040457421293019176),(118,828753601908244520),(119,10268876852),(120,4611924736697375596552),(121,7971749583082149293950498632990760),(122,16624574865259053319356424),(123,10000310324),(124,74355727132368820700774440),(126,869295894293446696),(128,11437229051169768464409),(130,3800358072196891090951),(133,1711506409751666741),(134,9002857885867223064628),(136,1153027619828261021),(138,16710893592),(139,122113314269300151913193513),(140,828752501121523752),(143,51513548548462694989379256353932091396),(144,69277286441001),(145,983018085378861543177628884996),(146,1013416031379775540),(147,14093884498193162969135),(149,65968618546274668070615277861471461398),(150,25670477338610380852949413189133446462587206344726),(155,846844687699090309777214332953),(156,20771641868174866238558723643757789208),(157,126458870571104),(160,1860040528415645746),(161,16710893640),(162,1387144423317872660),(163,1035951066376306761),(168,13909417049756264611865),(169,1365185175439756402694),(170,4612122909927339950125),(172,933445177628094913627862523957),(173,10330505473188882989061),(174,1153045214430224529),(175,10367484533577781297172),(176,10268688504),(178,2039880),(179,123158725124168),(180,84931650950845872730546229),(181,125909249400884),(182,8523296565550492745781),(183,1013416031312650280),(184,106115288473640),(185,8301741978034784763944),(186,933445177628094932869316010006),(187,499955637623832620),(189,572025880273715260),(190,15237582629114357489719),(191,8523224521153279221800),(193,66527768879149),(194,105563720507456),(195,4612231007312170688537),(196,56221839806623085169639464),(197,136349710483552),(199,15237582629110666403887),(201,138553901154425),(202,9150242665829321605160),(206,1031427681042202664),(207,13909408034861166895133),(208,1000293939749591038855433609269),(212,127008962724045),(213,869295894159228968),(214,14161658060),(215,93097618525725993520513029),(217,127008962355240),(218,136902083346496),(219,8523220017553651859496),(220,69520023849412203543560232),(221,66195809783272061550067844),(222,1135013217291935796),(223,124830113842996193391992857),(224,66522131365896),(225,31243054494587022070383069002168034681112586502148),(226,828759099466383400),(228,123155772334108),(229,84672462872628),(231,14020088513051010760749),(233,69291932053408242524181324748848168964),(234,95118829191208),(235,14647043593583743614985),(236,93698245012712816172662803),(237,90718635196456),(238,125905154768936),(239,125905155432488),(240,1153045213423870109),(241,8523220010955307024424),(242,60453412081543132356747316),(243,125905155432500),(244,15033171992),(245,62870525909568882736169000),(247,74357940935342141268967611),(248,1711436584052023349),(250,563016478237237289),(251,86871620182040),(252,846774597487591476),(255,77378373754336014173110312),(256,100617059360808),(257,1480779323962796200058800211902473),(258,127005338427432),(259,100616522227752),(260,127005875298344),(261,127004801294376),(262,475423986966307636018745352217),(263,12483698728),(264,846773051796784138341539028996),(265,114860570999345520677715990),(266,126457259999273),(267,9150418326556760252457),(269,1035951066040573993),(270,8523224525002375233576),(271,100615985537171),(272,905329638645047431),(273,13909417049207180025878),(274,51510140682738183577860897397016870937),(275,5054700644261083422740),(276,14093884496544365289527),(277,1711437685778645052),(278,1711473419906539573),(279,1013416028762390664),(280,6789194543930004275240),(281,828759099600830504),(282,2535563673063673692247286687645716),(283,9445746396615620681873),(284,828759099600601128),(285,657605269384101928),(286,170158797698995302372518159031927476207622),(287,127008962027560),(288,311992928758686608703401328670),(289,1121500773102043188),(290,1040457417802956840),(292,274854729018971232707811794950),(293,4021840609816753848364),(294,32946918338680239438708780),(295,12483674284),(297,940931155286215545140632002605),(298,12013690932),(301,9076870067985376010280),(303,11879686184),(304,2582836938384003751958),(305,106114751782952),(306,96725429056282854917644313),(307,12953460776),(308,2556434542849311841009176557630626365853406802473046450180),(311,138554371768461),(312,136901614297128),(314,136902151184424),(316,9002839868169239298100),(320,136904567169207),(321,106115288719400),(322,106115287646248),(323,11879456808),(326,124830113842996193593319449),(327,1026944422313402422),(336,11879702568),(337,137453651615901),(338,101717107744808),(339,101717106917416),(340,8080394567646874599564),(342,7674633752569565028488),(343,101715093651496),(346,548888),(347,9002857885867223187508),(348,136901614297140),(349,58337681387912967446855837),(353,100616321048628),(357,855785096552194183),(359,106115557072948),(360,12282388532),(361,12550823988),(365,14499438108649850052614),(367,127008962355252),(368,846777896022474804),(372,2007092),(374,16912449633),(375,12819341489),(378,10330721647072387473413),(379,1153045214430208145),(381,1585335794821341257),(382,16443547700),(393,31132422692011236290584601),(394,15790975927630359339028),(395,1396146124611698710),(397,8523251546600273862791),(398,103916399468596),(400,855785096552431766),(406,9150449853405433364533),(407,9298023808194401632309),(411,1031425481684066356),(415,103915527053364),(416,9002839868169843277876),(418,5111771392894879038907413972549684),(419,139100905914420),(424,1022420481855488052),(425,1022418281489924148),(429,36573769426860688531464212),(431,11363685274753373151252),(434,114859316629765052390809620),(437,828760199649271860),(438,8412548518521824772136),(444,270246217768968212),(452,270246217769000985),(455,4612230989720119058468),(456,106115557081245),(460,16948995716527066676862577939511820292),(465,1139516821416157343),(470,136352864862305),(474,1139494275453984792),(477,1441220604597854239),(489,633901773380099974109601497140),(493,106115691282591),(494,1153060607593136180),(496,125906430500916),(500,609140250887782074881311670324),(501,105015575683230),(503,16711139400),(504,114859759342613973703311405),(513,1026943868463743049),(528,11363757328497979400217),(529,4095636594410358423596),(530,9445746396065931976861),(533,103366442246196),(540,32040334654432609967423492),(541,127001042673703),(544,933445177628094913627862581301),(547,113263121064070),(548,71939572706206877658235014),(553,136905708019764),(561,15053020595190753755202),(568,1117016417478754424),(571,9150485859658302169097),(573,1031427681110229044),(576,9002853371271070253108),(578,9445868003702573760684),(579,139102919057565),(581,136350046085240),(583,136905774383158),(586,544971292731105302),(590,1153045213423591581),(592,8301967182756440096913),(593,8522967785734391914521),(604,1711436585125773363),(609,9002839860471583375411),(614,572025880273846364),(621,1139541562978214096),(626,8120721463),(635,1387177408666705956),(642,1135033565236396153),(643,1035937877672796214),(655,1013431426019295304),(658,1026930676404789272),(666,1441220604597739537),(670,46525048821673617330527434279240220676),(687,4686036011199792324653),(689,1135012671898640540),(696,11363757328498918924313),(703,1153060609606557853),(709,106115557081140),(712,130857387475110),(715,100066161532951),(729,227056332455986),(745,16912687228),(746,139104932896952),(750,1648378493358686254),(777,126459139858553),(788,5192910944804508079759049199165560),(789,1860025133172187158),(803,4612122911576070422557),(807,517250301749823222766250225360716673024028),(813,1076465322825851001),(834,16711139352),(850,1787965337157812228),(853,1823994134176776196),(859,3547445),(862,178283314408939000453610389508),(866,3252501),(873,3514649),(874,3547417),(876,3318043),(878,3514653),(884,3252519),(890,14942340130748496445506),(891,1783483730447679532),(892,3252551),(893,1819512527466643500),(894,1842030525603495980),(895,1176501089039917271056484411686916),(906,4686022490505305563183),(909,3547447),(910,824246153117728894),(913,8522967785731103580185),(914,1035951066040574023),(919,3547457),(921,1002769818758124525847165739029),(924,1540287702308904982),(927,14610298737421724516418),(941,262470492037476332793191841836),(953,8781690544688220807176),(965,562980193548083225),(973,125357748330537),(984,51177427936563469212387987541813526534),(990,115457101791187840623108118),(994,1837528577592639554),(1000,1261038133911388168),(1006,1842008533156159492),(1013,11363757329598631878681),(1017,1117012568181407864),(1038,15100526664),(1047,6247229765882245932743214602797062),(1051,4219216619733235869011128433573952),(1078,623979815212817127169307402387),(1080,1261030437329993735),(1085,1491011),(1110,125357748371577),(1114,1026930678418055222),(1116,14020088513049668362285),(1119,1116972980930379896),(1122,1135032463845720185),(1127,10268688456),(1139,1711436585125765173),(1150,93695846661227923003334678),(1152,1711436585125814331),(1156,4612230989720118878237),(1158,66524816048176),(1159,153934379556871),(1160,3383639),(1161,3383607),(1162,123158725329017),(1163,2287643992258225815572),(1164,3416445),(1165,4612172460519632535612),(1166,130857387319462),(1168,1396149973036736534),(1170,3383679),(1173,31132533372474577626800150),(1174,153941627559961),(1175,1261037034399662085),(1179,572025880273862718),(1180,9150310206077084893214),(1181,4612235516959917588540),(1185,10268442696),(1190,833201119059836952),(1191,3514721),(1196,1026943868463800416),(1197,869283249036443676),(1199,8301899612812734611484),(1208,1837538474271154242),(1212,15089733919008555704326),(1223,3416373),(1236,38387305824817962178428972),(1241,124809335308436),(1245,4686035995257544884284),(1251,15033876534),(1263,1711437685778513980),(1266,8117414157133750182035),(1268,140754200477880),(1269,10268450888),(1271,125909249327237),(1272,15435874401),(1281,269902968640626434001976442908),(1283,55314776489014043176312982),(1285,138555176222816),(1286,125354594254969),(1288,115457101791187840824434710),(1292,58337681405931764137058449),(1295,15033958464),(1296,14905541226988472623148),(1297,648587622084124745),(1298,141303955308668),(1303,1139534415548113041),(1305,3449113),(1307,1441220604597764125),(1308,1720444884026351671),(1310,12839505885237323857948),(1311,13023964316573926596628),(1313,12885696576),(1315,9445602263833815277713),(1316,1157563659410440256),(1321,900799093062967305),(1324,188021186174995),(1327,869283247291613212),(1332,153933708468232),(1338,126457259958313),(1340,188024743313430),(1360,139101174472878),(1362,1720444885033402430),(1363,66524816064560),(1364,9297978754048064987190),(1371,129757876101284),(1374,20771337599841348607198328976205774877),(1376,125352782127177),(1378,62871559003799854209179781),(1380,208924121587772),(1382,170427993604115),(1393,123158188253248),(1395,1441221708136063035),(1405,136904230830152),(1408,9150287690829337731133),(1411,1117016410699898921),(1415,9445602264933595340945),(1418,252559716987521837668862312452),(1419,1294433),(1426,12953534641),(1436,125908712800453),(1440,136905774579814),(1442,1441187618913361937),(1444,1026930679089143872),(1445,14020088513050138124341),(1449,1153060609606852828),(1476,15033425987),(1479,1783483733065171010),(1483,7637807826662960914582),(1484,1441220604597878837),(1489,1153048512159940783),(1499,139103590695076),(1501,1261048029516054545),(1503,1387141674270367764),(1504,1396149973036736537),(1508,1441220604597878813),(1509,66522131382280),(1514,11437553318590417354774),(1516,11437553318590417379353),(1519,7563957791726800871560),(1523,8523220015354763010198),(1527,8523251547150365376678),(1534,1697895546586849305),(1549,15385147558008279416877),(1555,1261030437329993745),(1559,1711436585126035507),(1567,807160482324201356930176049158),(1570,869283245211238424),(1573,7010591510957521100935),(1574,14905446628856175190060),(1601,105015642783903),(1612,9445872510600199127197),(1615,8264965591174996852832),(1621,141302344679488),(1624,9150409306713055330424),(1633,153935319080980),(1634,9150337241971252297848),(1635,1139548160047980764),(1641,77379554359465331444195487),(1643,2576175537620723238057645366001710),(1657,131405062922377),(1658,8523220018653901873302),(1659,2398355985746165399560),(1666,16643981409),(1670,153933708468244),(1682,1026943868463743017),(1688,125352782274601),(1697,1261048029516038161),(1715,103374595819414628270784519),(1726,1022421581367271574),(1751,136354542321736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2724715 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200406a812d0261 0x19140628063008a 0x24e434d80e707be 0x228400683ad11be) (w 0x363ef88d10302 0xd2044c1990575 0x1eec09e850f02be 0x12dc250818d0ac2)) (q (w 0x64204dc7df01aa 0xb1418d8cf5013e 0x11c40ae87df01e2 0x114400838d0136) (w 0x240c06280630142 0x237c49c80950d36 0x3ec4688181075a 0x34084888b07be))) (q (q (w 0x3601788a10fbe 0xbe34d8ba301bd 0x8ca006c00d00f9 0x2e3a022c2830412) (w 0x2dc23b409585f6 0x4fc00c409b80a2 0x15341de86d90d56 0x1cb413289051442)) (q (w 0x3fc36686d3131e 0x24ac01a8cf7020e 0x23dc45e837f01aa 0x60405288f111a2) (w 0x14b451787bb08ee 0x6600687df09f6 0x2004243849d0c51 0x13ec348852d0032)))) (q (q (q (w 0x2af200cc90300fa 0x15444ef80d904ca 0x249448c83810a9a 0x244369872d0d96) (w 0x27e366898f01aa 0x200447b88bd120a 0x28600680190fbe 0x146c18a86dd02c5)) (q (w 0xe042a685510e7e 0x75c05c8081120a 0x1440d284c9050e 0x4bc09a87bb01fe) (w 0x23dc45e80a1006a 0x200406a84fb11a2 0x1f400680190fbe 0x42401389048103))) (q (q (w 0x3400c87df1116 0x1f1412b86fc8143 0x49c57380a587ee 0x249439689df0cda) (w 0x1b3436586d31232 0x9ac19740b98cae 0xa8c15480a90cc6 0x37e1f28b96818b)) (q (w 0x28844dd87c51275 0x1fcc06f8a0704a2 0x1aac2318479018a 0x33c07d81070fba) (w 0x4d4099892f0196 0x1f7c1f688f7117a 0x13ec0cd83810cce 0x6400686570142))))) (q (q (q (q (w 0x29206fc5510a9a 0x277c3368ae701b2 0x1b4c48c89250e5a 0x154406f86cd0d96) (w 0xe0447b88bd0cae 0x281a052c00d0032 0x13240f582ad1962 0x2940288477010a)) (q (w 0x66c3ef80a1120a 0xb92040c4fb0102 0x1b2c4c789110e72 0x1f2042c1310d9a) (w 0x27c09a40818102 0x23dc45e880101aa 0x2040318019001a 0x19b2006c7df11a2))) (q (q (w 0x6632b89df1406 0x234403180a50019 0x1f448280810fbe 0x8245f3400d80d2) (w 0x2d2c2b684f680d3 0x31343ee8a790482 0x1bd423184390536 0x14545cc83f7168a)) (q (w 0x263c48c89110e5a 0x1b3436586d302d2 0x34482407d8702 0x10341318aa0801b) (w 0x13407c40818812 0xa943228209064e 0x34682818a809b 0x2041d18a46801b)))) (q (q (q (w 0xb142b8408184ea 0x286276800c813f 0x1d603a806d011d 0x1bda052c11d011d) (w 0x33c352823d02aa 0x414189808d01ae 0xe04163810906f2 0x9e084802681bf)) (q (w 0x1a2c1c4857f0ff5 0x23cc44d8617091e 0x2d60068005016a 0x1ed2042c1090109) (w 0x68c04040e78a8a 0x15145058897102e 0x1554042805f01ce 0x2202040c0b5001a))) (q (q (w 0x20604080858a8a 0x2d6321827113d1 0x2082056c2750159 0x1dc05686170afe) (w 0x35400681c915c6 0x2d404080778aaa 0x1a2c5244081801a 0x271c084891681cf)) (q (w 0x9d42038077076e 0x2041b880b504ce 0x1de571800d01ce 0x42402881f301e9) (w 0xa40e28233058e 0x9d44838013111e 0x2d4452800d04ce 0x34225807701ce)))))) (q (q (q (q (q (w 0x34276800d02ca 0xe3452f840e8053 0x2b43fb407786e2 0xde406a8545102e) (w 0x9d4133855500ee 0x3405a89c7001a 0x208a03bc02915c6 0x1e2c4028547015a)) (q (w 0x20600688e3111e 0x14402f80b70f5d 0x2d404088a4815b 0xa603b8029001a) (w 0x287a037c06f0475 0x13b400680290d32 0x12ec2244029801a 0x2404b80670bc6))) (q (q (w 0x30c2438c99016e 0x1ed4505853b050e 0x2eec01387f7102e 0x424225892b0aaa) (w 0x151400288d90da6 0x18c40148bd90e32 0x342a28afb001a 0x3400288f480cf)) (q (w 0x2d4c30f8bb680ef 0x4c402853b1582 0xa4084892b120e 0x32040c06700ee) (w 0x19c04080c387de 0x238c21a80de8103 0x37e43d88f511fe 0x30c014800d000a)))) (q (q (q (w 0x19e4e380670102 0x8f428a8a3f05f5 0xe0411a80ff020e 0x253c09580948103) (w 0x2e64395872d1466 0x28403340958702 0x282a033c00d016a 0x9c04240a18a8a)) (q (w 0x19c34586970142 0xfba013c029001a 0x9c512888f01be 0x19c34b8029000a) (w 0x1a2c0504027801a 0x2362050c00d00ce 0x2e205ac0050a8a 0x2da061c12f0aa2))) (q (q (w 0x1ed40288197018a 0x154405c8bbb0266 0x1fdc2aa881707da 0x236c06180cb1256) (w 0x26ea061c3811156 0x1cfc070893b08fe 0x4d402d81d70d56 0x195c2a685510172)) (q (w 0x25c44dd405b8702 0x25e435580e11276 0x3fc083805b01ae 0x22ac46d80c301f6) (w 0x1a5c34580b50a8a 0x9c138864300ce 0x195c0148381001a 0x151457d405b8142))))) (q (q (q (q (w 0x34033869700b6 0x23b403e8bba80b7 0xc408c89ef0f7e 0x190c1928d7d0c46) (w 0x150c2a0801304e2 0x23d411a80cf01ae 0x2541db8547000a 0x289401384f111aa)) (q (w 0x230c34b88e311fe 0xa4006806700b6 0x27bc21789b28063 0x166c0b488ed0a1e) (w 0x4c08c87bf1776 0x230c47f82350196 0x2c5c38e803080fb 0x23d427888d500fa))) (q (q (w 0x16c51288e3000a 0x19c34b802704e2 0x74a013c00d0052 0x1d5c37285c10b8a) (w 0x12b417d86ab1236 0x20411e80d70a2a 0x9c07f81070702 0x238c47f84f111aa)) (q (w 0x1a5c02d8a251186 0x9e006802900ce 0x13b446c40298b46 0x3400285450063) (w 0x15140a1405b8052 0x1dc02dc00d00b6 0x23b2014c02900cf 0x167403bc8d5007e)))) (q (q (q (w 0x19c013802900b6 0xa606c87b0804f 0x9c00685450d09 0x1f4c01f87d680b7) (w 0x9c02d811480cf 0x9e2d5800d801a 0x9ec02dc0a31629 0x2f0418780d7019e)) (q (w 0x34163835b0212 0x206225891480fb 0x200a04ac08b11e5 0x1ac09140a18116) (w 0x24640f88c1b0dee 0xd43d6406b858e 0xd43dc40b58fda 0x2adc44140358ff6))) (q (q (w 0x12e417240b9910a 0x37e106800c8187 0x3200bc0170019 0xa1c11940e18b4a) (w 0x3c60d4800881cf 0x228c1db809d0141 0x2f645e080d51956 0x286006809506b6)) (q (w 0x155402580691041 0x96c07585df088e 0x6cc050888d0c8a 0x238432587870e36) (w 0x231400680950a8a 0x241c006808b0896 0x342d5800d0116 0x8dc21280f08097))))))) (q (q (q (q (q (q (w 0x8aa050c4c90a5e 0x92a075c38b0b86 0x196c01740f18b4a 0x3c2017c69b0bf6) (w 0x1cbc06c86b706ca 0x11fc3be89250f0e 0x1dfc48c86571696 0x341c0817b0c96)) (q (w 0x3e634d811081eb 0xc5c0d080a30d55 0x2f0446d80d7019e 0x1c6c2a2835b0212) (w 0x3432587870daa 0x21643d804b010a 0x35c067805b062d 0x195c1ad8109031e))) (q (q (w 0x1df43c386d50e36 0x24da02dc00d0c96 0xd94048806502ee 0x1dfc48c87870d6e) (w 0x22051c00d0c96 0x132425b84bf0376 0x1fb4297802f0166 0x199c00680cb01aa)) (q (w 0x572017c2670d36 0xe3405a817b0a1e 0x192c3c386d502ae 0x6cc45a40b3801a) (w 0xe440f082f7004a 0x9cc05987ed0a5e 0x1a6c0d3802f0146 0x22144438879101a)))) (q (q (q (w 0x21ec2aa808500b6 0x96006804b0896 0x1fdc104809f17dd 0x9cc2a2808911b2) (w 0x32017c3df0506 0x10843f2405b8102 0x82411981c719a6 0x5bc141803d006a)) (q (w 0x93201ac69b04ce 0x5ec115851b0b4a 0xd942a68891071a 0x1dfc48c87870d6e) (w 0x2d2201ec00d0c96 0x112c07d80690366 0xa1c41b4081801a 0x14402f87af0992))) (q (q (w 0x1fbc10f80810262 0x203c44d8551007a 0x1e1c36a86b7006a 0xf62aa800d0c96) (w 0x2064738a0303e1 0x1960328423126d 0x1941c5864f039d 0x195c2a685510102)) (q (w 0x34325877f1232 0x10dc3ee803a80cb 0x9fc23c846312f2 0x177c49b800904f6) (w 0x34325877d0bb2 0x96c5a4403b81ae 0x19406280ad0076 0x1fbc4af854d0aa2))))) (q (q (q (q (w 0x191401e80cb01aa 0x8b444d8891101e 0xc2402d8559006a 0x12c333844b004a) (w 0x24643c386b70daa 0x1554006864b0efe 0x2202012c00d0b56 0xfb4116887b014e)) (q (w 0x34325877f1232 0x1adc04880f4806b 0xee006864b0f0e 0x2f9c46b823f193d) (w 0x288410482511172 0x29c39988d9102e 0x11fc1f6822d0882 0x195c5a5838102f6))) (q (q (w 0x2f6401a877f1232 0x3432587870e36 0x155401d8b89006b 0x1ccc1298a208077) (w 0x1cbc22083bd01ea 0xfb411687870d6e 0x2d2c1c0817b08fe 0x192c3bf89190cae)) (q (w 0xec2ac8093001a 0x94013800d0c92 0x4c02240258096 0x1b5438d807d111e) (w 0x23d4006864b0f0e 0x9445282671186 0x7cc07387be804f 0x42418b832d1776)))) (q (q (q (w 0x1c6c01286490612 0x3432587870daa 0x78a01dc02707da 0x384417403d80de) (w 0x24bc067810700a6 0x17c6a18bbb0a6a 0x223c10f803d0f7e 0x4c00b88050076)) (q (w 0x1b5439788c31046 0x23d41c087870d6e 0x1dfc48c83ed045a 0x94013804b0c96) (w 0xf1437f4025801a 0xfcc1fb8253019e 0x56c5dd80570776 0x940818a691a1a))) (q (q (w 0x1cbc02580270702 0x24643c386b70daa 0x16ac006864b0efe 0x22c4704025801a) (w 0xee045888c804f 0x30a022c08b1145 0x92025c38b06be 0x2472012c00d0b3e)) (q (w 0x8745f780ab19e6 0x1f2c4a6820901a6 0x5ea02dc7cd04ce 0x102c3e083710a36) (w 0xedc34d8267013a 0x311451c89371352 0x15442a285dd0faa 0x16940c780f30eda)))))) (q (q (q (q (q (w 0xad432b85550a4a 0x1f341da87e10fb6 0x1df449287870d6e 0x943ec805b0c96) (w 0x1f8c2af800d0896 0x343ec844b00b6 0x16e01283b50fc2 0x1f5c08e811b0489)) (q (w 0x3c412880eb00d2 0x1f2c1de847f0f86 0x5ec115855501b2 0x1f6415a81590882) (w 0x941da87e10702 0x1dfc48c87870e5e 0x16c325877d124a 0x167c01287e3001a))) (q (q (w 0x9600685ab001a 0x9a02dc07b016d 0x241c006854509d6 0x22c012809502da) (w 0x1c43e8405f801a 0x1c6c08483170daa 0x196006864b0f0e 0x234a037c08b0019)) (q (w 0x17c2c08505007e 0x17e0378025001a 0x22403a82010471 0x1be14183df043e) (w 0xb041108ac5011d 0x99c03740718346 0x33c0e1831680df 0x13945e0810901ae)))) (q (q (q (w 0x1e1c36a871b06b6 0x34325877d1222 0x4c14180ec80f7 0x82410f8075114a) (w 0x13ec4028823111e 0x19242ac818700f6 0x17c2a288f5001a 0x33c029407b8a8e)) (q (w 0xd6c27282f50772 0x8b45cc83810daa 0x1dfc48c825307da 0x192c3c3872f0d6e) (w 0x1d40154053801a 0x208c4478209043e 0x71c27d88f5100a 0xa5c029824109ee))) (q (q (w 0x243412982770a8e 0xfb41c08b99045a 0x1cbc35b891900f6 0x151432587870efe) (w 0x17c0c385590c92 0x131c038402b801a 0x13c3db88190ff2 0x166403b404f9132)) (q (w 0x12a029c00d0a8a 0x1dfc48c87870d6e 0x1c62a280768097 0xae015802500a5) (w 0x205c4408267005d 0x192c3c386b7112e 0x18443f402f801a 0x1ee2758053912a))))) (q (q (q (q (w 0x341ad80a3005e 0x1f603d88e2805f 0xbe006835b005e 0x205c3fb806f1101) (w 0x1be03d88c7112e 0x42418b827b0a79 0x33c03784e51782 0x9401780d701aa)) (q (w 0x1b5438d802b00be 0xbe006864b0f0e 0x157c1e581af04d1 0x2f0408480c10e2a) (w 0x1c6c3bf82c709ca 0x24443c386b70daa 0x195c006864b0efa 0x160409d800c80df))) (q (q (w 0x1bc03dc00d00f6 0x12c1128bbe80df 0x192c3c386b70e36 0x11840404085801a) (w 0x1c7c3a883d50a3a 0x50404282db12f2 0xc5c0fe81fb00d6 0x42406087eb035e)) (q (w 0x1c6c16384e51782 0x24643c386b70daa 0x192c3be89110efe 0xbc037807b001a) (w 0xbe015805f004a 0xbc46684eb11b5 0x359a017c02b004a 0xe641ad406b8206)))) (q (q (q (w 0x32037c00d09ca 0x207409d407b80fa 0x1ac037858100fb 0x2f0408081af079a) (w 0x24442aa807b058e 0x1df438d86d50d6e 0xbc081864b0f0e 0xbe015800d004a)) (q (w 0x1a446481df0149 0x1ecc12880eb007a 0x1ccc10f80791442 0x20543fa887f0882) (w 0x1cbc27588cb114e 0x2f642aa83ed045a 0x8ac23f87870e36 0x5ec325877f1232))) (q (q (w 0x28f201ec00d0702 0x51402586fd0ea2 0xfb411686b7007a 0x1cbc3be892501b2) (w 0x2464115847f0f0e 0xe040bd864b0efe 0x155401a403d801a 0xd402589a8806b)) (q (w 0x8b44558441077a 0x1df449280d907da 0x8ac23f87870e5e 0x5ec325877f1232) (w 0x6da01ac00d0702 0x22cc0e381c100a2 0x5c21080df052e 0xf40ab80d5146e)))))))) (q (q (q (q (q (q (q (w 0x1c6c3978bd9006a 0x246411687870d6e 0x341f6864b0efe 0x5c40e88e2802f) (w 0x9402f802b005e 0x229c2a68018802f 0xfb411680d509d6 0x192c3bf89190aa2)) (q (w 0x92a01ac00d0702 0x1adc0a2804b0b32 0x1df43c38925024e 0x1dfc48c822b08fe) (w 0x341c0817b0c96 0x1e402d87b4807b 0x205c00c873309fa 0xd43fb88c71156))) (q (q (w 0x154423f803d01aa 0xe042aa817b0456 0x246411687870e5e 0x341f6864b0efe) (w 0x9400b858100fa 0x17c017802b001a 0x3401f8d24802f 0xbe2d3800c8057)) (q (w 0x21c402583810051 0x1e1c35b86d50e5e 0x34325877d124a 0x2334006806500a6) (w 0x45a014c4eb114e 0x277c5a5847f0e66 0x1e1c39786570702 0x34325877f1232)))) (q (q (q (w 0x18410b80f8806b 0x3543fa8035112a 0x342ac86490052 0x17c00b84eb119a) (w 0x942758815004a 0x151401540298aaa 0x5c012802902ce 0xd601780168053)) (q (w 0xf601480251039 0x1adc39788af00b1 0x192c3bf89190f0e 0xbc01f8381001a) (w 0x38a017c01700be 0x309c49780cf121e 0x22bc0c3804f00ba 0xbc01f803511ae))) (q (q (w 0x1e1c36a801700be 0x343258785129e 0xa601488ff007a 0xa401e85470055) (w 0x3432484fb002e 0x13ac3ea4017807a 0x151401280170fa6 0x13cc00bc0170fc6)) (q (w 0x7c2778016804b 0x13ac5a44029802e 0x44c00880ec8057 0xa94104804d0026) (w 0xa42a2888f002e 0x4a406881388023 0x241c017c00d002e 0x246408580110ad2))))) (q (q (q (q (w 0x22c014864b0efe 0xba01ac00d07da 0xe3c06880830002 0x1adc38d80170252) (w 0x34014864b0f0e 0x24640858035118a 0x1604325808b0efe 0x6008800d07da)) (q (w 0x4a4171815305c9 0x1514000402f802e 0x241a000c0250052 0x47a012c00d0116) (w 0xba01ac6c50dd2 0x7c2017c2c7021e 0x151c5c783d50a2a 0xbc490831704f6))) (q (q (w 0x2b2400d80350e42 0x4a415a82e305ca 0x1adc38d82c7002e 0x192c3bf89190f0e) (w 0x6e014800d01a2 0xc2a017c0011149 0x10141db801301d2 0x151c014403584ce)) (q (w 0xf44ad8034807b 0x192c3c3871b058e 0x6c1b8802901a2 0x1604000800d0116) (w 0x5c0178171004a 0x151401440018022 0x342cf88f50002 0x600b84f311aa)))) (q (q (q (w 0x2008c4ef003d 0x7a000c0290a8a 0x208200dc4ef0a8a 0x2adc47a401f8116) (w 0x16ac4f5402591da 0x4400b8001001a 0x22c2e94001802e 0x442a28160801b)) (q (w 0x2c0c9400d801a 0x1c8c04a40118076 0xf0c01f88d30b3e 0x44483800d0fc2) (w 0x6f445140118002 0x4604580010022 0x36006803f0759 0x2ce425b85e309b5))) (q (q (w 0xf74310865f07a6 0x14b42e48691198e 0x44481800d11be 0xbb4505400d8002) (w 0x138405d4011801a 0x400385d4802f 0x13b42a281e88053 0x44014800c805f)) (q (w 0x59c2a2821a806b 0xd42768005007e 0x8540144035801a 0x4401a8005007e) (w 0x5ac1d9400d801a 0x9e4169800100e6 0x3bc157835305c2 0x774006866705fa)))))) (q (q (q (q (q (w 0xb4240824e8023 0xe1c21187c104e6 0x6cc2df822b1202 0x167c2a887d9156e) (w 0x1dfc397891907e2 0x19c32589370f0e 0x77432b82fd0ad2 0x1f3400083c3001a)) (q (w 0x15140f484ef0fbe 0x16fc1a885768053 0x14640bd84cd06e2 0x7da01ac00105fa) (w 0x7a40008021024a 0x2bc3ef87c1006a 0x7740148021050a 0x19a014c001001a))) (q (q (w 0x6c3ef85690b56 0x8400840298052 0xa446740118002 0x27ba008c0110b56) (w 0x2412010c00103ce 0x1f8a008c0290022 0x9e2008c0110052 0x2ba014c25501ca)) (q (w 0x8a01ac001050a 0xa1413383711432 0x16fc44b83db0456 0x236455b828d0366) (w 0x205c01f80430b3e 0x77409485550a8a 0x192c3be877f1232 0x1da011c001001a)))) (q (q (q (w 0x44011803d8ad2 0x133c2d9873e8097 0x15c1088003006e 0xbec2a18bcb002a) (w 0x21ec2cf819f025e 0x1e1c36a871b0612 0x24442a08785129e 0x4084864b0efa)) (q (w 0xde0068023114a 0x1f4418780cb0985 0x714119805103e6 0x4240ee82fd04ce) (w 0xdc026c001050a 0x1e1c36a871b0096 0x8c47180110c96 0x161446540238022))) (q (q (w 0x8a4146862b0622 0x1c6c08486570786 0x192c3be89250f0e 0x1bec29a86bc806f) (w 0xdc03b404b8d56 0x15a401f804d112a 0x192c3c386d50e36 0x10dc1244037801a)) (q (w 0xfc418885b1059a 0xf0c1148bd50c56 0x1cbc08486570b3e 0x1dfc48c87870e36) (w 0x13e325877d124a 0xa5421983b717f9 0x93c10280970b22 0x23d405085cd0bd2))))) (q (q (q (q (w 0x120410787bf004a 0x77417e8569005a 0x60c10940258002 0x2f2c24a8203089a) (w 0x330c1c38a37019a 0x21ec4118025100a 0x1dfc48c872f0612 0x42436a8bbb1222)) (q (w 0x1e1c01b804f0b3e 0x96006864b0efa 0x9448483c10071 0x93a012c00d0c96) (w 0x7e201cc20f008e 0x23c01c82d3125a 0xedc115837101ba 0x8fc0d981bf0b7e))) (q (q (w 0x342cf889b156e 0x94452800103ba 0x1b5438d877d009a 0x192c3bf89190f0e) (w 0x8e0118011006e 0xfc008812909f5 0xa60008028804b 0xf840e28cc50465)) (q (w 0x774142802904ce 0x26a01bc00105fa 0xfcc09983710152 0x18ac0cd87270d96) (w 0x4242aa83c3103e 0xe64828001005a 0x982026c3c31209 0xe608480391602)))) (q (q (q (w 0xfc00688d1086a 0x8c012804d0022 0x7e430e8592809f 0x200445f802d0416) (w 0x10cc1b8838701ba 0x408480390162 0x159c55b823f0b7e 0x34026804f11e2)) (q (w 0x44011803f03ba 0x2282012c001004a 0x8e0118025006e 0x2b3452c80c9187d) (w 0x21ec37c86a5099e 0x2332012c1090612 0x18c01286f7007e 0x23400a890f03ea))) (q (q (w 0x1c6c0848bcb092a 0x1df448887870daa 0x8c008800d0c96 0xde01f8a74804b) (w 0x8bc0ae80990a3d 0x2f2c34d805114a6 0x225440a85450086 0x16ac2aa8109007e)) (q (w 0x9600880250046 0x9401185ab0079 0x1b2c2ec817c804b 0xf0c08481330ee6) (w 0x2c9402340398cae 0x5340a788bf049e 0x8423887f30a1a 0x185c16f83db0ace))))))) (q (q (q (q (q (q (w 0x2fa01ec0010c36 0x52c18788bf088a 0xff45928c2f06de 0x17cc2fd850f0b7e) (w 0xf425b85df0ac2 0x8408486170c3a 0x49449c869b0ace 0x207c1ed854511be)) (q (w 0xe445082df0aaa 0x234403185a311e2 0x340088023007e 0x244c3668919004a) (w 0x1fca010c0010d96 0x93c23881ad03de 0x8409b85e10bbe 0xbf436589131222))) (q (q (w 0x151446f82df0ace 0x234401185a311e2 0x40128011007e 0x132400e8b0e8043) (w 0x4240108bbb0f76 0xf6c2a288df0d36 0x228416f8555103e 0x18c2d188f10072)) (q (w 0x44011803f11a2 0x1540008025001a 0x2414012854511be 0x764e38011804a) (w 0x862d5803f10fd 0x8e28d81830495 0x17841b8891d03f1 0x16fc127822b040a)))) (q (q (q (w 0x15a444280b90366 0xb417e8481001a 0x23a012c00103ba 0x71411983e10082) (w 0xa14133817e8073 0x2aa406e887903ca 0x223c115802506e2 0x141c05c823f0b7e)) (q (w 0x2464275887f0b3e 0x15a40ee864b0efe 0x7400680110cce 0x7600880210002) (w 0x8cc07682ef0595 0x860008207054e 0x6740148337011e 0xb4417e81dd054e))) (q (q (w 0x2c01b80258002 0xe200ec001003a 0xbf40ee802904ce 0x8445f40378002) (w 0xa9c0ce8029066e 0x222c16882fd03ba 0x168c000801d0022 0x2c478803f11a2)) (q (w 0x400e80111116 0x13d43f1802f0017 0x1c9413040118016 0x4241e1854502ce) (w 0xc741508188803b 0x191a010c001067e 0x6e414b82871446 0x238c01088050ac6))))) (q (q (q (q (w 0x34333856900ee 0xfb4276847b000a 0xbf40ee8029011e 0x4005800707c2) (w 0x13c4002801d001b 0x11ec276801106e2 0x4005800703ba 0x22042a2800c8023)) (q (w 0x3600584ed0022 0x13b4278821b02cd 0x3400580050a8a 0x1401f82148023) (w 0x36008800d0016 0x3400380371485 0x2d02008c0010016 0x168c44d84530a8a))) (q (q (w 0x2c002801102ca 0x6d2008c001001a 0x40058007006e 0x1c2d18030800f) (w 0x44005800502ca 0x15a40384007801a 0x27c400380250b46 0x320a006c00b000a)) (q (w 0x327c12183e9002e 0x13b44718555102e 0xcdc32182fd0502 0x1c00582b905a2) (w 0x9e2003c001001a 0x415b400b8002 0x4600082ce801b 0xb200bc00105c1)))) (q (q (q (w 0x4072401d8002 0x9600080f68043 0xb42016c00105d1 0x419f402f8002) (w 0xde000858a8063 0xd1201cc0010681 0x41a3403d8002 0xe0008002807f)) (q (w 0xdb2020c00106d5 0x408640438002 0x13600081ca808f 0xb0a027c0010855) (w 0x40de40538002 0x126000804880ab 0x49202bc001018d 0x424040598002))) (q (q (w 0x176000828480b7 0xa9a02fc00103b5 0x40ea40618002 0x19600081fe80c7) (w 0x3a033c00100fd 0x406d400f8002 0x1a602e80588003 0x23a035ca0b1205)) (q (w 0x11e016804f008e 0x860108025011d 0xb4012805f0015 0x81c01f80468017) (w 0x19c64183210402 0x101201fc061005e 0x11e02b819907b6 0x5a02bc05d01f9)))))) (q (q (q (q (q (w 0x99c023401780be 0x5a01ac03500c6 0xd200bc08f004a 0x1c201402580ba) (w 0x5e0278016806b 0x11e036820b00ad 0xc82024c5a50091 0x13e030820107ca)) (q (w 0x15e03082071895 0x240a022c0451141 0x22c475405580aa 0x50a02fc00711d2) (w 0x1446c88d70b36 0x151401388df00cf 0x23f40ba4027800e 0x4241e18a110c56))) (q (q (w 0x1e1c38d81e911ae 0x225c325877d124a 0x1d6a036c0070a8a 0x36428d85130aa2) (w 0x1043fb838702f6 0x1840058c9f009e 0x155440b88db1156 0x246445c877d124a)) (q (w 0xbc46b86570efe 0x192c3c3872f15ce 0x1c2a28897004e 0x9c03688810002) (w 0x151403340018a8a 0x151400088df000e 0x1c2a289588003 0x8ac28d8cd680cf)))) (q (q (q (w 0x236c45588d702f6 0x1514325877f1232 0x11c463406d800e 0x1b41b88017006a) (w 0x128c0df8a39079e 0x943fb806711b2 0x1df4492800100ba 0x155440b80270c96)) (q (w 0x169c2a288df03d2 0x1c2a288df11ae 0x940248880804b 0x42a288d711be) (w 0x51c0b24001800e 0x151446b8001000a 0x13b402f4001800e 0x6c3eb40258002))) (q (q (w 0xb342114027800e 0x2f542a8827d0b0a 0x2ff411483f10622 0x1cbc32b83c30212) (w 0x1dfc48c87870e36 0xd6325877d124a 0x8aa013c025004e 0x24641c3817b0046)) (q (w 0x1e1c3978ae70efe 0x13a011c0250c96 0x2c020821f014a 0x3640114041805e) (w 0x24943c3872f070e 0x8e012864b0efa 0x1c44180430081 0x8c3fc84eb0f36))))) (q (q (q (q (w 0x42aa8819004e 0x1e6c02e4023800e 0x155440c805909d6 0x1c00080231132) (w 0x23a427680008047 0x192011c0070046 0x872008c01107d6 0x2f2c5538051052e)) (q (w 0xc8c1db832701f6 0xbc03086450412 0x240a48178804b 0x17842ef8031049e) (w 0x2f7c13780870bee 0x6c414384c902e6 0x13ac2924009800e 0xc62aa880c804f))) (q (q (w 0x16944a18007004d 0x9e01180010ab2 0x6e013801b0fbd 0x5440ba858517f9) (w 0x192c01882230786 0x155400f85970046 0xa3404a401f830a 0x1ef41888bfd0b0a)) (q (w 0x1c6c01d81090786 0x9e3be89250f0e 0x40138035051d 0xac013c0070c96) (w 0x6c000806100ba 0x943094031800e 0x9e0038001004e 0xd604580550089)))) (q (q (q (w 0xedc2f08037080d 0x17642aa89371036 0x99c0088599090a 0x8c000801f0d36) (w 0x3a008c0070cce 0x203c40d869b0c8a 0x400885990aaa 0xaa007c0270046)) (q (w 0x4016800f00b2 0x9c01a8007004e 0x36ba007c01b0062 0x1c030888b017a) (w 0x27940ca80088023 0x645dd83710f76 0x23dc2ac878d0d96 0x66c0ab8903117a))) (q (q (w 0x13ac468801d0a5e 0x10ec55240098002 0x244c492862b0622 0x245e488008033) (w 0x15442a680190e4e 0x166c6d7400991e2 0x42400480230002 0x240c004c48b0786)) (q (w 0x17445080010022 0x6c00780611116 0x122c658803e8023 0x2f4445802f0016) (w 0x156403584eb11a2 0x2200cc0070002 0x3c00880190cce 0x7440040098036))))))))) (q (q (q (q (w 0xb41b88387001a 0xe4436804c801b 0xb400b8021011e 0x89c11840178016) (w 0xf4031825f0196 0x81c02b83b71906 0x207c0208cb1002e 0xbc005800d0aaa)) (q (w 0x199c01680091116 0x3c008801907da 0x1a424540098036 0x3c00488a10002) (w 0x2e01185a70013 0x2c0118b070011 0x600084ed0002 0x1664000800711d9))) (q (q (w 0x2400089048013 0xddc1dc83f28013 0x3600087e28017 0x4006801300a5) (w 0x450687e2801b 0x764001400f800e 0x540288033041e 0x7402d812f0266)) (q (w 0x4240168013100a 0x43c386d50e36 0x334019804a8007 0x2c0998495002a) (w 0x23fc2258003025e 0x1cbc04589070212 0x22b400087870daa 0x21ec447800f0c96)))) (q (q (q (w 0x448280070002 0x9400088f48007 0x24140018009001a 0x2b0447a40038002) (w 0x40018005800a 0xc27888d5000e 0x1740d540038002 0xb402e802900ea)) (q (w 0x400188a50026 0x448288ad0007 0x1c0008005000e 0xe000800311aa) (w 0x1c00180011a61 0x400188ed0242 0xe 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h43 h44 h47 h52 h58 h59 h64 h81 h106 h107 h108 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2724715 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3958,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,Z1646,(R u57 Z2924 57)⟩,⟨⟨Z247,Z4056,Z247,Z247⟩,(R u85 Z1156 85),(R u101 Z1932 101),Z3209⟩,⟨⟨Z518,(R Z4161 u127 127),Z518,Z518⟩,Z1337,(R u37 Z2281 37),Z3546⟩,⟨Z724,Z1513,Z2594,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u52 Z1008 52),Z1712,(R u121 Z2940 121)⟩,⟨⟨(R Z352 u69 69),Z4076,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1199,(R u101 Z1996 101),Z3318⟩,⟨(R Z561 u107 107),Z1388,Z2358,Z3609⟩,⟨Z810,Z1540,(R u52 Z2656 52),Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4015 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1798,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1228 120),(R u120 Z2053 120),Z3395⟩,⟨Z645,Z1432,(R u47 (R u43 Z2383 43) 47),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1559,Z2770,Z3918⟩⟩,⟨⟨⟨Z160,Z4035,Z160,Z160⟩,(R u85 Z1104 85),(R u37 Z1873 37),(R u121 Z3138 121)⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,Z1305,(R u108 (R u106 Z2158 106) 108),Z3489⟩,⟨(R Z695 u16 16),(R u85 Z1478 85),(R Z2485 u111 111),Z3774⟩,⟨Z926,Z1587,(R u120 Z2839 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,Z1655,(R u57 Z2928 57)⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,(R u85 Z1166 85),(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u43 Z522 43),Z1341,(R u101 Z2320 101),Z3564⟩,⟨Z771,Z1517,Z2636,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3985,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u106 Z1753 106),(R u121 Z2944 121)⟩,⟨⟨Z392,Z4080,Z392,Z392⟩,Z1216,Z2011,Z3323⟩,⟨Z565,Z1392,Z2365,Z3615⟩,⟨Z814,Z1544,(R u52 Z2663 52),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R Z1815 u107 107),Z3052⟩,⟨⟨Z455,Z4106,Z455,Z455⟩,(R u57 Z1242 57),(R u120 Z2057 120),Z3418⟩,⟨Z654,Z1437,(R u47 Z2390 47),Z3719⟩,⟨Z894,Z1563,(R u120 Z2790 120),Z3923⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1891 101),Z3178⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,(R Z1313 u58 58),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3501⟩,⟨Z706,(R u85 Z1488 85),Z2541,Z3816⟩,⟨(R Z930 u81 81),(R Z1603 u127 127),(R u120 Z2887 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3967,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z982,Z1659,(R u121 Z2932 121)⟩,⟨⟨(R Z298 u69 69),Z4065,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1941 101),(R u120 Z3304 120)⟩,⟨Z539,(R (R Z1366 u28 28) u59 59),Z2332,Z3572⟩,⟨(R Z775 u111 111),Z1529,(R Z2643 u116 116),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3993,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,Z1761,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,Z1220,Z2029,Z3331⟩,⟨(R (R Z589 u28 28) u44 44),Z1423,Z2369,Z3620⟩,⟨Z818,Z1548,(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,Z1076,(R u52 Z1837 52),(R u108 Z3097 108)⟩,⟨⟨Z465,Z4111,Z465,Z465⟩,(R u121 Z1265 121),(R u121 (R u106 Z2096 106) 121),Z3436⟩,⟨(R Z668 u69 69),Z1443,(R u47 (R u43 Z2399 43) 47),Z3749⟩,⟨Z903,Z1572,(R u120 Z2794 120),Z3927⟩⟩,⟨⟨⟨Z180,Z4045,Z180,Z180⟩,Z1128,(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,Z1319,(R u108 (R u106 Z2263 106) 108),Z3515⟩,⟨Z714,Z1500,Z2577,Z3824⟩,⟨(R Z934 u81 81),(R (R Z1628 u28 28) u64 64),(R u120 Z2901 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3973,(R u1 Z41 1),(R u1 Z41 1)⟩,Z990,(R u101 (R u65 Z1692 65) 101),(R u121 Z2936 121)⟩,⟨⟨Z335,Z4071,Z335,Z335⟩,Z1187,(R u47 (R u37 Z1969 37) 47),(R u120 Z3308 120)⟩,⟨Z546,Z1373,Z2345,Z3578⟩,⟨Z806,Z1536,(R u52 Z2649 52),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u116 116),(R u43 Z1782 43),(R u121 Z2979 121)⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,(R u120 Z1224 120),Z2046,Z3340⟩,⟨(R u108 Z609 108),Z1427,(R u106 Z2373 106),Z3656⟩,⟨Z823,Z1554,(R u101 (R u85 Z2742 85) 101),Z3911⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,(R u21 Z1081 21),(R u108 Z1855 108),(R u57 Z3111 57)⟩,⟨⟨Z476,Z4134,Z476,Z476⟩,(R u121 Z1277 121),(R u108 (R u106 Z2145 106) 108),Z3447⟩,⟨Z678,Z1447,Z2435,Z3760⟩,⟨Z922,Z1580,Z2806,Z3933⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,(R u21 Z1133 21),Z1905,Z3205⟩,⟨⟨Z506,Z4157,Z506,Z506⟩,Z1328,(R u108 Z2269 108),Z3522⟩,⟨Z720,Z1506,(R Z2590 u116 116),Z3835⟩,⟨Z945,Z1634,(R u120 Z2909 120),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z968,Z1647,(R u57 Z2925 57)⟩,⟨⟨Z267,Z4057,Z267,Z267⟩,(R u85 Z1157 85),(R u101 Z1933 101),Z3210⟩,⟨⟨(R u43 Z519 43),Z4165,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1338,(R u37 Z2284 37),Z3547⟩,⟨Z751,Z1514,Z2610,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),(R u106 Z1749 106),(R u121 Z2941 121)⟩,⟨⟨(R Z379 u16 16),Z4077,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1205 u56 56),(R u101 Z1997 101),Z3319⟩,⟨(R Z562 u107 107),Z1389,Z2359,Z3610⟩,⟨Z811,Z1541,(R u52 Z2657 52),Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),Z1801,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z446 65),(R Z4101 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1229,(R u120 Z2054 120),Z3412⟩,⟨Z647,Z1433,(R u47 (R u43 Z2387 43) 47),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),Z1560,Z2771,Z3919⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3150 121)⟩,⟨⟨(R u106 Z492 106),(R Z4140 u127 127),(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1310 u28 28) u58 58),(R u106 Z2168 106),Z3491⟩,⟨(R Z697 u16 16),(R u85 Z1481 85),Z2488,Z3776⟩,⟨Z927,Z1591,(R u120 Z2842 120),(R Z3939 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1656,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,(R u85 Z1167 85),(R u101 Z1938 101),(R u120 Z3301 120)⟩,⟨(R u43 Z528 43),(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3566⟩,⟨(R Z772 u111 111),Z1518,Z2639,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,Z1754,(R u121 Z2945 121)⟩,⟨⟨Z393,Z4085,Z393,Z393⟩,(R u120 Z1217 120),Z2016,Z3325⟩,⟨(R (R Z586 u16 16) u28 28),Z1393,(R u106 Z2366 106),Z3616⟩,⟨Z815,Z1545,(R u52 Z2667 52),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4021,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),Z1818,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R u57 Z1245 57),Z2059,Z3432⟩,⟨Z656,Z1438,(R u47 Z2392 47),Z3722⟩,⟨Z897,Z1566,(R u120 Z2791 120),Z3924⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u85 Z1110 85),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u106 Z498 106),Z4146,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1314 u28 28) u58 58),(R u108 (R u106 Z2260 106) 108),Z3505⟩,⟨Z708,(R u85 Z1490 85),(R u52 Z2553 52),Z3817⟩,⟨(R Z931 u81 81),(R Z1605 u127 127),(R u120 Z2888 120),Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,(R Z983 u81 81),(R u37 (R u1 Z1672 1) 37),(R u121 Z2933 121)⟩,⟨⟨Z331,Z4066,Z331,Z331⟩,(R u85 Z1171 85),Z1957,(R u120 Z3305 120)⟩,⟨Z541,(R Z1367 u59 59),Z2339,Z3574⟩,⟨(R Z776 u111 111),Z1530,(R Z2644 u116 116),Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u116 116),Z1765,(R u121 Z2976 121)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,(R u120 Z1221 120),(R Z2034 u56 56),Z3333⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1424,Z2370,Z3645⟩,⟨Z819,Z1550,(R u37 (R u21 Z2719 21) 37),Z3906⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,(R u21 Z1077 21),(R Z1840 u44 44),(R Z3100 u116 116)⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,(R u121 Z1268 121),(R u121 (R u106 Z2100 106) 121),Z3437⟩,⟨(R Z669 u69 69),Z1444,(R u47 (R u43 Z2400 43) 47),Z3752⟩,⟨Z906,Z1574,Z2796,Z3928⟩⟩,⟨⟨⟨Z181,Z4047,Z181,Z181⟩,Z1129,(R u101 Z1898 101),Z3193⟩,⟨⟨(R u106 Z503 106),Z4152,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1322,(R u108 (R u106 Z2264 106) 108),Z3517⟩,⟨Z717,Z1501,Z2586,Z3825⟩,⟨Z936,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 (R Z2906 u116 116) 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,Z992,(R u101 (R u65 Z1698 65) 101),(R u121 Z2937 121)⟩,⟨⟨Z343,Z4072,Z343,Z343⟩,Z1190,(R u47 (R u37 Z1972 37) 47),(R u120 Z3310 120)⟩,⟨Z550,Z1375,Z2349,Z3579⟩,⟨Z807,Z1537,(R u52 Z2650 52),Z3881⟩⟩,⟨⟨⟨Z113,Z4006,Z113,Z113⟩,(R Z1041 u116 116),(R u43 Z1785 43),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,Z1225,(R u120 Z2047 120),Z3341⟩,⟨Z612,Z1428,(R u106 Z2374 106),Z3661⟩,⟨Z825,Z1556,(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,(R u21 Z1083 21),(R u108 Z1859 108),(R u57 Z3112 57)⟩,⟨⟨(R Z481 u42 42),Z4135,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u121 Z1280 121),(R u108 (R u106 Z2147 106) 108),Z3452⟩,⟨Z691,(R u21 Z1449 21),(R u47 Z2437 47),Z3762⟩,⟨Z923,Z1582,Z2824,Z3934⟩⟩,⟨⟨⟨Z186,Z4051,Z186,Z186⟩,(R u21 Z1140 21),(R u37 Z1908 37),Z3206⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,Z1331,(R u108 (R Z2274 u107 107) 108),Z3524⟩,⟨Z721,Z1507,(R Z2591 u116 116),Z3854⟩,⟨Z954,Z1640,(R u120 (R Z2910 u116 116) 120),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3960 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z969,Z1653,(R u57 Z2926 57)⟩,⟨⟨Z284,Z4058,Z284,Z284⟩,(R u85 Z1158 85),(R u101 Z1934 101),(R u47 Z3227 47)⟩,⟨⟨Z520,(R Z4166 u127 127),Z520,Z520⟩,Z1339,(R u101 Z2310 101),Z3551⟩,⟨Z753,Z1515,Z2613,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3981,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1016,Z1750,(R u121 Z2942 121)⟩,⟨⟨Z381,(R Z4078 u127 127),Z381,Z381⟩,Z1213,(R u101 Z2000 101),Z3321⟩,⟨(R Z563 u107 107),Z1390,(R u106 Z2361 106),Z3613⟩,⟨Z812,Z1542,(R u52 Z2661 52),Z3897⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),Z1810,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z447 65),(R Z4102 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2055,Z3415⟩,⟨Z648,Z1434,(R u47 (R u43 Z2388 43) 47),Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),Z1561,Z2773,Z3920⟩⟩,⟨⟨⟨Z164,Z4037,Z164,Z164⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R Z3155 u127 127)⟩,⟨⟨(R u106 Z495 106),Z4141,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1311 u28 28) u58 58),(R u47 (R u43 Z2183 43) 47),Z3495⟩,⟨Z702,(R u85 Z1482 85),Z2511,Z3789⟩,⟨Z928,Z1596,Z2851,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3965,(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,Z1657,(R u121 Z2930 121)⟩,⟨⟨Z293,Z4063,Z293,Z293⟩,(R u85 Z1168 85),(R u101 Z1939 101),Z3302⟩,⟨(R u43 Z531 43),(R (R Z1364 u28 28) u59 59),(R Z2325 u111 111),Z3569⟩,⟨(R Z773 u111 111),Z1519,(R Z2641 u116 116),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,(R u106 Z1755 106),(R u121 Z2973 121)⟩,⟨⟨Z395,Z4086,Z395,Z395⟩,(R u120 Z1218 120),Z2022,Z3327⟩,⟨(R (R Z587 u16 16) u44 44),Z1421,(R u106 Z2367 106),Z3618⟩,⟨Z816,Z1546,Z2700,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u52 Z1828 52),(R u108 Z3088 108)⟩,⟨⟨Z460,Z4108,Z460,Z460⟩,(R u57 Z1248 57),Z2064,Z3433⟩,⟨Z657,Z1439,(R u47 (R u43 Z2394 43) 47),Z3742⟩,⟨Z898,Z1570,(R u120 Z2792 120),Z3925⟩⟩,⟨⟨⟨Z177,Z4043,Z177,Z177⟩,(R u85 Z1111 85),(R u101 Z1894 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z499,(R Z4147 u127 127),Z499,Z499⟩,Z1315,(R u108 (R u106 Z2261 106) 108),Z3510⟩,⟨Z710,(R u85 Z1493 85),(R u52 Z2554 52),Z3820⟩,⟨(R Z932 u81 81),Z1606,(R u120 Z2889 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z988 u81 81),(R u37 (R u1 Z1677 1) 37),(R u121 Z2934 121)⟩,⟨⟨Z333,Z4067,Z333,Z333⟩,Z1180,Z1958,Z3306⟩,⟨Z543,Z1369,Z2343,Z3575⟩,⟨Z804,Z1532,(R Z2645 u116 116),Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1038 u116 116),(R u43 Z1773 43),(R u121 Z2977 121)⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,Z1222,(R u120 Z2043 120),Z3337⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1425,Z2371,Z3649⟩,⟨Z820,Z1551,(R u37 (R u21 Z2720 21) 37),Z3909⟩⟩,⟨⟨⟨Z149,Z4028,Z149,Z149⟩,(R u21 Z1078 21),(R u108 Z1846 108),Z3105⟩,⟨⟨Z471,(R Z4113 u127 127),Z471,Z471⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3439⟩,⟨(R Z670 u69 69),Z1445,(R u47 (R u43 Z2401 43) 47),Z3756⟩,⟨Z920,Z1577,Z2797,Z3931⟩⟩,⟨⟨⟨Z183,Z4048,Z183,Z183⟩,(R u21 Z1130 21),(R u101 Z1901 101),Z3198⟩,⟨⟨(R u106 Z504 106),(R Z4153 u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1325,(R u108 (R u106 Z2265 106) 108),Z3519⟩,⟨Z718,Z1503,(R Z2588 u116 116),Z3830⟩,⟨Z941,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 (R Z2907 u116 116) 120),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3975,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121)⟩,⟨⟨Z346,Z4073,Z346,Z346⟩,Z1193,(R u101 Z1985 101),(R Z3313 u127 127)⟩,⟨Z555,Z1384,(R Z2351 u42 42),Z3591⟩,⟨Z808,Z1538,(R u52 Z2651 52),Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1045 21),Z1788,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1226 120),(R u120 Z2049 120),Z3351⟩,⟨Z618,Z1429,Z2375,Z3663⟩,⟨Z829,Z1557,(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨Z158,(R Z4033 u127 127),Z158,Z158⟩,(R u21 Z1085 21),(R u108 Z1862 108),(R u57 Z3118 57)⟩,⟨⟨(R Z484 u42 42),Z4136,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1282 u81 81),(R u108 (R u106 Z2154 106) 108),Z3456⟩,⟨(R Z692 u16 16),Z1470,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨Z924,Z1584,(R Z2829 u56 56),Z3935⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R u21 Z1142 21),(R u37 Z1910 37),Z3207⟩,⟨⟨Z515,Z4159,Z515,Z515⟩,Z1335,Z2276,Z3525⟩,⟨Z722,Z1511,Z2592,Z3858⟩,⟨Z956,Z1643,(R u120 (R Z2911 u116 116) 120),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3961,(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z1654,(R u57 Z2927 57)⟩,⟨⟨Z287,Z4059,Z287,Z287⟩,(R u85 Z1159 85),(R u101 Z1936 101),(R u47 Z3231 47)⟩,⟨⟨(R u43 Z521 43),(R Z4167 u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1340,(R u101 Z2311 101),Z3563⟩,⟨Z767,Z1516,(R Z2620 u59 59),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,(R u106 Z1752 106),(R u121 Z2943 121)⟩,⟨⟨Z387,Z4079,Z387,Z387⟩,(R u120 Z1215 120),(R Z2009 u111 111),Z3322⟩,⟨(R Z564 u107 107),Z1391,(R u106 Z2362 106),Z3614⟩,⟨Z813,Z1543,(R u52 Z2662 52),Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4019,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R Z1813 u107 107),(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u65 Z449 65),Z4105,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),(R u120 Z2056 120),Z3417⟩,⟨Z650,Z1435,(R u47 (R u43 Z2389 43) 47),Z3716⟩,⟨Z883,Z1562,(R Z2776 u56 56),Z3922⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,(R u85 Z1108 85),(R u101 Z1890 101),Z3158⟩,⟨⟨Z496,Z4143,Z496,Z496⟩,(R (R Z1312 u28 28) u58 58),(R u47 (R u43 Z2188 43) 47),Z3500⟩,⟨Z705,(R u85 Z1487 85),(R u121 Z2516 121),Z3810⟩,⟨Z929,(R Z1601 u127 127),(R Z2858 u127 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1658,(R u121 Z2931 121)⟩,⟨⟨(R Z296 u69 69),(R Z4064 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R u101 Z1940 101),Z3303⟩,⟨(R u43 Z532 43),(R (R Z1365 u28 28) u59 59),Z2329,Z3570⟩,⟨(R Z774 u111 111),Z1527,(R Z2642 u116 116),Z3874⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z1027,(R u106 Z1758 106),(R u121 Z2974 121)⟩,⟨⟨Z400,Z4087,Z400,Z400⟩,Z1219,Z2026,Z3328⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1422,(R u106 Z2368 106),Z3619⟩,⟨Z817,Z1547,(R u37 (R u21 Z2710 21) 37),Z3903⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u52 Z1830 52),(R u108 Z3090 108)⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,(R u57 Z1251 57),(R u57 (R u43 Z2080 43) 57),Z3434⟩,⟨Z660,Z1441,(R u47 (R u43 Z2395 43) 47),Z3747⟩,⟨Z901,Z1571,(R u120 Z2793 120),Z3926⟩⟩,⟨⟨⟨Z179,Z4044,Z179,Z179⟩,(R u85 Z1112 85),(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4149,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1316,(R u108 (R u106 Z2262 106) 108),Z3512⟩,⟨Z712,Z1496,(R Z2566 u58 58),Z3823⟩,⟨(R Z933 u81 81),(R (R Z1627 u16 16) u28 28),(R u120 Z2894 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u37 (R u1 Z1678 1) 37),(R u121 Z2935 121)⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,Z1182,(R u47 (R u37 Z1960 37) 47),(R u120 Z3307 120)⟩,⟨Z544,Z1372,Z2344,Z3577⟩,⟨Z805,Z1533,Z2646,Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4003,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1039 u116 116),(R u43 Z1774 43),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z3339⟩,⟨(R u108 Z600 108),Z1426,(R u106 Z2372 106),Z3651⟩,⟨Z822,Z1553,(R u101 (R u85 Z2736 85) 101),Z3910⟩⟩,⟨⟨⟨Z150,Z4029,Z150,Z150⟩,(R u21 Z1080 21),(R u108 Z1853 108),(R u57 Z3106 57)⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,(R u121 Z1274 121),(R u108 (R u106 Z2144 106) 108),Z3445⟩,⟨Z671,Z1446,(R u47 Z2406 47),Z3759⟩,⟨Z921,Z1579,Z2804,Z3932⟩⟩,⟨⟨⟨Z184,(R Z4049 u127 127),Z184,Z184⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),Z3200⟩,⟨⟨(R u106 Z505 106),Z4156,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1326,(R u108 Z2266 108),Z3521⟩,⟨Z719,Z1504,(R Z2589 u116 116),Z3833⟩,⟨Z944,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 (R Z2908 u116 116) 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u52 Z1002 52),(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121)⟩,⟨⟨(R Z349 u69 69),Z4074,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1196,(R u101 Z1987 101),Z3317⟩,⟨(R Z560 u107 107),Z1387,(R u106 Z2356 106),Z3608⟩,⟨Z809,Z1539,(R u52 Z2655 52),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z1797,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1227 120),(R u120 Z2051 120),Z3352⟩,⟨(R Z644 u5 5),Z1431,Z2379,Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),Z1558,Z2753,(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,(R u85 Z1103 85),(R Z1867 u116 116),(R u121 Z3137 121)⟩,⟨⟨Z486,Z4138,Z486,Z486⟩,Z1288,(R u108 (R u106 Z2156 106) 108),Z3488⟩,⟨(R Z694 u16 16),(R u85 Z1475 85),(R u108 Z2472 108),Z3764⟩,⟨Z925,Z1585,(R u120 Z2838 120),Z3937⟩⟩,⟨⟨⟨Z189,Z4053,Z189,Z189⟩,(R u21 Z1143 21),(R u37 Z1913 37),Z3208⟩,⟨⟨(R u43 Z516 43),(R Z4160 u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1336,(R u47 (R u37 Z2278 37) 47),Z3545⟩,⟨Z723,Z1512,(R Z2593 u116 116),Z3859⟩,⟨Z959,Z1645,(R u57 Z2923 57),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
