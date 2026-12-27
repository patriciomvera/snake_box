import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 548869) (lf 1925295) (lf 14832771277) (lf 679987)) (node (lf 112710479093893) (lf 7084346957107568115856) (lf 1098999269653250196) (lf 9408965512754617893054)) (node (lf 87970997764232) (lf 95509714830349899919622172) (lf 8523604047) (lf 105562780467216)) (node (lf 55528894308389) (lf 680003) (lf 15638257893) (lf 12080144436))) (node (node (lf 2483101701) (lf 15906218149) (lf 14966989007) (lf 1728691)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 14832853147) (lf 3309861)) (node (lf 103914654638235) (lf 139100905971869) (lf 53332488618016) (lf 13087506460)) (node (lf 6641602578041397330052) (lf 15369543813) (lf 2056427) (lf 12885778496))) (node (node (lf 2617434119) (lf 12819243183) (lf 15101206733) (lf 8523833403)) (node (lf 46732801187861) (lf 12953526441) (lf 68725987057693) (lf 3227973)) (node (lf 2214830097) (lf 8523341883) (lf 486445941139456036) (lf 1597475)) (node (lf 783718705347707014) (lf 13356277897) (lf 69826438291535) (lf 16912449603))) (node (node (lf 9731907719) (lf 35737416572945) (lf 1794259) (lf 1139548161054703804)) (node (lf 99516339626117) (lf 35738222026781) (lf 139103053717709) (lf 3178845)) (node (lf 15100813457) (lf 35738289045536) (lf 495453140528414790) (lf 16912769148)) (node (lf 97318121808009) (lf 1794253) (lf 16040927409) (lf 139653010145376)))) (node (node (node (lf 9518817198302440767492) (lf 1417261) (lf 13758931085) (lf 2007267)) (node (lf 918828892453707908) (lf 3557187603) (lf 16577519767) (lf 3252619)) (node (lf 101165808386184) (lf 139101174472891) (lf 17114603743) (lf 123154966773776)) (node (lf 55528357404677) (lf 1728707) (lf 1908965) (lf 125356405981236))) (node (node (lf 4630814725) (lf 1433647) (lf 13893165199) (lf 16980549813)) (node (lf 10134659219) (lf 9002839869819446395028) (lf 16846119067) (lf 3195179)) (node (lf 8117288054694580748428) (lf 9298010295745849426076) (lf 1013431976714698912) (lf 126454307012636)) (node (lf 8412526040113556504708) (lf 8412670172895966150788) (lf 13429720636300764741676) (lf 14227767363))) (node (node (lf 11208302727) (lf 11745419407) (lf 14027432081) (lf 16980598971)) (node (lf 10182981059645083369476) (lf 4094124083) (lf 123709890978005) (lf 3227975)) (node (lf 6509830161) (lf 1040447) (lf 130307766132933) (lf 14228414548)) (node (lf 1384489) (lf 15637979273) (lf 13503584176538449985582) (lf 123159530176596))) (node (node (lf 11342520453) (lf 11879702697) (lf 51132995510293) (lf 1139544861982818492)) (node (lf 7822230220957683957892) (lf 68723570860061) (lf 8265136760400524181660) (lf 3342701)) (node (lf 303139) (lf 106115691389105) (lf 9076870068535266394310) (lf 105564391079976)) (node (lf 8560081976655523119240) (lf 1925327) (lf 15638077617) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 1695823) (lf 2023651)) (node (lf 95667176464518) (lf 12148170899) (lf 135254024700054) (lf 3178761)) (node (lf 120409073885339) (lf 106115557138605) (lf 1144037465621479630) (lf 138548129792016)) (node (lf 99517413531813) (lf 55531042021381) (lf 1925227) (lf 138550545711156))) (node (node (lf 11074117765) (lf 7449485359) (lf 8781650092566125265038) (lf 17114783975)) (node (lf 14161240211) (lf 4161159206) (lf 68725987057755) (lf 3326251)) (node (lf 4228128795) (lf 69823350956091) (lf 6913040483) (lf 139648446742556)) (node (lf 2751782919) (lf 15503843527) (lf 15906676909) (lf 15301640259))) (node (node (lf 11208417415) (lf 16040452239) (lf 15101206673) (lf 68727732019293)) (node (lf 117108525670547) (lf 12819341499) (lf 121510733455517) (lf 3195211)) (node (lf 53330676293661) (lf 105565935583406) (lf 9003056068993060733092) (lf 15302156388)) (node (lf 216195324652584968) (lf 127557309087880) (lf 17114718415) (lf 15772319828))) (node (node (lf 1187977) (lf 97318390276241) (lf 414377900465750036) (lf 69827176415294)) (node (lf 1237139) (lf 35738221912093) (lf 9298167940976408625308) (lf 3252619)) (node (lf 1351843) (lf 869299194305118384) (lf 9076870068535266164902) (lf 123156577386536)) (node (lf 876591) (lf 1679437) (lf 130857723101360) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 6375989319) (lf 2056403)) (node (lf 114910844690577) (lf 33538661720085) (lf 6376104027) (lf 3178773)) (node (lf 119859250946194) (lf 139101174472877) (lf 436900847076114464) (lf 92369446043676)) (node (lf 125905424130181) (lf 15369609413) (lf 1007723) (lf 116561118134336))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 1513254010252525584) (lf 8523849851)) (node (lf 46731190509587) (lf 34088216215574) (lf 53332555767885) (lf 3277117)) (node (lf 6375858209) (lf 4362592303) (lf 59930162520101) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 139104127590605) (lf 876611))) (node (node (lf 1122313) (lf 35737416622097) (lf 12470404363979179180050) (lf 68727664771132)) (node (lf 14295474325) (lf 12550824091) (lf 123709890928797) (lf 3178833)) (node (lf 15100813469) (lf 292768064666468384) (lf 61029942616103) (lf 1925155)) (node (lf 468400752277356552) (lf 745539) (lf 9372022478413690945710) (lf 126458870415456))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 990909030104334484) (lf 1148555360443678910)) (node (lf 12416376981) (lf 68723570810925) (lf 69825498701903) (lf 85771570872336)) (node (lf 1351717) (lf 869298094524989600) (lf 57731273498665) (lf 15771959336)) (node (lf 1532077) (lf 6241755205) (lf 1007699) (lf 17046683755))))) (node (node (node (node (lf 286727) (lf 1532067) (lf 15906513101) (lf 67076786634802)) (node (lf 112711552966797) (lf 1466419) (lf 14967005383) (lf 3162371)) (node (lf 101165808402580) (lf 95509714816837451367415836) (lf 15101321435) (lf 9664225296)) (node (lf 55528088969221) (lf 811075) (lf 1908967) (lf 13087703092))) (node (node (lf 4630585349) (lf 15906349229) (lf 16040730831) (lf 9224480056518695862450)) (node (lf 1204243) (lf 6936804533563976614036) (lf 14967070931) (lf 3211559)) (node (lf 103914386186381) (lf 139100905906333) (lf 123709958095056) (lf 116558702215196)) (node (lf 8412526040113757855906) (lf 125908377247941) (lf 1941613) (lf 15772155968))) (node (node (lf 4764917767) (lf 11879702671) (lf 1712333) (lf 114248139091603012690067514)) (node (lf 46732801122309) (lf 105565532881064) (lf 68725718556749) (lf 3293509)) (node (lf 4362346525) (lf 8523341883) (lf 468429893160960036) (lf 1335363)) (node (lf 1035923583082487970) (lf 15637995657) (lf 69826438291503) (lf 16913031292))) (node (node (lf 11342520455) (lf 11215841098488869093392) (lf 1728659) (lf 1139548161054572732)) (node (lf 117108525670533) (lf 68723839311931) (lf 121510330736797) (lf 3318163)) (node (lf 15101075617) (lf 35738154827808) (lf 495453140528414758) (lf 17046683683)) (node (lf 128104447385737) (lf 1925325) (lf 16040730801) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 3288703013) (lf 15906611405) (lf 2007251)) (node (lf 1171471) (lf 483379) (lf 135254830104774) (lf 3293443)) (node (lf 1269787) (lf 103916399665309) (lf 140202833862863) (lf 125353990062096)) (node (lf 55528894275589) (lf 1859779) (lf 15638241449) (lf 126455917625396))) (node (node (lf 10000343173) (lf 3288719399) (lf 16040845519) (lf 16443547861)) (node (lf 10403094675) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3244331)) (node (lf 8117414157133615939732) (lf 1564735) (lf 123709957996704) (lf 10469859356)) (node (lf 1368103) (lf 1630279) (lf 13429788191944845393964) (lf 14228676692))) (node (node (lf 13355786375) (lf 16040452263) (lf 1843409) (lf 17114816731)) (node (lf 10537312403) (lf 8254890043) (lf 139103322218715) (lf 3293511)) (node (lf 6510092321) (lf 8523341871) (lf 9003074085041039229124) (lf 15033172003)) (node (lf 26940786663461) (lf 127557309087940) (lf 17114718439) (lf 125358553464916))) (node (node (lf 1122437) (lf 12953460911) (lf 50583239802948) (lf 2089087)) (node (lf 1237015) (lf 35738221977645) (lf 9298167940976811344028) (lf 3211631)) (node (lf 319523) (lf 106115691323553) (lf 9076870068535266394278) (lf 11274838056)) (node (lf 8560118005452542083208) (lf 1794243) (lf 130857723298000) (lf 139653278580836)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 5436465223) (lf 2023635)) (node (lf 113261375774854) (lf 837768498751226002) (lf 135254830006422) (lf 3326217)) (node (lf 119857237680274) (lf 106115557138589) (lf 1843297) (lf 139647641436176)) (node (lf 95119098552453) (lf 11953868503918561476612) (lf 893035) (lf 139650057355316))) (node (node (lf 11074183301) (lf 4228243495) (lf 1712209) (lf 2089207)) (node (lf 7748434236364146507923) (lf 4161159190) (lf 53332555816989) (lf 3178801)) (node (lf 6375612443) (lf 4362592303) (lf 15504023779) (lf 11274616867)) (node (lf 6912548903) (lf 1892551) (lf 16980484301) (lf 15302418532))) (node (node (lf 13355901063) (lf 1450033) (lf 1728595) (lf 68726792364093)) (node (lf 117110136283283) (lf 12685107355) (lf 139103053766813) (lf 3244363)) (node (lf 53330676293649) (lf 139650796044462) (lf 9003074083391570215076) (lf 15435874339)) (node (lf 468400752277372964) (lf 127557309071496) (lf 17114718383) (lf 138552693194836))) (node (node (lf 11342585993) (lf 11879686313) (lf 50583239688212) (lf 69826371108926)) (node (lf 1237127) (lf 68723839311917) (lf 1826911) (lf 3187075)) (node (lf 1368227) (lf 869299194305118368) (lf 9076870067985174806694) (lf 125355600674856)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 130857454665904) (lf 139653412798566)))) (node (node (node (lf 873787397950718084) (lf 15906250925) (lf 7449731143) (lf 2056371)) (node (lf 7674566190327676371080) (lf 32988906012708) (lf 4501428942933745877018) (lf 3293461)) (node (lf 1286173) (lf 139101174472861) (lf 53332622934048) (lf 98966515908636)) (node (lf 99517413499013) (lf 13758931077) (lf 1941739) (lf 123158187999296))) (node (node (lf 1105927) (lf 7449600047) (lf 15101206735) (lf 8389615707)) (node (lf 46732801122323) (lf 106115288703145) (lf 68725987057749) (lf 3326269)) (node (lf 6375858199) (lf 69823350956079) (lf 57731139018789) (lf 12885426211)) (node (lf 96218610196615) (lf 13893165191) (lf 139104127590573) (lf 1925187))) (node (node (lf 22541129293831) (lf 35737416605737) (lf 1745107) (lf 68726725247036)) (node (lf 12147925125) (lf 16845856923) (lf 139103322218701) (lf 3211601)) (node (lf 106113677893777) (lf 35738289143856) (lf 61029808365639) (lf 1335403)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 16040960233) (lf 15033262176))) (node (node (lf 112709673787525) (lf 12953460905) (lf 1098999269653364884) (lf 1148555360443547838)) (node (lf 10805764233) (lf 68723570810909) (lf 6510338127) (lf 10939924496)) (node (lf 29140078370853) (lf 1597507) (lf 7047274537) (lf 138549740404776)) (node (lf 1925293) (lf 7315497029) (lf 1007667) (lf 17047576702))))) (node (node (node (node (lf 548871) (lf 1925307) (lf 14832738501) (lf 2023669)) (node (lf 918828891648401540) (lf 434227) (lf 16577716423) (lf 3187075)) (node (lf 101165137297544) (lf 106115557187765) (lf 140202833862875) (lf 13087408144)) (node (lf 29140078338053) (lf 1614019) (lf 15638257833) (lf 116560312827956))) (node (node (lf 2483200005) (lf 15906218125) (lf 14966972615) (lf 16980549861)) (node (lf 1543675923) (lf 9002857885867424759972) (lf 14967070875) (lf 3309863)) (node (lf 121506572181645) (lf 7084401006900703232156) (lf 1013431976714698912) (lf 123155772080156)) (node (lf 8412490009117514285188) (lf 125907840311429) (lf 68726792429645) (lf 138551351017536))) (node (node (lf 4765048839) (lf 16040468655) (lf 14027432081) (lf 17114833147)) (node (lf 10182836931262867980292) (lf 1531963) (lf 68725718556701) (lf 3342661)) (node (lf 6509830173) (lf 516143) (lf 486444291670442020) (lf 1597603)) (node (lf 1035920284480454790) (lf 15638077637) (lf 69826438094895) (lf 17046683715))) (node (node (lf 1122439) (lf 11215908654132681342992) (lf 14698569875) (lf 1139548160517701820)) (node (lf 117110136348821) (lf 33539064504349) (lf 139103053717661) (lf 3178861)) (node (lf 1008911880453062800) (lf 106115691421873) (lf 468430992672604198) (lf 17046986878)) (node (lf 6789194545579406164104) (lf 1695939) (lf 15906709713) (lf 15301697636)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 14832738445) (lf 2007219)) (node (lf 9961593105863934074886) (lf 417811) (lf 122059885166742) (lf 3326211)) (node (lf 3959660571) (lf 139100906021045) (lf 17114587355) (lf 126453501706256)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 15638241449) (lf 12080472116))) (node (node (lf 11074084997) (lf 4228259887) (lf 14966972559) (lf 16443547829)) (node (lf 10403111059) (lf 9002857885867424645268) (lf 1810525) (lf 3260715)) (node (lf 8117414157133615890572) (lf 4362592315) (lf 123709823778976) (lf 15771861020)) (node (lf 3154452519) (lf 1468216364241534982) (lf 16980484325) (lf 15033172035))) (node (node (lf 10134610055) (lf 12819226767) (lf 15101206673) (lf 17114816699)) (node (lf 12147925139) (lf 8254906427) (lf 123709890977949) (lf 3342663)) (node (lf 35736342732817) (lf 140200686117051) (lf 9003074085041039229092) (lf 15033720928)) (node (lf 57727112241189) (lf 114362498449544) (lf 16040911055) (lf 126458065109076))) (node (node (lf 11342520453) (lf 11879702673) (lf 50583239802900) (lf 69827176546398)) (node (lf 188435) (lf 35738221977629) (lf 9298167940976811278492) (lf 3285391)) (node (lf 417827) (lf 106115557105825) (lf 8781695141208057757862) (lf 13087604776)) (node (lf 8560118009301034123400) (lf 1925339) (lf 130857723297968) (lf 15435915366)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 6376005711) (lf 2023603)) (node (lf 44533509398543) (lf 1482805) (lf 1108007568218308758) (lf 3293453)) (node (lf 119859250954395) (lf 139101174472885) (lf 53332689952801) (lf 10469269532)) (node (lf 99517145063557) (lf 11953940561512599404548) (lf 909419) (lf 12885450816))) (node (node (lf 13221666949) (lf 3154436111) (lf 53331750412305) (lf 2023655)) (node (lf 1220629) (lf 3355754518) (lf 68725718605909) (lf 3244337)) (node (lf 4228128791) (lf 532543) (lf 8634112179769926238370) (lf 11275624488)) (node (lf 6912598055) (lf 1630343) (lf 16980484269) (lf 15435874371))) (node (node (lf 13356032135) (lf 35737416622121) (lf 6107603027) (lf 68727664902236)) (node (lf 10537312389) (lf 16845873339) (lf 123709890928845) (lf 3293515)) (node (lf 10805813393) (lf 1581121) (lf 9003074085041038983332) (lf 15436374118)) (node (lf 468396903785332744) (lf 630851) (lf 16040714415) (lf 139652204838996))) (node (node (lf 1384585) (lf 12953460909) (lf 121510330671253) (lf 140203773386943)) (node (lf 10805764245) (lf 68723839311901) (lf 69825498701915) (lf 3219847)) (node (lf 1466531) (lf 869299194305052832) (lf 1908841) (lf 126455112319016)) (node (lf 1433773) (lf 6241787981) (lf 129757943038128) (lf 16912449643)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 7449862223) (lf 1859795)) (node (lf 7674638247921714299016) (lf 32988906012692) (lf 14967087323) (lf 3178789)) (node (lf 3394345040695296950284) (lf 103915996946589) (lf 436900847076114464) (lf 105563585773596)) (node (lf 125906229502117) (lf 15369674949) (lf 1958123) (lf 125357211287616))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 1712335) (lf 8389615675)) (node (lf 29139004465157) (lf 12953526453) (lf 53332555767837) (lf 3350935)) (node (lf 423372451980984334) (lf 8523358271) (lf 59930162274341) (lf 12886237248)) (node (lf 127005338443943) (lf 15503777927) (lf 9298226494919463764140) (lf 1597547))) (node (node (lf 1188959098322862084) (lf 26941055115281) (lf 14698586323) (lf 139104127525053)) (node (lf 14295408773) (lf 1548349) (lf 123709890863261) (lf 3293521)) (node (lf 123705863938193) (lf 35738289143840) (lf 61029808365607) (lf 1925283)) (node (lf 92919941079177) (lf 1695949) (lf 16040960209) (lf 15772418144))) (node (node (lf 95118293082253) (lf 11879653521) (lf 1098995421161226388) (lf 1148555359906676926)) (node (lf 12416458903) (lf 68723570745373) (lf 8523620447) (lf 92368640737296)) (node (lf 55528357437477) (lf 565315) (lf 7047258153) (lf 139649252048936)) (node (lf 1433763) (lf 7315628109) (lf 811091) (lf 139654889193596))))) (node (node (node (node (lf 548883) (lf 1053944579064430754) (lf 15906480325) (lf 2056437)) (node (lf 918828892453732493) (lf 3959857203) (lf 14966907031) (lf 3227907)) (node (lf 101165808402568) (lf 106115557187741) (lf 15101321423) (lf 116557896908816)) (node (lf 55528894341157) (lf 1630403) (lf 15638257833) (lf 123157382692916))) (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 16040714439) (lf 16980549845)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 14698569883) (lf 3162411)) (node (lf 6936696433977169445004) (lf 9298023808194401632412) (lf 123709958095008) (lf 125354795368476)) (node (lf 8412526037914533249156) (lf 125908377182341) (lf 68726792429613) (lf 139650862661696))) (node (node (lf 10134560903) (lf 12819226791) (lf 15101206733) (lf 16980599003)) (node (lf 10182981046450943836164) (lf 4228358203) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 4362346513) (lf 8523341871) (lf 486445941139210276) (lf 14227767331)) (node (lf 1035923583015338118) (lf 14027366537) (lf 13503516619794991923246) (lf 17047249022))) (node (node (lf 9731907717) (lf 106114751783081) (lf 1744981) (lf 9335178535360133824700)) (node (lf 117110136283269) (lf 68723570860085) (lf 139103053652125) (lf 3309933)) (node (lf 1335331) (lf 106115691421857) (lf 495453140528185382) (lf 98967321215016)) (node (lf 8560118009301034123428) (lf 1794255) (lf 15906513073) (lf 15772450916)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 15906480269) (lf 2056439)) (node (lf 113809185431687) (lf 12550840499) (lf 135254830104726) (lf 3350935)) (node (lf 120407060603027) (lf 139100906021021) (lf 17114587343) (lf 15771762704)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 1908905) (lf 15772057652))) (node (node (lf 13221568645) (lf 3288719375) (lf 16040714383) (lf 16443416757)) (node (lf 12013756563) (lf 4228276263) (lf 53332555817045) (lf 3309867)) (node (lf 2214813719) (lf 4362592315) (lf 1859683) (lf 138548935098396)) (node (lf 56628003282983) (lf 1695943) (lf 15906676941) (lf 15033983072))) (node (node (lf 11208351879) (lf 16040583343) (lf 1712273) (lf 2072701)) (node (lf 14295408787) (lf 4501284810151336230938) (lf 139103053766869) (lf 3162443)) (node (lf 53328528777233) (lf 140200686117039) (lf 8707908163813707907236) (lf 15301640227)) (node (lf 57727649128485) (lf 127556637982856) (lf 16040911023) (lf 14227955796))) (node (node (lf 11342585993) (lf 106114751766697) (lf 46734747664404) (lf 69827176546366)) (node (lf 188423) (lf 68723839311925) (lf 9298154428528259072156) (lf 3342703)) (node (lf 811043) (lf 7121298999747529801888) (lf 9076843046387410583718) (lf 116559507521576)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 1071986469257216176) (lf 15772467302)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 7449747535) (lf 2056419)) (node (lf 88520417992841) (lf 33538661834789) (lf 1794139) (lf 3211535)) (node (lf 981886983818403986) (lf 106115557073053) (lf 53332622934096) (lf 10940022812)) (node (lf 125906229469349) (lf 14295867589) (lf 876643) (lf 13087801408))) (node (node (lf 13221798021) (lf 7449468967) (lf 53331750395921) (lf 2056315)) (node (lf 29139004465171) (lf 4161060886) (lf 68725718605853) (lf 3178813)) (node (lf 6375612439) (lf 8523358271) (lf 1876069) (lf 12080021539)) (node (lf 6912532487) (lf 15503777927) (lf 15906480301) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 5704933395) (lf 68727664902204)) (node (lf 12147990677) (lf 12819325083) (lf 139103322218709) (lf 3342667)) (node (lf 12953329821) (lf 35738221944865) (lf 1892455) (lf 876579)) (node (lf 468400752277372936) (lf 647235) (lf 140203773452495) (lf 125359358771296))) (node (node (lf 9887797121270329483268) (lf 11879686289) (lf 1098999269653364932) (lf 1148555360443678942)) (node (lf 10134659209) (lf 33538661785629) (lf 6510338139) (lf 3277179)) (node (lf 1859747) (lf 869299194036617376) (lf 7047274597) (lf 11275165736)) (node (lf 1417379) (lf 7315529805) (lf 1007715) (lf 16913358972)))) (node (node (node (lf 1409359877) (lf 11611185293) (lf 14027448519) (lf 1859763)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 16846135515) (lf 3227941)) (node (lf 88521223397517) (lf 139100905971885) (lf 53332622835744) (lf 10469531676)) (node (lf 125906229436549) (lf 14295801989) (lf 1925347) (lf 126456722931776))) (node (node (lf 4764803079) (lf 11879702695) (lf 15101206735) (lf 8523833435)) (node (lf 46731190509573) (lf 12416622761) (lf 68725987057741) (lf 3178821)) (node (lf 1318945) (lf 516155) (lf 486445941139456068) (lf 548899)) (node (lf 127004935774343) (lf 14027382981) (lf 1957999) (lf 1925315))) (node (node (lf 9731907719) (lf 35737416605713) (lf 14295916691) (lf 1139548161054703836)) (node (lf 14295670933) (lf 35738222026805) (lf 139103322218653) (lf 3293523)) (node (lf 12953329809) (lf 292768064666468384) (lf 61029808136231) (lf 16912449571)) (node (lf 128104447402149) (lf 1679555) (lf 16040960177) (lf 138553498501216))) (node (node (lf 112710479126669) (lf 12953460881) (lf 9003002017000365523092) (lf 1148553160883421374)) (node (lf 10805747849) (lf 95507501207548606221221916) (lf 8523604059) (lf 98965710602256)) (node (lf 29139809902597) (lf 581699) (lf 15638257893) (lf 105565196386356)) (node (lf 1532079) (lf 14027432133) (lf 811059) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd72321c5990c85 0x20060a187ff866a 0xa8e151860d0559 0x19c2401c0e1032a) (w 0x201e1a488058c72 0x202632a85f908d5 0xd361a6834f040d 0x1992405c5f90ce1)) (q (w 0xa9a332c6690c0e 0x122a334c313057a 0xad2406c6330a1e 0x201a407c5650bfe) (w 0x18242aa481189fa 0x6b4158454f8a9e 0x1aac0c781f3068e 0x1a1c34286890d3a))) (q (q (w 0x2722aac0090d06 0x23e1f78089011e 0x204e30986190ced 0x4a409682d30231) (w 0x20562fd82b28253 0x182c23c48178ce2 0xa1415944798902 0x189c322865e8903)) (q (w 0x206e319848e9033 0x123624686130925 0x11f2249c507075e 0x207e073881d873e) (w 0x20863c885ad0f11 0x1da2411c60f0cbd 0x1582412c2bf057a 0x191433148278a62)))) (q (q (q (w 0x20ae06f847a9053 0x148a416c6f50da1 0x18a4414482f8896 0x15a418c3151053) (w 0x16b42a54057876a 0x20d62c6854a9067 0x11da41bc3b30921 0x19143304839872e)) (q (w 0x20ae317882a9077 0x19c241ec3b50919 0x6ec103483f866e 0x210e284883c9083) (w 0xf42422c5770fad 0x64410348478896 0x1c6c06f87229093 0x213630a82a69097))) (q (q (w 0x1f52137c26f040d 0x213e3a487d1069a 0x8d611c82350561 0x14b211cc39708f1) (w 0xa1414f48518896 0x21562d6866490a7 0x20943bf82c10ecd 0x2166313878490af)) (q (w 0x216e3c980df0fa9 0x1b5242cc62910b1 0x7cc1ed86af0dc6 0x34c14882a690bb) (w 0x218613d837090bf 0x198a431c3b50035 0xc5433148658c4e 0x198a434c62910cf))))) (q (q (q (q (w 0x1a3c358486b85ba 0x36408046b183e6 0x21be0ab877e90db 0x150a438c45b08f5) (w 0x18a433148738bfe 0x3643c248758642 0xf42425c84b01ae 0x81a43bc3cf07fe)) (q (w 0x182c3314879842e 0x199243ec49110f7 0x2206273887f8b66 0x11e2441c3b50921) (w 0x3461cb84e301a2 0x144243ac64510e9 0x58c3bf4885894a 0xe1c43148878f0e))) (q (q (w 0x1f240b1879890c7 0x222e13d81ee9113 0x22360ac81570f35 0x223e0b8817303d5) (w 0x402448c5031079 0x18fc338489382b2 0x225e2d685ea912b 0x198a44cc6470955)) (q (w 0x136c291489b89b6 0x227e300846e913b 0xfba357c6af03e5 0x14b4212849d080a) (w 0x43c25548a18a56 0x35c08448a388ca 0x17b2453c157114b 0x9ec0f648a98442)))) (q (q (q (w 0xcd415848ab8b1e 0x22be24f8622915b 0x402458c4e30471 0x1c408348b380e2) (w 0x22de1d3847c916b 0x20fa45cc6390cb1 0xcd41ad48bb89e6 0x22fe19b82b0917b)) (q (w 0x230607580b50209 0x1542461c0d50211 0x110c1e948c5873a 0xa72464c397118f) (w 0x52c28d48cb8c02 0xf6c41686ea919b 0xcf41b0482d8b8e 0x19da468c14b119f))) (q (q (w 0x1bc434348d38c8a 0x235e00486ab11ab 0x2366186831f040d 0x1b4a46dc33d1009) (w 0x23561ed800911aa 0xa6a424c8490551 0x1bc436948dd850a 0x23862fb854091bf)) (q (w 0x81a471c2850561 0x150a187c30f0646 0x13f428f43238302 0x1a36347868c91cb) (w 0x1a3e23585fd0a7d 0x702473c14b0a41 0x23ae02a88e982e6 0x74a476c6370ce1)))))) (q (q (q (q (q (w 0x13cc46d48ef8302 0x23ce19b88e291e3 0x11b247ac6470c45 0xac247bc4bd0182) (w 0xdd247cc2850692 0x86c2f548fb85ba 0x17ac2de88fd8be6 0x2406326820691ff)) (q (w 0x1952481c4330a41 0x1a1c00449058b46 0x8fc1b846878d12 0x18042364689848e) (w 0x100c2de4907853e 0x146a484c5ed0be6 0xb7432c490b89fa 0x243e07582b6921b))) (q (q (w 0x1952488c6b10ddd 0x2d4239491387f6 0x235e46b81f2922b 0xac2355c6ab03e5) (w 0x17e432a49178bfe 0x1b4c1ed491988da 0x246e18282068da7 0xc7618e830b040d)) (q (w 0x168430d82d51091 0x24762fc86589093 0x7e41a8491f88d6 0x9c613882069243) (w 0x17aa491c5ad0a99 0x227c14f49258802 0x24a610e82a6924f 0x20fa149c0af0525)))) (q (q (q (w 0x1e4096492b8bf6 0x24be2fd8670925b 0x1a0e34286830011 0x1cbc342c4bd08d9) (w 0x24ce25e851a9263 0x146a480c5a11201 0x191433c493589e6 0x24e614282b4926f)) (q (w 0x123a49dc3a70aa1 0x196249ec0eb09e6 0x250614e893f8bf6 0x26a4a1c4f31035) (w 0x139423d494580ce 0x252607582b4928f 0x238a4a5c0c10539 0x2d4236494d866a))) (q (q (w 0x254622d848e929f 0x4224a2c0791289 0x9841b1495380ea 0x255e17d871c92ab) (w 0x11e248dc3111235 0x116c23e4959871a 0x257609f835c92b7 0x257e17d84c50cb1)) (q (w 0x25862f984030bd9 0xa924b1c2490125 0x86c330861b042e 0x259613583768437) (w 0xf324b3c4c508d9 0x141c24549698896 0x1184281848a92d7 0xde410b82a292db))))) (q (q (q (q (w 0xc543fb891a92df 0xc1c18b820692e3 0x25ce13a8378860f 0x7e414781a50549) (w 0x17042e1885c92eb 0x25e622583d292ef 0x25ca4bdc049020d 0x110429649738622)) (q (w 0x19824bfc4db12fb 0x141c29549818b46 0x13742964983887e 0x13342934985888e) (w 0x1ac46149878a06 0x41c01581029187 0x262e06b82a29313 0xa8a4c6c4c51171))) (q (q (w 0x7024c7c02b005a 0x19820e0c24700a2 0x90443c49918b5a 0xa9c156828f10f3) (w 0x37c23e42ad86f2 0x265630b86789327 0xa924b2c34d12c9 0x19da4cbc6090c3e)) (q (w 0x187c15449998b96 0x116c4c9499b8c12 0x100c296499d8c5e 0x1a363468008933f) (w 0x12324d0c6310ad5 0x142424649a38a06 0x269e31a856e934b 0xc9a4d4c5330afe)))) (q (q (q (w 0x67c15449ab83fe 0x14c42b149ad8c5a 0x24a649482a8935f 0x15924d8c5091035) (w 0x240433c49b38a62 0x11f41ce81a4936b 0x160c1e849b78552 0x135c23d49b98896)) (q (w 0xc6418482069377 0x7d40ff8328937b 0xca6299856883ff 0x19ba4dfc02f08f9) (w 0xedc4dc49c18c72 0x19ec2e989009373 0xbd439449c38cfe 0xcac33d49c58fe2))) (q (q (w 0x17ec31b82b3138f 0xf6c46f86c09393 0x185c2a948df872a 0x166c33049cb8cbe) (w 0xdcc15382ad0c36 0x183c33f42ad862a 0x87c0d2467d8cfa 0x13c4b1421f8062)) (q (w 0x7060b981c08cff 0x71210fc171043d 0x5cc0e141c582e6 0x17662ce85d88387) (w 0xea229ac38b0a69 0x5cc0e343a9870a 0x16f62cd85bc838f 0x6820d2c1710349))))))) (q (q (q (q (q (q (w 0x5c40d341a182e2 0x6a60b881a8834f 0xa4a0d1c1710345 0x5c443c429385b2) (w 0x19a606b866885b3 0x16a22d5c5930b55 0x5ac0dc45a98b26 0x11661c084588373)) (q (w 0xeb21cac37d0729 0x5a40c643ad86fe 0x17262ca85c8831b 0x171a1c9c37d0725) (w 0x5a40c745c78b2a 0x21e615e88a6831f 0x2512453c62b1189 0x18ac49d48c582aa))) (q (q (w 0x251631789929277 0x86a4b1c6251395 0xe14450421b863e 0x212630388489143) (w 0x25da4bac20312e9 0x5404749778b2a 0x15560b48554811f 0x7ca004c68b0011)) (q (w 0x1aa40f9468b8d4e 0x7ce35681f28d4f 0xf6a354c6cf07b5 0x1b541ed46ad8da2) (w 0xf6e36b83da8d9f 0x190a22cc6df08b1 0x1bcc34546438dee 0x1aa637986a88d17)))) (q (q (q (w 0x1ab2353c6f50d4d 0x1bc434f46ad8dea 0x1b0637886c08d3f 0x7ca364c6f10d91) (w 0x1b8c34a41f38dda 0x1a6e371869a8d2b 0x1b2a361c6e30d85 0x1b8c36e46cb8dc6)) (q (w 0x2637180088da3 0x1162367c6e30d9d 0x1af434944598dc6 0x1aee35e86ba8d27) (w 0x6a35ec7bf0035 0xe2400d43e587ca 0xe161c2801a8713 0x6a36ac7410035))) (q (q (w 0xdec00d46d78f7a 0xe1e1c3801a86f7 0x6a1c5c38b0035 0xfac00d43df87be) (w 0x1b763b6801a87d7 0x6a36fc7b30035 0x1e5c00d46e38f56 0x1bc63e1801a8ddb)) (q (w 0x6a379c7c70035 0x1ebc00d46f58f6e 0x1d063c1801a8def 0x6a382c7050035) (w 0x641f7401b8e42 0x1c863a283ee8033 0xfba007c00f07dd 0x1d743904015802a))))) (q (q (q (q (w 0x1af63ae86bc87df 0xa4a29ac1770a69 0x59c36a429382ea 0x1b5e3ad86d68dab) (w 0xe2a1bdc74306f5 0x1cd436e438b82ee 0x1b7e3a886de8dbb 0x1bb2371c7490dc5)) (q (w 0x1d8437846ed8e7a 0x1bce3b286f28de3 0x1bda37ac7550de9 0x1ce43a046f78e9a) (w 0x1bee37d87048e43 0x86a00dc7170035 0x52c472421b8c52 0x23e005808e8e0b))) (q (q (w 0x1d060c088730535 0x1cba3a2c0651371 0x235a3aec2ed05de 0x5fc144c289050e) (w 0xf4a3b6c2a1053a 0x112c3c1c589073a 0x24a401681a48f2f 0xe841e947ab8552)) (q (w 0x523d7c5890896 0xa9a3d9c5050a16 0x186c3268929064e 0x1ede142829c8c9b) (w 0x1ef60cb82910551 0x1b723dfc33d06b9 0xf423e1c0cf01ba 0x21ce22587c78b1e)))) (q (q (q (w 0x17b24c9c2ed0f7d 0xd424dcc5850b96 0x234c33d89cb849e 0x65415449cd8c8a) (w 0x1936303864c939f 0x274617782f50e35 0xe124e9c43f0a45 0x275623c882b08be)) (q (w 0x20024ebc2f51001 0xa0c15949d985da 0x277601982a493b7 0x81c4bac975051e) (w 0xde41b9821b0482 0x87c096421b855a 0x17dc32a42ad8546 0x115446a49df8a82))) (q (q (w 0x5e42a148d588ae 0x2d42fe82a313c3 0x19ea4f1c47308d6 0x18a410d49e58c8a) (w 0x8840d2421b862a 0x186c15282a70066 0xa9a4f3c6650cc6 0x22524bac28f12ea)) (q (w 0x1864248489589ea 0x27ae0d989ae93d3 0x74a4f6c4f70a35 0x15ca4f7c16b02d2) (w 0xfec23949f18766 0x27d605a846e93e7 0x146a4fbc4af08d5 0x27e625784f589ea)))))) (q (q (q (q (q (w 0x27b24fdc63313c9 0x7cc35c49fd895e 0x12cc27a43038606 0x13d60d985648967) (w 0x13f433949ff8a62 0x39c1bd4a018692 0x39423d4a0381a6 0x2032502c62909ca)) (q (w 0x138441c4a07875e 0x5400c86ec9413 0x17ec1584a0b801e 0x3c00a86f2941b) (w 0x12b42364a0f8ff6 0xd0c3384a118cce 0x5bc2a0874e9427 0x195c3fa4a1582d2))) (q (q (w 0xbfa50bc5930b32 0xcac1ba46b78d6e 0x286e2cc86549433 0x196250ec28b0c05) (w 0xba61748a1f8c7a 0x207a510c6330d01 0x8c4337481f8c5e 0xdf42354a23845a)) (q (w 0x8c43394a258702 0x18041584a27845a 0x27f43564a2988da 0x16aa36dc4390db6) (w 0x28ae2c986a90dca 0x8b41158a0d1445 0x1ace34586b2941b 0x1aa436c426584ca)))) (q (q (q (w 0xecc24546d98872 0x83c2d54a2d8c6a 0x28c62cb8540945f 0xada519c5ff0ac9) (w 0xac251ac22d0456 0x164c50d4a37845a 0x5ac0b481d49437 0x28ee106865a9473)) (q (w 0x28f62d2838f0d1d 0x180a50fc2e3143d 0x10c2b245398a72 0x8c411589ae947f) (w 0x19f42e587f09483 0x291629885409487 0x11b4239838f11a9 0x10742b04a47944a))) (q (q (w 0x10451f4a498832 0x292e19582b0947f 0x1fcc2c183b3134d 0x29362e585f2934f) (w 0x20ea527c5310a7d 0x1ba2528c629062a 0x28be2c98a2f0d62 0x294e2cc85950cd9)) (q (w 0x19c252ac5f70cd9 0x14fa52bc3310c82 0x172c33e4a5987fa 0x29761d9856894b7) (w 0x28fa52fc5cb0b06 0x164c5184a618a62 0x169c10686569463 0xcc6198835c94c7))))) (q (q (q (q (w 0xe12328c6510a71 0xcbc1ae4a65806e 0x23845314a6785c6 0x2d423d4a638b4e) (w 0x29ae2da81a494d3 0x1b7a536c02503a9 0x29be0078019002a 0x1a0251dc20f1475)) (q (w 0xce41b04a718b96 0x29d619a836094e7 0x25c618a876112e1 0x29de31985cb0ae1) (w 0x11fa53cc4f31009 0x299253dc45b01ca 0x13cc2464a6582e2 0x282e3d18a0a94fb))) (q (q (w 0x1a3e1f983f70d1d 0x19ba53ec3ab14f9 0x13dc1ed4a7f8c82 0x11f420284ec9503) (w 0x2a162e888d29507 0xc7c543c5b51075 0x641c34a898c52 0xfcc1fb88089517)) (q (w 0x1b3c37385a8951b 0x2a4637785c6951f 0xcc2549c4ad1215 0x96c357433185c6) (w 0x18742b44a9584aa 0x160c1d985cb092a 0x70430b8680952f 0x172c53b8a970ad2)))) (q (q (q (w 0x26da54cc3b30c6a 0x18bc14880d31252 0x24ac15949b7903e 0x2a6e1a689c29257) (w 0x9d4135834d1369 0x2a762988542936b 0x122a54cc5831531 0x106c2b24a9f9026)) (q (w 0x6cc298857913d6 0x160c2e589609543 0x2a962e589b51547 0xf42553c45b1459) (w 0x2aae2c18aa98766 0x1ff2556c6490cc1 0x545324aaf89fa 0x17341d885709563))) (q (q (w 0x27de22a89f69567 0x283e3fd8019141d 0x148255ac5bf0ce5 0x130428d4ab7886e) (w 0x9d413582069573 0x168433b87fa9577 0x5d40b882a4957b 0x2af62ce8abc957f)) (q (w 0xaa2544ca890699 0x2aec1b84ac18c36 0x56e0ad83789587 0x2b1607583ab0929) (w 0x2b1e24a861d0add 0x2a2a564c3130545 0xe1a545c3af076a 0x116c40f4acb81a6)))))))) (q (q (q (q (q (q (q (w 0x2b3e1cd83d2959b 0xf3a568c3b30919 0x24aa569c8770752 0x92c474492b866e) (w 0xf4256ac56f0ad2 0x14d2030c061089e 0xbc1e545358b3e 0xea41e54ad787a2)) (q (w 0x2b6e069847c95b3 0x74a4eec9dd054d 0x11c1e64add8366 0x2b86487848c95bf) (w 0xe224c0c2dd1301 0x18e43364ae388c6 0x2b9e03f812c95cb 0x2062574c5d30cf1))) (q (q (w 0x2b0a575c5b309c2 0x29ac1524ac392ea 0x183c30a866113ba 0x243631b890c94d7) (w 0xad2539c25914e5 0x1722576c16b02da 0xd82488c1b51222 0x1ea2520c3331482)) (q (w 0xcd41594aef944a 0x2926524851e95e3 0x1b9a022c0450759 0x2bce2d483950d86) (w 0x2bd62d2838f1011 0xac2359c6b304c5 0xad257bc333036a 0x104c2b04af9836e)))) (q (q (q (w 0x29265248afb882e 0x122a57ec5a30cb5 0x18cc52f4aff8a1a 0x2c06177865694bf) (w 0x13aa581c0ad0231 0x24ca275c4f107c2 0x36c08444f182a2 0x25ba583c06b160b)) (q (w 0x19c24b7c34d0622 0x16b432f4b0989e6 0x191c586c6251617 0x18c42e589b4961f) (w 0x2c4e2d785f49623 0x26f41b885df1075 0x4222efc9370ba6 0x1941c4406780ce))) (q (q (w 0x25cc1a68372962b 0x40c0238108962f 0x1a0c35f83949633 0x24a649481a49637) (w 0xa9a58ec31b0e31 0x14cc2a64b1f8c5e 0x2c8e22d84909643 0x2c9607380d30db9)) (q (w 0x17c22efca890bbd 0x84c5154b278866 0x11da594c53f0a86 0xe7423b4b2b88b6) (w 0x2cbe22585f4965b 0x2cc61798a3b06c5 0xac2599c44b0a55 0xb6259ac16b02da))))) (q (q (q (q (w 0x2cde1bc837305ae 0x149a59cc0ad091d 0x5642934b3b82c6 0x2cfe25d8a24967b) (w 0xa8c153829114c9 0x2d0e055837a9683 0xa725a2c4c51449 0x2d1e1428a6994d2)) (q (w 0x1ea25a1c0dd1685 0xc6c38f88f7168e 0x12a4331838105ba 0x2d1e3e084a1094e) (w 0x12a45a388670f01 0x11ba433c7c10942 0x1daa5a3c37d0702 0xde42a282c10302))) (q (q (w 0xdf433285a31576 0x1d0c3dd87b10706 0x1c7c0ab81110636 0x1ea43c08b470182) (w 0x219c31386250c52 0x1ea2433c4a10f82 0x15825a3c62f167e 0x16fc2e587b50aee)) (q (w 0x180c31c87c50cee 0x1ec41c1838106fe 0x2cfc3d4862b1693 0x18145a38781050a) (w 0x2d2e5a1847a968f 0x219c5a38b3f0f52 0x12a425384a50942 0x2d1e0a2851a90cf)))) (q (q (q (w 0x12844338b3b0f59 0xe7c23c4867894a 0x181423d4b4d81c6 0x28bc2a24b4f891e) (w 0x8ac10682df0532 0x52c4a6836106ba 0x1ec43c0846f066a 0x189c31286290f52)) (q (w 0xe0c1be873f0702 0x1c7a5a8c7c107aa 0x38c142829d05da 0x2ac501837b0f02) (w 0x7cc32140e3816a 0x38e071847a8c87 0x1b40de826903d1 0x43c088837b040e))) (q (q (w 0x5e438f87b50ed6 0x12f42ba85770afa 0x1ec4577853f0a8a 0x197c2d185ad0b6a) (w 0x1d0c5a880e30f52 0x12a41c1837d0f76 0x1b63e084a1094e 0x198c071c2dd0ffd)) (q (w 0x6f63e084a10952 0x280e25084a71695 0x1c0c5a5c4510a51 0x12940de813f028e) (w 0x1b603687ad0942 0xacc0dec0eb091d 0xa143ca84a7066a 0x18143148781094a)))))) (q (q (q (q (q (w 0x219c3ca87c100da 0x1ebe03587ae80db 0x19ec33b82d71395 0x1f1430284a50952) (w 0xe0c14286030c72 0x12a6433806d0702 0x12945a28b3d0e3d 0x18bc4e5c7a90942)) (q (w 0x12a603684a90f02 0x56438f82f51319 0x12a450189ca967b 0xcd424044a980da) (w 0x1e0424789cb81d6 0x129c501882b0c0a 0x2cfc3d484a1094a 0x1e5403684a90f5a))) (q (q (w 0x18c4538406d90ce 0xec61d88568894f 0x2192254c6310bae 0x15f42a148678c8a) (w 0x1dc064811c9407 0x2a5413086950d36 0x1c00087b90e7e 0xa4408b400787aa)) (q (w 0x1dac15f82a7051e 0xbb41708781000e 0x219c25684e50e3e 0xd741b082dd041a) (w 0x189c5a184670216 0xafc0cb82a2800f 0x326318899880ef 0x1a9c08f82e10e3d)))) (q (q (q (w 0x1bc34b809d013e 0x10cc04a8703011a 0x1ee439f83d70a3e 0xd741068253000a) (w 0x42c09e822f0116 0x22e0a5833506c2 0x1a9c04ac2cb1439 0x1dac130808d0d2e)) (q (w 0x4f4106822f0116 0xe041eb835d06c2 0xe0c00287b90e7e 0x160a583350216) (w 0xbbc1bd881f0f01 0x1c40d87c1015a 0x52c19a835d08b6 0x190a003c7950f5a))) (q (q (w 0x238c16f86030456 0x1f044148781050a 0x1ea45778b3f095a 0xd7416e820d000e) (w 0x13cc27e87c506c2 0xe0419a814b000a 0xf641c187b90e7e 0x252003c7950f5a)) (q (w 0x28ba045c3830702 0x1b4003408d841a 0xdec2838018800f 0x112c1cf83970a46) (w 0x2565a184790f76 0x44c00780810251 0x44a085c7bb06f6 0x10ec292411d82b2))))) (q (q (q (q (w 0x35408541298a0e 0x4f6094837b0226 0x233a117c63514b9 0x1c0c165c261028e) (w 0x1f1403a80710ed6 0x2c405689b10202 0x1f0209ec13d0156 0x1f1400c8b3d10fe)) (q (w 0x2b416989b10926 0x56408e81150162 0x1eec04a87a9027a 0x2560368795000e) (w 0x4f62e8850b0cf9 0x14ac08e80b11671 0xdea1ecc5090c66 0x10fc321c019001e))) (q (q (w 0x1a5e3dd84010d2b 0x1f0438f82f51171 0x1f1425684d709b2 0x1c04a869707b2) (w 0x2892003c79500da 0x1c34bc7a9095a 0x18944c84007812a 0xb4c1898116812b)) (q (w 0x1ec4501876a822f 0xa8c0bc819f032a 0xe0c1be837b022e 0x45208bc2bd1686) (w 0x2bc153866905a6 0x2d0c31782bd022e 0x13f440d87c4815f 0x58c3d6851b09e6)))) (q (q (q (w 0x2c42568103027e 0x55c08940b1815a 0x45c0358108822f 0x2d0c058869b86f6) (w 0x2c603680070d2e 0xdec08b806b0201 0x264631a849090cf 0xe0c1be81811405)) (q (w 0x18ac1ce847c9333 0x1e044cc87b11407 0x2b52538c45b0ed6 0x2ce631a83b30a66) (w 0x15ec2be87b50f62 0x180a59ec76b0aea 0x2d0c5384b458c72 0xb040368697015e))) (q (q (w 0x682058c0070162 0xc6c33246978442 0x2d4603a810494e3 0x2b43b58b538582) (w 0xe7c3d8837b1332 0x11e40578781073a 0x12f457740af9686 0x1eb45aac71f1687)) (q (w 0x2d5e3d4816302ae 0x1a6e08180ad0d35 0xee43e285d70ae5 0x2b431a810b0692) (w 0x6ac0d987b50a66 0x42e07582b3056a 0x13d241bc635106d 0x149a5acc38306fe))))))) (q (q (q (q (q (q (w 0xc6c3314b5b8a12 0x23dc3e0871f0c4a 0xe045ad87ad167e 0x118c4334b5d8c6e) (w 0x18e43e086250c46 0x14cc31a8b5d0f8a 0x42c59e8b590f6a 0x266430187b10c6e)) (q (w 0x1e04149876b050a 0xe0434d82bd0582 0x2bc5ab87a90706 0x27d4003806d0162) (w 0xdf41c080af0f52 0x1e058800700da 0x11e41ff84210c85 0x1eec0b1852d0a4e))) (q (q (w 0x2be223869480db 0x2b5a058cb370545 0x79a085c3b30896 0x2b5c56c42938b1e) (w 0xe0431b86028d2b 0xbec14e469b8706 0x1514045808c90cf 0xdf439f836106ba)) (q (w 0x26ea046c3d50706 0x83418143d58c4e 0xd841ae8a0d0116 0x123c21284908117) (w 0x2cde228852c95b3 0x2cf623d840508f9 0x1daa541ca8308f5 0x19f25aec7b516b2)))) (q (q (q (w 0xb5c33d4b5f8ba2 0x9841b042db85b6 0x2d8e0d9894c96c3 0x15825b2c39b118d) (w 0x1eec0574b678b7e 0x142446d87c4815f 0xa143014b6989e6 0x122c029848e96d7)) (q (w 0x2dbe21f801496db 0x41a5b8c4dd0a4d 0xeec2464b7380ca 0xcd40a583608777) (w 0x2dde210801496eb 0x525bcc0510921 0x14b42528421088e 0xbb414e4b7b8a4e))) (q (q (w 0x116c3138a0896fb 0x2dfe27e80049413 0x251e31380d9128d 0x27d40804b8188b6) (w 0x44a4fac37d0702 0xed42468b83894a 0xe045b54b858022 0x128408b4b878706)) (q (w 0x116c06f882b0206 0x251c5c24b89857a 0x21f25c2c45b01e6 0x1c7c080831b0096) (w 0x2d5c25684bd016a 0x1f043228a2508de 0x3cc1be8381167e 0x44a43ec4670c66))))) (q (q (q (q (w 0x12c252811710da 0x1ea422d84911036 0x3cc008863310fa 0x18e45c287c08227) (w 0x445c48781170e 0x44e08987c501e6 0x2d5c05a80650201 0xe0408987a908de)) (q (w 0x12089c0f306fa 0x2dfc3e2881b09e6 0x44c3ca845b01e6 0x40c03182c2800b) (w 0x1c190812113ea 0xe041be846f016a 0x14fc2bb87b4822f 0x189424887b1077a))) (q (q (w 0x4861c1837d0c0a 0x19145b688bb0f89 0x484331860f0c6e 0x21ea090c6650b46) (w 0x3cc08b81210c32 0x1e5451284ad000e 0x1f0451284bd0e3e 0x44c00287a9167e)) (q (w 0x10cc28b4005800e 0x149c2038b768227 0x22a08bc65f0a5a 0x22e19b87b90e7e) (w 0x2dea090c99f0cc9 0x12945c1811d09be 0x3cc41e80110f76 0x47600287ad000e)))) (q (q (q (w 0x21b625084a50a4d 0x3cc1da8b690919 0x143d6811d0f82 0xa14433487b800e) (w 0x3643c0871f10fb 0x1eca45dc0b501be 0x1ece29685270882 0x22ec4cfc0f30201)) (q (w 0xf6245dc06502c6 0x21b43d984dd16de 0x2e1a1ecc1630f76 0x1e041ec87c50c72) (w 0x3a21ecc06510f2 0x1ece0838101057a 0x19445d83d901e6 0xf66005801102c6))) (q (q (w 0xf32436c4f3100d 0x2cca45dc4410732 0xf643ca49f58a12 0x1eb408e87c110f6) (w 0x2bba002c007000a 0x17d2003c4ad09b2 0x275c38f411d84f6 0x58c3ca815907b3)) (q (w 0x2cbc12285ea90f7 0x1f0442a85ad11b2 0x1eec3a1844b10f6 0x2be00a80ae90f7) (w 0x289606f839d08f1 0x21ee2c4887b10a1 0x8fc12089950ad5 0x172c47e85f30502)))))) (q (q (q (q (q (w 0x98446787c50c62 0x58c0b087950e06 0x14b44cac76b027e 0x2d5e3b58b590f6a) (w 0xe7c082805313a9 0x118c059405381be 0x275607880cd0522 0x7bc0f58269038d)) (q (w 0x124c448801496d3 0x1a2c16282069123 0x17bc34e827304d2 0x84c2df8237031a) (w 0x14fc2b085650b46 0x2d643b5858f0a86 0xdfc55587b50aee 0x1ee439f87bb0e86))) (q (q (w 0xa541c1837d0002 0x1ec403a80018896 0x116c41b418d90f6 0x1dac2be8b5696df) (w 0x1ec400083c9031a 0x2652000c44b10f6 0x15f45ac87b50b06 0xf4a0c6c44b0ed6)) (q (w 0x26562c783c980ea 0x112c2968001031a 0x1e52000c87b0f62 0xf620c6c16313ae) (w 0x2bbc26b87c1000e 0x2aea003c001095a 0x58c3ca43d98c92 0x543214007800e)))) (q (q (q (w 0x15fc2c58b5c8c87 0x5341b1487b8aea 0x2ab62d68aac829b 0x2be21f87bb015d) (w 0x260c3214b578802 0x1c57784c909aa 0x600084ad0f76 0x17c2003c7bb0c85)) (q (w 0x3cc1dd46438482 0x22425bbc5070777 0x19407983b51176 0x22ee22f8a029123) (w 0x1c7c5bdc15910a1 0x2bbc23784ad0182 0x1ea43c0837d0702 0xcdc1ad4b7f8002))) (q (q (w 0x18dc28184aa9707 0x2bc22e8005170e 0x5644c284d90a5a 0x2be5bf80010f02) (w 0x261621084230cf9 0x1b25adc16316b5 0x26ec22e8163022e 0xb7414e80b508f2)) (q (w 0x18e43e086270cc6 0xa143dd8b5b0f8a 0x27643ca406d8c6e 0x1c7c5bf8b8700da) (w 0x1b60008781015e 0x142c0c68b570a55 0x1f0400386390f8a 0x1b426b84c909aa))))) (q (q (q (q (w 0x2dfc057871f170e 0x2d12000c0010f02 0xaca036c3830702 0x1ac1e640af8692) (w 0x18d41d98570822f 0x26ee19b82b2831b 0xa6a5a2c46116d9 0x118c41b4b5785de)) (q (w 0x2dfe07582b296b7 0x2523d5c0750f55 0xc8442a4b858c8a 0x12b425d87c11713) (w 0x191419080949717 0x2e3e21e85f2971b 0x2e462fa84230bd9 0x1ace3dc873f0d65))) (q (q (w 0xf2a5c9c0b50f6d 0xebc21e8589073a 0x2e5e0bc854e972b 0x13842678b95000d) (w 0x2b5c4ea837a9733 0x1d43b589990f02 0xebc21e83d100ca 0x160c5ae4b9b800a)) (q (w 0x2e6c5aec5750b1e 0x133c0038b990f62 0x5441ae4b9989c2 0x19421083cc9737) (w 0xdea5cec0f3091a 0xdea5cfc0f301e2 0x2e7c24880b3076a 0x61c4884ba1800a)))) (q (q (q (w 0x150c31e89b30ac2 0xdfc2bb806d0c06 0x1ee439f838107ae 0x1b6142838306fa) (w 0x18dc14284f31691 0x1b43da86310a6e 0x61e5c386390f8a 0x51438f84e311fd)) (q (w 0x61c28d85170866 0x1ed43b585850b96 0x1eec29b806d1332 0x1f1425680010f5a) (w 0x2e643e08b870c72 0x1c2e885f2830f 0x1c0c26884e304fe 0x5140a487950e3e))) (q (q (w 0x146c28b8433119a 0xf5e25680010f5a 0x123c5cf80dd116d 0x13cc315845b0c66) (w 0x18e43e2887b07ae 0x1ec45cc87c1170e 0x23343ca4187830e 0x43d68109057a)) (q (w 0xbc032837a87af 0x4fc4ea899d07ae 0x43d680050a36 0x20f41bd43d781be) (w 0x116c4ea881f173e 0xf5e1eb84f3000a 0x61e25681870f02 0x1c0e031806906f5))))))))) (q (q (q (q (q (q (q (q (w 0x12b40c3846b0f51 0x4aa0c3c37d0702 0x1c0a3dcc15701ae 0x65c31681ef0f7a) (w 0x108c003483d857e 0x187422e856907a2 0x20ac02983970c26 0x15dc3da807508f2)) (q (w 0xafc2ba81870e86 0x21041bd405381be 0x1c0c49d828f03d6 0x1ef44cd82a90432) (w 0x1ec40cb8077107a 0x1ea406f862f00a6 0x1eec3a182bf167e 0x15d43e080010f5a))) (q (q (w 0x1ec451287a880a7 0x14c3b5857d167e 0x1f040c380010f5a 0x1de0c38a2480a7) (w 0x1c0e0008b3f0f59 0xf5e38183d70f51 0xdec41ec3b70ad1 0xe7c309861d08be)) (q (w 0x173c5ae84791056 0xafc3b58b590f6a 0x1c7c15582a9063a 0xf5c32884c10506) (w 0x1d0c2a1853f02f2 0xe0c1be83810f76 0x37c00087ad030e 0x1ea403b87b10c5e)))) (q (q (q (w 0x14e3e080530e06 0x11ec1cf860d1741 0x1de22d818708f2 0x33c5cf888306f5) (w 0x1ea422d807701ba 0x43d687c1167e 0xe7403687b080ef 0x181431a84770f6a)) (q (w 0x1ea40c3845b00ee 0x1f040298781167e 0x14fa029c0010f5a 0x1b61c1837d0aee) (w 0x1e5428688bf0f89 0x11840d582c10956 0x179c003857103de 0xecc555843d0bba))) (q (q (w 0x15d431a85b300ea 0x18dc3b587b502f2 0x266403685450a7e 0xe0c1be83810c06) (w 0xa140298187000a 0x18cc57440078b46 0x1de0a5835c80db 0x1e542e986790656)) (q (w 0x252c38f831b061e 0x206433287a905ba 0x1eec3a186450c66 0x14c0c380010f5a) (w 0x1a6c3334383850a 0xa1402981870c4e 0x8dc14c808c87af 0x19cc3df88f308de))))) (q (q (q (q (w 0xf5c3d484fd0296 0x43d6837d0702 0x1f1419b80530c9e 0x1aca046c0070706) (w 0xa6c4cc81530416 0xc3c114835d06b6 0x252c5c3871f0c82 0x43d687bb0e86)) (q (w 0x1f1419b828500a6 0x23416e80070706 0x189c22d8a688707 0x23416e83830f52) (w 0x2361428053030e 0x189c1c1c69b0cbd 0xc6c38f88f70f52 0xe0404687950cca))) (q (q (w 0x14c0c380010f5a 0x1f12003c007050a 0x4ac09f88290116 0x1408d832101ae) (w 0x1e04029864f030e 0x119c5a1408b800e 0x21c2046c0010f5a 0x1ee43ca43d781be)) (q (w 0x61c00283210116 0x2d54003878100a6 0x1e0431483d70f52 0x43d687b1000e) (w 0x1c7a002c053030e 0x1ea4577808d1716 0x61c00087ad07ae 0x602980050c4a)))) (q (q (q (w 0x43c082850705 0x142d68625030e 0xe74595400180a6 0x1e230848e800b) (w 0x18742a886970a95 0x33c45d40538c16 0x18943228b0a8117 0x135c3138476811b)) (q (w 0x37c31782a8830f 0xbc01a81048707 0xf861f08510805f 0x41a2a2c1431325) (w 0x1eac08245cf80ea 0x179e28486768bbb 0xd72328c50b1509 0x101c1d4469785de))) (q (q (w 0x1b8a203c3cb15ae 0x1f4400a800f0032 0x33406d86e28d37 0x123c1de8ae28d67) (w 0x1b8a381c635091a 0xa9238fc0cb01aa 0x9ba3cac197051e 0x12641ed426784ce)) (q (w 0xd1c42e426f87fa 0xdc0d047ab8682 0x1ec6190871c8f5b 0x1ed60f7823f03d5) (w 0x206605d80c30d19 0x81a414c4bb123d 0x198c32f822305a2 0x94346826e8447)))))) (q (q (q (q (q (w 0xa6c32c829d0cae 0xa26144829c84df 0x2bfa002c62b0009 0x147a420c63308c2) (w 0x135441c487b8292 0xa6c109865a9073 0x1ef436a48b785f2 0x22e23dec06300d2)) (q (w 0x39c4e748bb895a 0x50c1ae49118c5e 0x1efa4ccc2f51277 0x36c36a49cf85ba) (w 0xecc4d44a69819a 0x2a161f986d89353 0x20ea571c53314bd 0x18d456a4aef8b66))) (q (q (w 0x1d4c59c874e95ff 0x15d4399857b0afa 0x18cc28489e49617 0x2ce631082a89657) (w 0x3c00a80190da9 0x2d0e22d8a02967f 0x2d262e58631126d 0x2cd25aac69300b9)) (q (w 0xaf439d8b59866a 0x25413d8ac296bb 0x1d640b3831506e2 0x1cea561cb5d0c52) (w 0x19141958ac3066a 0x22fa5c3cb350ec6 0xdc25c5c16d02d6 0x1d640b38ac307b2)))) (q (q (q (w 0x2cd21ecc31516ba 0x1cec1ec8ac38656 0x29721eccb871716 0x15ec3a94a5d8a66) (w 0x2e1e30c849496bb 0x29a43de4b8b8d02 0x1c54499874a8f7b 0x21e43a3813f02c6)) (q (w 0x1b540358acd160e 0x122c07980f109e6 0xaf431a83b3106e 0x5236acb590e76) (w 0x19424688770856 0x246c1538a6901e6 0x59c2b4856f0496 0x1cec15e86350eb2))) (q (q (w 0x1874310860b16b2 0x160c1d986d508c2 0x2e661a48b348dab 0x58c5cfc0df12a5) (w 0x26de22f89b69743 0xaec31683050f29 0x18b403187bc9747 0x7bc5ac873b0576)) (q (w 0x65c5d182670b16 0x1cec3ac81670576 0x16408247bd96b2 0x1b543a9857b1472) (w 0x1d2c09f8934974b 0x13144488107091a 0x29a406b87470e2a 0x1641d58ba501be))))) (q (q (q (q (w 0x2bb40758a390aca 0x1d7c0b7875902d6 0x1ef4399857b07b2 0x1cec15e86d50ea6) (w 0x259448d474b96b2 0x180a3decb1712e6 0x1b1c356863b08aa 0x5b44ce8747075a)) (q (w 0x16943ab873f0006 0x5a42a1838d142a 0x158c20d83d90ebe 0x1d3c2bb816f0aca) (w 0x5ac36a87530e96 0x5be2e88b8e8007 0x26f21ecc0b512b1 0x1d408046d58ba6))) (q (q (w 0x1d2e219851e8e7f 0x25223a7cac306e9 0x28e23a9c16d02d6 0x16402587331616) (w 0x124408181010582 0x252603481088eaf 0x1cec0ab87530ead 0x2d4060871516b2)) (q (w 0x1cdc0b4816d053e 0x1d1c30586050006 0x1d6459f47478c4e 0x1d5e0788b5a8ea7) (w 0x17b42fa84230bb1 0x259602c81d492b3 0x1d4a50ac0b516a1 0x174428689bd15de)))) (q (q (q (w 0x59c49b89fb0ba6 0xd243b186330eb2 0x1cdc0b588e30656 0xa6a0b5c7470006) (w 0x1d4c2d9883b05ba 0x5a40b6850f0a1a 0x1d8a3a9c0030e6e 0x1d1c3a98a39867a)) (q (w 0x1d1e0b5873b166a 0x1cec19589fb1471 0x5ae3a38b3502d6 0x1d1e2d984470be9) (w 0x14aa090c4db0241 0x1d7a3a9c16108a2 0xc6c440416b82d6 0x1cec13d874e8ebf))) (q (q (w 0x2d744f7474f96b2 0x1d3c1298b110e66 0xa6c19582dd06ea 0x1d640b3816d166a) (w 0x1cec001873702d2 0x59e5cc876316b2 0x55c38a82fb0535 0x1cdc0b4816d02ce)) (q (w 0x2d6439d816b0006 0x59e06f86b28007 0x29ea0b4c62f07ad 0x15dc4d9416b8c5e) (w 0xf5e2bb89ae82db 0x2cb2359c57714c1 0x189455647158c56 0x1cde18987b88e67))))))) (q (q (q (q (q (q (w 0x193239dc62d0f29 0x18cc54b464d8c8a 0x1d662bb8a448e9f 0x2bd23b1c017136d) (w 0x51c53947958986 0x26be3188aa48f73 0x279a4dbc60514d5 0x82c53149e78c52)) (q (w 0x15b4308857093df 0x15c62bc89ea8adb 0x28f24d7c3e3135d 0xfd434749eb8986) (w 0x28e62618a8c8d1f 0x2b4a2efc6290bbd 0x1f8a51ec3cf006a 0x1c32531c57b0afa))) (q (q (w 0x214a534c70b0aee 0x12e41ed4a6b8302 0x14c41914a73895e 0x29ee26f8b888647) (w 0xc8a546c0191561 0x28fc46b43238aee 0xa6c11682c7014a 0x238c15a81d3053e)) (q (w 0x235e00181b3050a 0x235c0e9820d0535 0xa7a46bc1b3050a 0x414288d7003e) (w 0x6cc2bc88d783aa 0x165454bc1810a62 0x2fc17f4aa58ae2 0x62c14f42ff8186)))) (q (q (q (w 0x2ac60018b1a955b 0x9c2561c4df0e39 0x1cec0f581ef047e 0xb241584271832e) (w 0x245c2b1473b858e 0x2bb6118822d122f 0x1d4a537c7e714dd 0x160c1e74af58a12)) (q (w 0x3cc07886f29617 0x123c2128884962f 0x15f43be48858922 0x4400580e89637) (w 0x2b2e0738aca965b 0x118424a4b3588f6 0x244c2354b3f8c66 0x1a6406249138986))) (q (q (w 0x19a062c0030d06 0x334081406781b6 0x24a41c14b5981e2 0x207a494c0df0c5e) (w 0x244615e89110c42 0xfac1c284ed08fd 0x6ec0f24b5b87be 0xdb40f0810896bb)) (q (w 0x78403a81ec83c3 0x24220f0c0df057a 0x81a125c2070496 0xfb4031826716ba) (w 0x18841488a8316b6 0xc54182831302ea 0x18bc15182a90622 0x242648882bd01be))))) (q (q (q (q (w 0x92a5adc38916b5 0x2d6c22f8a8307da 0x24443178315060a 0x76c0c8819702e2) (w 0x414028887903be 0xaf406f890903ba 0x77e5a0899c83b7 0x774082805103b6)) (q (w 0x242415e80df0c5e 0xe1403188aa83b7 0xa9c310829108fa 0x244415e80df0c5e) (w 0x92e0ed890902e2 0x92c0f081e31155 0x76e15e890903b6 0x7860a281490df1))) (q (q (w 0x5400780190df5 0x142424a41e38e1e 0xbcc32c424b8c66 0x14402a848c9213) (w 0x11c025848c9223 0x18d41d9896c96b7 0x182430e847e92db 0x147c1fa851a88ff)) (q (w 0x1826001897687eb 0x1a0a3b6c0030ed9 0xc46a46838006 0x1a36001868c91ab) (w 0x22343c0030d0d 0xc35740098006 0x1ac600186b08d5f 0x1a2a355c0030d55)))) (q (q (q (w 0xc353468b8006 0x7ce00181f28d4f 0x21724bbc003148d 0xc54a485d8006) (w 0x9960018264948f 0x28ba181c0030605 0xc3d54a2f8006 0xa2600182888f57)) (q (w 0x2062137c00304dd 0x1a940dc40038006 0x127428846a58012 0x29762c08a5c9033) (w 0x1aba54ac589114d 0x97c42e4b5d8012 0xcf403b4b898db2 0x2e6600183da971f))) (q (q (w 0x2e9611082170bdd 0x1a825d3c6830d21 0x1bda350c18f0012 0x1f7400c800f002a) (w 0x16cc22185ea9753 0xd8c1968a469757 0x54455c4bad86ba 0xad42ff85629573)) (q (w 0x6d41a388e2975f 0x2ece0c0829e9763 0x14b236ac6d5126d 0x2d6c02b4bb582c6) (w 0x131a488c0f31222 0x1a82263c6a90dc2 0x1a8614d829d004a 0x312354c2bd160d)))))) (q (q (q (q (q (w 0x3044a040c5814a 0x89404346e1898a 0x252e176894a844b 0x3c50786331579) (w 0x2ede25d88cc957b 0x2ee61cf80dd08f1 0xe7c23c802b0799 0x2ef613d87789777)) (q (w 0x166c2ce844b0bd5 0x16843138660977f 0x2d44294bc18b36 0x2f162bf856a9787) (w 0x167441e4bc78fce 0x2f262c1883d8b3e 0x160c2b5827b11d1 0x2f242cf82010b3a))) (q (q (w 0x2f2431883529793 0x171a5e4c2050402 0x18544ee45c7846e 0x263c5824bcb8c0a) (w 0x16843148660931f 0x6cc1584b058b36 0x75e0d981d6979b 0x1af45b9c0f316e5)) (q (w 0xdac1b4898f16b2 0xa145e6436586ca 0x1fda4c7c32b06d3 0x263c5de4bc19782) (w 0xd943c78bc90fde 0x41c054810886cb 0xe74315854a977b 0x18225e4c59f0b36)))) (q (q (q (w 0x2f3e337880509fe 0x1cb40a784bd0a41 0xfb41f183e91752 0x2f241e388790fa2) (w 0x17ac3d68433177e 0x16740fd854b0a9a 0x9fc0f1859f0b36 0x16241f183ed07d2)) (q (w 0x12ec27e85169793 0x17ac5df84331752 0xfa41f1859d0b12 0x19e43fd859b07da) (w 0x1f443fb859d0b42 0x2f24302862b0c4a 0x3cc35e4bbf86ca 0x1f9a5e4cbbd020e))) (q (q (w 0x18cc33c4bbf977e 0xd962d0859d06ca 0x2f4608480dd1791 0x6cc5e9c349056d) (w 0x75a5ebc0eb17ab 0x2f025ecc77900b2 0x24cc28d87d10982 0x55c1b6872d09fa)) (q (w 0x94c5ec8107027e 0x1fec5df857917ae 0x75a1b2c77906ca 0x29ac3c7436d8af2) (w 0x4245e480b501b6 0x2efc3bc805902c6 0x94c1b287dd06da 0x23ba1b2cbbf0ef2))))) (q (q (q (q (w 0xd9415e878f0366 0x1de45df857904a6 0xdb640f892886cb 0x8043fb89711609) (w 0x25c65d081da9253 0x19e21b2c27b06c9 0x160c3f74b058c62 0x18e432a4ba186ca)) (q (w 0x2a463588a90977f 0x23a24f8c63513e1 0x1eb42a5483d907a 0x167c11747ad8a9a) (w 0xd943f78bd78b3a 0x20f641e856a86cb 0x1af21b2cba106c9 0x23a25d0c0cd01b6))) (q (q (w 0x1444bd4bd980a2 0x2f6e0a188ce92f7 0x166c2ce84510bd5 0xd9410081fb0502) (w 0xd4055838688a3 0x94c46887fa8157 0xd943d184510fba 0x354065838688a3)) (q (w 0x20f25eec1550202 0x167c2ce84510c62 0xbbc5e044518402 0x160c228483d85ba) (w 0x2f7e49782b088a3 0x2f5a5f0c0d70e59 0x61a228c4510b0a 0x3c435e418788b6)))) (q (q (q (w 0x1eec5154bd781e6 0x84410a854097c7 0x9f40a3870e97cb 0x1e8c129833506c2) (w 0x18cc2f34be786ca 0x7aa2f3c59d0b42 0xf425f4c069032a 0x113c2f54beb80e2)) (q (w 0x7ec140859b0b3a 0x2fb65f3820106ca 0x28ce0d98a33117d 0x2fbe1d6868d0d99) (w 0x22ca5f8c2f310b9 0x1e3c075872d01ae 0x238c15b813f02a2 0x1e8c129833506c2))) (q (q (w 0x2e9c02e4bf386ca 0xa040d98bf2974f 0x11443f7820103f6 0x1de25f9c3650392) (w 0x2f825f3cbf317ce 0x12d432a4be182a2 0x179c3ee4bf38c76 0x13cc5ef45e797ce)) (q (w 0x2fd60d98bde97cf 0x9f4295877909e6 0x51c3ee870f0bd2 0x94c1b088d1027e) (w 0xcdc22887ef17da 0xd943d185e70ff6 0x114602a8b7886cb 0x179e2e486b10ddd)))))))) (q (q (q (q (q (q (q (w 0x17b2377c6390cad 0x23461b2859b0b3a 0xa825bcc2ef171d 0x17c5e44bed82f2) (w 0x57c5ac80670d7a 0x2f260b487d080cf 0x40a5fbc3130e59 0x13f43fd4bf981b2)) (q (w 0x22960aa88a497f7 0x17c25fec1810535 0xd942cd859d0896 0x300614582b097ff) (w 0x150a601c68b0dc9 0x21c2602c1830722 0x6c434348718c4e 0xb743324c078d56))) (q (q (w 0x6e435386a29813 0x1a8e5ff87dc8373 0x149a3eec0eb015d 0xda25ffc659095a) (w 0x6ac15b4c0b8692 0x303e03a8872981b 0x2342608c20b0535 0x17dc2b148d18aea)) (q (w 0x305620b885c9827 0x7bc0f28585038d 0x2ade25f8ab6982f 0x30661ad81cb11c5) (w 0x158a60dc6050cc1 0x1a8a60ec2330476 0x1e8c19a835d0296 0x53c5fb836e983f)))) (q (q (q (w 0xaf43518365027e 0x2c9e593851e97ef 0xd942cd859d17ee 0x5144994bf78d46) (w 0x2fdc033870e9843 0x1c3a611c2bd17ef 0x4fc35188b30292 0x16742f84c25816a)) (q (w 0x147c21983650b36 0x15ca612c6a3184a 0x18cc34087ef090e 0x1f7415a87fb0366) (w 0x16742d080eb17b2 0x1f763bc859f0402 0x1e3c14287b7184a 0x309660f832b1846))) (q (q (w 0x3094160832b17ed 0x12f43e84bf7983e 0x2d4a613c51b0e5a 0x1a40f24b53816a) (w 0x3c415a86bd0356 0x2d4c1b280eb01e6 0xa143db829b02f2 0x1e3c60f8c250582)) (q (w 0x4544ea4b5397ee 0x19403581570d7a 0xfb410281050206 0x53c4994bf7857a) (w 0x37c06b87d10e5a 0x1a8c033870f17ee 0x309660f8067857a 0x195c3f385a70d5d))))) (q (q (q (q (w 0x24a400e89ad0012 0xa2c14681ad0362 0xadc5d086bd0506 0x3cc07882b3102a) (w 0x1eec2c88c2501d6 0x1de460f82bd16a6 0x55c499872c9253 0x1af24d6c6a3027e)) (q (w 0x3cc0788ba11292 0x76c3e889ad00ce 0x1a8c28982bd1252 0x18d45e34929983e) (w 0xa6c0d587ef0302 0x167414288e306d2 0x1e3c3bc8b530b3e 0x28543db49499252))) (q (q (w 0x252416089290f1e 0x3ac2404949983e 0x1e3c5a98949142b 0x2f8461349299252) (w 0x252635180df01ae 0x6ac0d989f10fdd 0xc0a4f8c59f0b3a 0x146c10682550976)) (q (w 0x1a8c2c883611266 0x22cc3874b538ef2 0x2f1e351813f02a6 0x146c5a984ad1791) (w 0x1a8c4f8873b178e 0x1e3c4a483350ef2 0x8343554b539252 0x52c00e868706c2)))) (q (q (q (w 0xa2c14681ad0362 0x3c415982b70d7a 0xcd45a980eb01e6 0x1a8c49487bb0b22) (w 0x2f5c5a84b538ef2 0xb744a482a3032a 0x1e3c5a982bf1252 0x182c2298a109293)) (q (w 0x1fba508c59b0b42 0x2d4508883716c6 0x2f8a508c7790fa2 0x60429887591492) (w 0x189441b87e70fde 0x12b425786670c16 0x16845e3851b07ea 0x1fdc17582dd0b36))) (q (q (w 0x24a441e87d105de 0xb7450889490d46 0x24a441e82ef0fee 0x1f72508c7791292) (w 0x8045088351050a 0x28463d18949040a 0x6ac0bc858f03d1 0xd9419a88e310a6)) (q (w 0x32c35e80630f46 0xbb439680b501aa 0x10d442e4b538f46 0x554257870f0f72) (w 0x40428d851f07ea 0x1eec2c88075178e 0xb7c1758b530d46 0x20f43e882ed0e5a)))))) (q (q (q (q (q (w 0x28443d189491252 0x12be3d189491396 0x27c415b406780ce 0x6543bc8c230656) (w 0x3c45d086bd0546 0xaf403380eb01e6 0x19e257892905ba 0x24a416e83651431)) (q (w 0x27c447184af135a 0x1f9a387c0670f1e 0x37453581a1152a 0x1e3c2cf81fb016a) (w 0x14c446b41fb8ef2 0x280c3f3859f8302 0x20dc3f789f103f6 0x1c3c3e8845b0b22))) (q (q (w 0x7ee033878f0ef2 0x3ac159832b0fb9 0x19c3c781fb050a 0xb044d685ce83f7) (w 0x2fe22c8c4af03f6 0xbec5e0470f82ae 0x1f4438787a38e5a 0x1e3c49482dd0b22)) (q (w 0x12bc0fd82c100ce 0xcac4d6836e8b23 0x24a416e83650566 0x3ac25781fb0582) (w 0x19c3c78591050a 0x2f440ab87a286cb 0x1af403483650fa2 0xb042c880f301e2)))) (q (q (q (w 0x12bc033878f03f6 0x1fba033c92905ba 0xeac1d985ff0aca 0x13cc4f8848d0562) (w 0x54c5b041fb80ce 0x252c30088f686cb 0x16742d08a2086df 0x2fec257c06709e6)) (q (w 0x7ea2c8c0670d46 0x7ee3bc85910656 0x1f4422d881b17f5 0x1fec1a884ae8b3b) (w 0x19c102820109fa 0x18942a644af8d46 0xb040ab85ce8ef3 0xd4a0fdc1fb095e))) (q (q (w 0x2d423684531036 0x19c27982050402 0x1cb43518591097a 0x8062578bf703f6) (w 0x199c102c605091d 0xb7417d84530fee 0x1684142829d11ee 0x13a403384f30b36)) (q (w 0x144c1f6846707c6 0x8043c780c10d46 0x1a8c2ce81fb0e5a 0x2af20fdc06709e6) (w 0x3cc07886bd09e6 0x13f41f683e307d2 0x19e0fd86a300ce 0x19a0fdc0c30d0d))))) (q (q (q (q (w 0x2964235406791a2 0x106c2e44201871e 0x18ec32c43e382da 0x14821f6c4b507d3) (w 0x169c32b44af8d1e 0x166e18a87b08b23 0x167626684dd1415 0x2ac22d0c3370cdd)) (q (w 0x2c043d046a38046 0x1ae235ec5930b32 0x16420f9c30103e6 0x112c1e5459185e6) (w 0xf2a396c5830d73 0x194378478f8b06 0x35c18982ac8f47 0x16242fa42ad857a))) (q (q (w 0x2ad42b647b18b5a 0xab60ab82ac8f77 0x7623e8c01f14d9 0x29da3eec01f004a) (w 0xbac15047e78b06 0x190450947ef82f6 0x112c2c483ca8fef 0xa140bd85548ff7)) (q (w 0xb1c33845558302 0x8340e9483d8c82 0x235e561879a91a3 0x4be09a812f059d) (w 0x24a6061817f10a5 0xb3615882cd0c05 0xa8a301c5fb0ca9 0x2fb44b14949857a)))) (q (q (q (w 0x258e2d6885505ba 0x2c124d6c4df16f5 0xfec2d449f18b96 0x2f12509c65b1423) (w 0x286631885330b96 0x16fc52cc1b30acd 0x2ad62bf854a94db 0x6ac0d98a190fe1)) (q (w 0x16ee2dd81a09433 0xd3255ac5331569 0x19c103434d80ce 0x23e033808e840f) (w 0xc3a450c0671141 0x19c18e430f80ce 0x246e033891a863b 0x23fa183c067060d))) (q (q (w 0x19c16c48ff80ce 0x26f603389bc85b3 0x3a46cc06711b1 0x19c10d400f80ce) (w 0x5603380148437 0x26d200cc0670031 0x19c54d49b580ce 0x25be033896e9537)) (q (w 0x2aea2efc0670bbd 0x19c3de4abb80ce 0x2a260338a888f7b 0x2a2a55ec0671621) (w 0x19c4484a8b80ce 0x2c603380b09123 0x99a111c0670445 0x19c138426780ce))))))) (q (q (q (q (q (q (w 0x2a360338a8c84e3 0xb32033c0670da9 0x286c3fa42cd8516 0x287631e8a1c8dab) (w 0x2b0e0bc825303a5 0x2c460ab81630e49 0x19a25a9c00f0e41 0xccc35746698c5a)) (q (w 0x401388de96f7 0x286650c87e89743 0x86a35bc68b0d6d 0x86e18a8629157e) (w 0x1bd25e0c0190de1 0x2f160078019002a 0xddc1bc83170699 0x25e25e4c27b178f))) (q (q (w 0x2d4a5e8c0750b1e 0x2c425a9c019002a 0x6436e4bd78182 0xa3c4e64be1801e) (w 0x18144264be38c2a 0x2fb6177865a909b 0x2f025fbc5fb0535 0xd6a5e0c00f002a)) (q (w 0x2fe614d86a10416 0x2fee16f82eb0d5d 0x254a60fc2f50e31 0x2fdc32c4c2382b2) (w 0x309616e880097ef 0x422613c5bf0cf9 0xc3c3324c2980de 0x9a413982069857)))) (q (q (q (w 0x1a7634e818e985b 0x30be0b181590e39 0x19da618c58f079d 0x134c5054c33884e) (w 0x17d412288d8986b 0x16cc2218bab0cc2 0x5400d4c378c52 0x126a61cc00f0032)) (q (w 0x163c2f9449b8c76 0x58437c4c3b8896 0x545f04c3d82b2 0x30fe25e873097c3) (w 0x2e8c2c6826703dd 0x2f941af4267832e 0x2e8e298820086bf 0x3042511ca2306b5))) (q (q (w 0x35c6114c11841a 0x31061cd83cc9847 0x7b23dac58f0f69 0x17c2621c2690376) (w 0x162c2a64c458baa 0xc844c54c478b5a 0x35c18e82a29317 0x312613d877e863b)) (q (w 0x312e26684dd0031 0x313638d831b0efd 0x313e4618bbd0e41 0x2d2a628c2370cdd) (w 0x93c1114b4b82ba 0x112c4504c5391a6 0x22865e88c0f02c6 0x31562d783990a9d))))) (q (q (q (q (w 0x2d4a62bc49d09d1 0x288a62cc4cb09b6 0xe842a74a238676 0x2fb20ccc58d0332) (w 0xbbc414829b0a7a 0x71a62dc2850976 0x12d442e4c5d847e 0x300c2d44c5f8986)) (q (w 0x318e174885c98c3 0xde2632c4430be9 0x2f22633c157060e 0x6dc5ae4bc982ae) (w 0x26ee14289ba96bb 0x252a5bdc32d16f5 0x8440f94c69850a 0x30d2636c2c718d7))) (q (q (w 0x5c46234c3589ce 0x15560bf8554988f 0x1502637c6170129 0x31ce2988c718302) (w 0x2f8263ac5e11369 0x16ec2a84c778996 0x15422ddc6250a96 0x2a3263cc3a1033e)) (q (w 0x191c55d83991722 0x1f5a546c54d0a96 0x248a5c8c7710afa 0x185c54649238c4a) (w 0x16b431280950e66 0x2c6e58d87ea951b 0x1d9a63dc075111d 0x31ea63ec7890afa)))) (q (q (q (w 0x16245464c7f8582 0x1ec622587b0951b 0x2aea4b1c4ad12c5 0x17345074c818e66) (w 0x4442554c838b96 0xec2088c60b0c0e 0x15e463943b18b9a 0x29162bc8a4498e7)) (q (w 0x1532642c15300b9 0x199a643c7ad042e 0x31da644c64709a6 0x15fc5904c7792fe) (w 0x322e0048bfa9643 0x32362dc84e70cbd 0xa6a192c2d10649 0x3544964c8f82f6))) (q (q (w 0x4662528118925b 0x1c7a112c40f0449 0x143459f440f81b2 0x297631a8a5c8e3f) (w 0x25c259fc58918a9 0xafc5f44971857a 0x308e15f8c2297d3 0x31e2623c177188d)) (q (w 0x160c1d84c558c5a 0x31e63128c8c8763 0x28ba46ac38111a9 0xdf45584a2f841e) (w 0x2e7e15f8b9e9563 0x2b1a0ebc57b03ad 0x45d34ac78c6a 0x31600080c4974f)))))) (q (q (q (q (q (w 0x99a1bfc37f0d45 0xb045e442678576 0x9c644782708577 0x237a351c62f1669) (w 0x6d4576437d86fa 0x237e2bc88ee911f 0x1394153862108f5 0x2bb619080e50c52)) (q (w 0xdfa59ac625188d 0xbec370437f807e 0x2f262798b328dc3 0x175621e85d50be5) (w 0x15c2419c5891065 0xc344ba4c478b7e 0x127433e4c8d8c52 0x30dc2f684e90482))) (q (q (w 0x2e3458685ad0b12 0x191404a88d90ba6 0x58c15e821a971b 0x30de19b86728437) (w 0x298c3b985770ee9 0x1df42bd87f29923 0x23642e985ea9927 0x19145c680950896)) (q (w 0x94c5c14b8d8b5a 0x1fac2bb87f2992b 0x1e242bb878a992f 0x211642287d89933) (w 0x237264dc0c31915 0x240c2fa4c9d85ba 0x1d5264fc36304a6 0x2682650c7510aee)))) (q (q (q (w 0x5cc0bb87650b96 0x64007838a9343 0xbb45c74ca3802a 0x3296323865e971f) (w 0x329e26784e117c1 0x81a654c03308f1 0xbc43574cab8482 0xbdc3574cad85c2)) (q (w 0x641c24caf85ca 0xe9c1d183ef002a 0xe9e45180188747 0x32c626784e116a5) (w 0x43418699018d 0xd1c0d688e2818f 0x32ce0a183608d33 0xf663a083d90541))) (q (q (w 0x32bc05b80bd0011 0x32d61428bfc8e83 0xdb6309861506d9 0x11da05ec0bd1559) (w 0x32de31384cf08ba 0x32e614281b30569 0x5c4160827b0525 0x31fc39a429382e6)) (q (w 0x32f616e8b929977 0x268265fc38d149d 0x1d445549a18b06 0x7e41a94cc18582) (w 0xd340334cc383ea 0x7d449040678632 0x31cc4c08bfc9243 0x2aec6224981850a))))) (q (q (q (q (w 0x322184c309137a 0x10f41e845058a0a 0x133c2708ba8998b 0x33262238522998f) (w 0x167a665c3ef0711 0xd04357459f8366 0x604518859e8683 0x2eb66568bac999b)) (q (w 0xccc667c25506c1 0xf5a5d6cbad19a3 0x333a0e5ca450396 0x12b45a34ccf8676) (w 0x33560a2871c99a7 0x185c18c83150f59 0x1eb62d68b0d10aa 0x81a4c7c98f0fb1))) (q (q (w 0x166c626426d84da 0x313603883cc8b37 0x2eba55fcabf0e71 0x294c3fc4cd78366) (w 0xbc412d836294a7 0x162c1ce83c899b3 0x11dc1c68b288793 0x336e1d585669653)) (q (w 0x25425682dd193d 0x327e32285ad011a 0xffe20183ff0a95 0x33763cf85770f39) (w 0x24ea029c0dd00a5 0x110c007493b85da 0xcec1ad4cdf887a 0x31e05280c699c3)))) (q (q (q (w 0x1f3a671c5090915 0x1b5425684bb000a 0x31c43f24ce58fea 0xecc2c3856e98e3) (w 0x33a64208cde99cf 0x1582675c4bb0cb1 0x116c2454ced8af6 0xca62e6832899df)) (q (w 0xe12678c60b0915 0x232c2364cf395ae 0x110c2ec8ba49197 0x301a5d2c1f507ba) (w 0x4341674c07835a 0x11e40298476821b 0x1f4c3cb87e880a7 0xbb415047978fbe))) (q (q (w 0x15ac475856899eb 0x33de265882e91d7 0x188e0ba81770c45 0x274a67cc3af0915) (w 0x141c67c49d38a0e 0xe14545872c99f3 0x5400c800f178a 0x33f630e857299f7)) (q (w 0x122a67fc6350916 0x18cc4694d018c3a 0x34162238b529a07 0x2ed2411c6051045) (w 0x140c67b4bb5888e 0x33c63028cf09a0f 0x2d4a671c63319c5 0x2f8410d81b311f2)))))))))) (q (q (q (q (q (w 0x283c45087fb19f6 0xe24545838519c6 0xfbc0078019002a 0x58c683897f1306) (w 0xf442c483a88437 0x183c4f447fb879a 0x124425185109143 0x6242a044a3891a)) (q (w 0x113c13b80a08313 0x23e603886fe8a23 0x123a4f4c2f9191d 0x183c30c86371612) (w 0x96612c86d89613 0x2fc648f8a1f17e1 0x122a51aca3506c1 0x122a647c6150c42))) (q (q (w 0x6a684c3870712 0x12ec26086e302d6 0x20043764d0b895a 0x343e19a80769a1b) (w 0x344e3768d1185ba 0xecc0b981770add 0x14345a9456f8c6a 0x345e54c8d158a1e)) (q (w 0x1d5c1e5845119e5 0xfba228c3b30c6a 0x1b243554cf3899a 0x1a9a68cc3ad0d93) (w 0xeb446a86c7059a 0x291410781d29a37 0xa2c3534a4582fa 0x172451f86eb056a)))) (q (q (q (w 0x29c5f74d1b9a36 0x75c15b82b1007e 0x34760d9888f183a 0x1d6c3a18d1f9a36) (w 0x6cc0b68aa10a62 0x13746794d218ae2 0x212c31782aa99e7 0xb7417782f50e72)) (q (w 0x34371817102ea 0x15ba691c013002e 0x349e3aa8d258b06 0x163c0f482531179) (w 0x5c42cf873500ea 0x15dc691875b02e6 0x281c5c787648b3f 0xf54267874d07de))) (q (q (w 0x6c504845b10e2 0x3400b80131702 0x2e0400d82ed1726 0x349c2cf83d58ec2) (w 0x5c00686e30dda 0x15d4453459f8026 0x188a453c17702e2 0x196437986370c66)) (q (w 0x2d423d84ad1172 0x1b8c22d8d230f6e 0xf540098017001a 0x4c00b800d0dc6) (w 0x1b8c2cf87510c56 0x4c00680170dda 0x135c26c832687ab 0x5a41558d130e9a))))) (q (q (q (q (w 0xf5439c81670c5e 0x5c40ba81f70dc6 0x4c00680170406 0xf562bd8a3283ef) (w 0x3437688010035 0x167e16e80170026 0x9c15a8a3f0189 0x20a423685fb0bee)) (q (w 0x2e4e25d891d0cb2 0x14245ff85fb1159 0xa2c42e48ad8366 0x1264261825504b6) (w 0x2e0c45f89c1083a 0x1d9419b88db1172 0x2e4c3a68159115a 0x167c08d83210ec2))) (q (q (w 0xafc36e857b0366 0x5d415582a905ba 0x349c3ad874302e2 0x3439c81f70dda) (w 0x1d32456c0170026 0x7f41a88b2b0d0a 0x7dc4eb87610406 0x4c00680170dda)) (q (w 0x18cc322862308a6 0x1bb400d89d70ec2 0x188e009800d002e 0xcdc1ea8a7d17bd) (w 0x188c37946858366 0x167c55f80f90d0a 0x4c00686ed1a4e 0x1ce406b80b5002e)))) (q (q (q (w 0x3400b8d0c81f3 0xafc55f82dd0026 0x35c00d80f90e6a 0x3400b80130e72) (w 0x1cd415f8c7a81f3 0x1d822cfc5750af6 0x3e400d862913ae 0x3439c86ed01ae)) (q (w 0x1bea07cc0170026 0x4fc0a3810900e2 0x3400b833506ba 0x5c415182dd0026) (w 0x4c00680170dda 0x124419a890e8c47 0x1b740d9816d0756 0x18b436f8623057e))) (q (w 0x3e445686050c16 0x4c00680170dda 0x154a07ccd270e72 0x5dc0b883990b72) (w 0x143c1f745b98c4a 0x6238a1a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,15089819494550180372486),(2,15369732309),(3,135254830178454),(4,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,108314244595845),(34,179225630400551),(41,604184865318402917431044898984),(43,747680011046158471),(48,127556637565063),(51,9408979023550479835298),(54,140204511314095),(59,53330676531260),(69,15369674899),(70,140204712960220),(71,4422080338314117699579800034803847),(74,139105000005820),(85,7342691439533838475398),(87,8523235350),(88,58337607600939420448153748),(94,454892702778236933),(98,1918587497101152796676),(99,3099179117818564100100),(100,140204511650014),(104,117111746961555),(113,12684107808),(124,12886237236),(133,127558852812933),(134,4501284810151336230941),(136,9039904516195933970589),(137,114905475432540),(139,114362498449541),(140,122608030015634),(142,1062977069368484009),(144,1139534414541717664),(148,123709823770784),(151,4501275802401721557015),(158,140202833731774),(166,292766964349378577),(173,7121289990348714778769),(179,99515802632276),(180,14765695157),(181,990909029164687517),(182,56631627399206),(183,140203303493808),(195,139103322153156),(196,3984965149814423920645),(198,130857454854310),(199,10773348923201055662084),(204,129757741392005),(208,810742502202318980),(209,1026919682631073957),(210,1026915284316102788),(211,1026919682362613892),(212,1026919682631049348),(220,262474118076930293647676858374),(222,135254830104599),(224,105014636109975),(225,126455515512999),(226,126455112851590),(227,126455515504774),(229,4058770141607484596265),(235,56628070391816),(237,1008923427472842921),(239,73752334156245677089390726),(240,85771571437601),(241,981897982155816976),(249,307041168638452088749129302044),(251,12886237268),(253,119989023840511190087385094),(255,1135011022027219100),(256,3837377684775725842509),(258,134705074290838),(259,102266259734690),(269,16980385985),(271,125355601207437),(273,76473782561661418252648610),(274,130302598054029),(279,130857454854370),(282,3355828239),(284,120960574922900),(293,1148541614132084886),(300,2150158271677774314969489882882095),(306,32038895664264827462058000),(307,8449478080004202184840),(310,837766849014022289),(311,170161456337575601869779096912309474443270),(312,574473396168393918636818047112),(324,2150098844208105591415719610859524),(329,12953395363),(337,846777897163456660),(342,8412706195644597207197),(349,1148524019194282141),(357,69823350775825),(358,53881573171238),(364,105015844151461),(365,1148553159809392795),(372,68725651234845),(383,782403796863485137507091390469),(385,307041168527758110209454997532),(387,869298643609600157),(388,76473265890690621108625570),(391,1139514621251829917),(398,6789217066326187851933),(401,463926291520200745),(402,7084410015749225414812),(404,9076843046387611984070),(408,572025876515348512),(416,14905541226988338266156),(422,1148524020670759074),(431,257522057164158973076612423712),(434,436884902143926289),(436,56629010014249),(438,9113718510237896843432),(439,436895897461628957),(445,80273342496835),(446,32040223973969267557703684),(447,3689691127350883926025),(449,959367887847833764),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(457,1459212463857246212),(458,1459221259950268420),(465,1031444175731146949),(467,75566055071188231870718099),(468,1026937276964839556),(470,179225630400518),(472,135255434215631),(477,14899863687),(484,125908377272489),(490,572013782223036457),(491,60480052568102),(492,544757996422839463842024857636),(493,15053020595190753755202),(495,923326993851793540),(496,1144037465621381325),(497,110621361574201334557949990),(498,932334193106534532),(500,68725651497020),(501,986377388634980484),(502,68725584339004),(503,119860593524899),(506,53332622811168),(511,9003056068993060839629),(515,8744801651410431770822),(519,86321663098964),(552,8560329697177835462818),(556,1824007332746125330),(572,120960574849172),(575,1022438075987951764),(576,4161183766),(582,14899789974),(585,15101190294),(589,4612109407376003186714),(593,9372053998111913722006),(595,1148555359436914878),(596,1148545463832297679),(599,31435797989182994966487072),(601,572010485097168925),(611,2150173130585465956269840052797468),(629,1135030266232471708),(632,436900846606229533),(634,468430992672604201),(642,1148555359436939483),(648,779210706197250184),(666,15436906723),(668,4501496501875354517541),(674,69823350874141),(679,1062977070777794724),(682,2576128482901506729126833940480006),(694,1071984270166769830),(695,15571148963),(696,60480052568105),(712,563017030409134125),(717,1139514613868953628),(718,8302030241949530955840),(719,99516741918823),(720,69827176546369),(724,1639370194458083372),(725,1639378441399271468),(732,139103590523043),(733,626467786025566774630070681732),(734,1135037413527748780),(739,1648378493358686247),(740,1648386740299874350),(743,101166412464278),(746,127557241798831),(748,1144045712428351662),(750,73752887540551840397705364),(751,77078356160925530475372706),(755,38085258972469627871150124),(769,68726725247027),(772,314470321470415540720478142508),(785,140202699489443),(801,1071986467646464175),(806,77078282130749907755303060),(808,1148557009711014095),(818,139104060407996),(820,1031430429688086685),(830,140203706269886),(831,13825794191),(833,1751936540138848260),(834,675609770006683689),(835,1787965337157812228),(836,869298094524981415),(837,1751958533056086060),(838,1842008532686258180),(839,468429892288651341),(841,3350793),(842,8560316187478465282246),(843,562985691710398496),(844,69822545518633),(845,981901280825409620),(846,14315123785353289572356),(847,3252517),(848,2028404386586195586886435954900998),(849,66498779337645340180627590),(850,252559716987521837668862312452),(851,1769972931565568044),(852,106115020095621),(853,1783483730447679532),(854,14499618272979467206722),(855,1819512527466643500),(856,1842030525603495980),(857,56631627014151),(859,262462633392378466706752110620),(860,127558449938628),(861,3350845),(862,105561505751093),(864,3252549),(865,3318085),(868,1472735356159115308),(869,3318087),(871,14942340130748496445506),(872,3318097),(873,14610298737421724516418),(874,16912310364),(875,80273342496875),(876,32039854998555396720312336),(877,2150175604047360819385106782486544),(878,756685010740740136),(879,1026900988382969956),(880,68725181423645),(881,954843394345042004),(886,864771401797632064),(887,69827377856572),(888,1134987379439861884),(889,1143994578694602878),(890,1035908187637710950),(891,1008886589873487968),(893,657604719426961424),(897,1040453570586132612),(898,69825498579009),(903,959372835851313302),(906,125908847075538),(911,140202431004822),(912,810728206269186100),(918,127008694124740),(921,139103590383803),(923,990898033041580186),(925,4094124070),(927,92919471194260),(928,262463237855265752723526688774),(930,15503990919),(931,1139538264174731440),(933,114905475432480),(935,140203236507798),(937,15101313169),(939,1892499),(940,59380540940324),(942,1134992872366907445),(943,139101979811997),(945,959367887847751827),(950,2150098844208105591415721020260358),(956,9335115478367811158180),(961,125908377272456),(967,127007553274052),(970,68726255427661),(971,9297771570875368996948),(977,1134987379641188476),(981,314468809833471633322033012780),(982,76473561146694287958220968),(983,15369773189),(984,139103590686896),(985,524944913231458390017005650052),(986,828758550046343304),(987,4026966036),(988,4362461201),(989,70126220825214540153864254),(990,9408708773487171616928),(991,69823350931488),(993,959359089606967336),(995,114362498228360),(1000,468396903785209861),(1006,468400752277233669),(1011,140203236311206),(1015,292763115857453076),(1019,8523595835),(1021,7822356348138817650820),(1023,4362567712),(1024,4362567709),(1025,6936804533563372576901),(1026,69827377741886),(1027,8523849822),(1028,563009333223923780),(1029,69825297276990),(1030,140201827098822),(1031,468430990793293846),(1032,8523849825),(1033,140203706269907),(1034,8254898198),(1035,69825297104918),(1036,1144037465621504206),(1037,140202632429718),(1038,1098995421160833157),(1039,117112082702469),(1040,1067452076055625780),(1041,139104798736604),(1042,101716972797992),(1043,495453140528439366),(1044,563003285440069692),(1045,120960574963893),(1046,274854729019115366590001463342),(1047,15101313244),(1048,1148557007965921461),(1049,1139544861513105604),(1050,9003074083391570215081),(1051,15503868054),(1052,1099002018432434381),(1053,1148557009576886460),(1054,69825297096763),(1055,69827176415297),(1056,17114554566),(1057,140202833264775),(1058,1035953273654026336),(1059,127558449938568),(1060,621503028255454755554388623508),(1061,81919253839900),(1062,1112492474403037332),(1063,7822288786995836600404),(1064,15101296800),(1065,3557064724),(1066,139103590645948),(1067,101709120962600),(1068,139104663273524),(1069,1143996227424780340),(1070,262470492037476332793191841836),(1071,9002970478057333629075),(1072,869299194305118377),(1073,109412279795844),(1074,1139548159443902652),(1075,562979093835128852),(1076,1139548159443738805),(1077,1139548161054572605),(1078,14966317181),(1079,810736454149341236),(1080,139102986608788),(1081,123708347064456),(1082,1148557007965823133),(1083,127557107761288),(1084,106115020071048),(1085,53332622835729),(1086,68723033743380),(1087,139102986543292),(1088,139101979771037),(1089,135254024306823),(1090,9372053998112181805206),(1091,810736450055700532),(1092,954851638131720256),(1093,8560158546095726952584),(1094,88521222914112),(1095,57181517258799),(1096,15369773191),(1097,1013396237888684168),(1098,69825498669118),(1099,1139541563179573456),(1100,9335052421375286984858),(1101,9335178535359395504316),(1102,1139534415682732237),(1103,46733808001044),(1104,16845947030),(1105,9224371956933029240979),(1106,828761847775764616),(1107,125908376903785),(1108,1071984266475577509),(1109,869295894495019144),(1111,74357940935342691024781490),(1112,117111746961556),(1113,87970997764241),(1114,101165808402577),(1115,563000534513369133),(1116,69827377725500),(1117,121504558719036),(1118,4362567728),(1119,69823350849574),(1120,101164196749333),(1121,101165808459909),(1122,936835043887792261),(1123,127557107744904),(1124,127557644689544),(1125,414377898989232148),(1126,53332622934081),(1127,69823350833184),(1128,3837197511650619736100),(1129,1148557009711120606),(1130,32039670540121858879045636),(1131,9335047902374241239068),(1132,1139514621721690274),(1133,69827377741889),(1134,4026966052),(1135,3800484171886811750438),(1136,554002134774620196),(1137,4161183782),(1138,69825498578976),(1139,53332488618049),(1140,95668787273862),(1141,74357719601440902301991080),(1142,137997232881726),(1143,3837377660034230853670),(1144,122604070346817),(1145,69823350874150),(1146,76473634987712128990462130),(1147,436895898602479645),(1148,98965240840208),(1149,869299193499615293),(1150,130857454665901),(1151,9298230997419579539660),(1152,1148555905367113890),(1153,114905475416096),(1154,130300517498972),(1155,414377898519330836),(1156,563017029805154349),(1157,69825498677280),(1158,138001393885276),(1160,14899331207),(1161,563017029335531597),(1162,81919790981188),(1163,495453140528119846),(1164,563009333223923732),(1165,869298644079460514),(1166,68725651431484),(1167,563000536661000252),(1168,12886466733),(1169,1139538264443338916),(1170,1071986469257322701),(1171,382843355278901268),(1172,46732801286149),(1173,69825297129494),(1174,8117414157133615865989),(1175,69825297104947),(1176,76168082578372321199407124),(1177,436900846605959197),(1178,122602056810528),(1179,1148557009711120574),(1180,3557081110),(1181,35738289086493),(1182,135254023856151),(1183,68725651243059),(1184,563000534983155732),(1185,140201826631775),(1186,117112082825397),(1187,139102516822173),(1188,869298094323564692),(1189,382841706011574301),(1190,4362510374),(1191,81919790981202),(1192,135254830129302),(1193,101166412464276),(1194,292766963879641105),(1195,7084252354570109820981),(1196,9372008966515296960686),(1197,134154714382484),(1198,88515048620092),(1199,563017029335293981),(1200,130857454641328),(1201,9335083933370082041876),(1202,617050326306177060),(1203,562996688168656916),(1204,123708347285640),(1205,1108009217485824198),(1206,15503991003),(1207,631407757753825344061393076372),(1208,117110941851817),(1209,869295895300382880),(1210,73752887558569537844977832),(1211,262473817100029646078455365636),(1212,127558449922184),(1213,101166278246535),(1214,123709823754400),(1215,139103322087584),(1216,76473782561597090781634601),(1217,15101190304),(1218,140201759989950),(1219,123709756276893),(1220,101165808402565),(1221,1139511872942538909),(1222,572025877857533981),(1223,8486511185232728072233),(1224,127007687491734),(1225,571992890360987677),(1226,13960249513),(1227,1022420481855627428),(1228,68723839320093),(1229,1022418282630906004),(1230,14295793845),(1231,87970863448199),(1232,15503483006),(1233,123709756588182),(1234,140202833658006),(1235,1144038561307148390),(1236,15504023718),(1237,9298023808193663434908),(1238,16980385949),(1239,1148544912331382946),(1240,140202833756310),(1241,468430992873930790),(1242,9408947493955041632418),(1243,76473671809121789301661864),(1244,1148547662855143593),(1245,69823350874134),(1246,1139516821281816738),(1247,9002970490149545255045),(1248,69827377872958),(1249,9408947485158747242658),(1250,9298194926832661831741),(1251,1148555360443547711),(1252,1148553159808868374),(1253,10133970997),(1254,9408979023552426016954),(1255,103912372183072),(1256,810733703222796349),(1257,15101296847),(1258,12147966099),(1259,8389140509),(1260,4362510365),(1261,12012994582),(1262,9002857885867424759941),(1263,4612172464368527310884),(1264,743151119899574340),(1265,465521072037195040879723323460),(1266,1148557009710989502),(1267,76472970796818191319736488),(1268,562979093835259945),(1269,563007134804648013),(1270,53332488708128),(1271,563007134804353069),(1272,140204511649982),(1273,490942942623146004),(1274,17114603680),(1275,53332421550148),(1276,572010485097603104),(1277,140204712902846),(1278,53332421550112),(1279,468430992873930793),(1280,8523726945),(1281,125908377288852),(1282,1139527817807437981),(1283,17114480847),(1284,16980287693),(1285,981897982156210240),(1286,8523227183),(1287,1144034165945630846),(1288,1639370194458026028),(1289,110016861721360227189096492),(1290,10133946421),(1291,16912310332),(1292,9408974452874400833575),(1293,8389484636),(1294,68726054076475),(1295,68725651284027),(1296,1148555359906676926),(1297,572024227247915055),(1298,125908847075509),(1299,69825296998447),(1300,414377899123326996),(1301,37480722203628425615786028),(1302,15503966418),(1303,4575283464424686755886),(1304,58830852235300),(1305,4685941425713019625513),(1306,292768063793922070),(1307,27491079413798),(1308,68725181653069),(1309,68725651152941),(1310,8560316187477793742984),(1311,468430992672219143),(1312,3837386693622905561120),(1313,9408974506756511072358),(1314,3837386693621563334694),(1315,14905446628855839596585),(1316,3837386691975785865248),(1317,12818202662),(1318,1148545463832150192),(1319,486445941273698372),(1320,1148557009039663285),(1321,17046528094),(1322,69826371149918),(1323,69825297129531),(1324,495453140528185385),(1325,140203236507838),(1326,15973802213),(1327,17114652898),(1328,468430992873545735),(1329,126459138875433),(1330,108312969494662),(1331,68723839295520),(1332,1035953268285317136),(1333,55528894308372),(1334,1076417492458979369),(1335,1026940575633997924),(1336,1139540462862344349),(1337,123314344747336099095494722),(1338,4362469408),(1339,1148545463832068262),(1340,122604070346814),(1341,1139536614907093149),(1343,69826370846779),(1344,123314344747337198137344066),(1345,623995532539951397781544075412),(1346,32039854998555396250550288),(1347,1148557009576493229),(1348,9408978994413287415970),(1349,981896882308792452),(1350,1139536612759666850),(1351,269902968788186869195566759980),(1352,33551602663459632861003820),(1353,121504558489632),(1354,125909249728676),(1355,477438192128532521),(1356,140203236507816),(1357,9408947485158948569250),(1358,468430992873914404),(1359,1148553160883421382),(1360,56631627472937),(1361,140203236368560),(1362,56631627259945),(1363,15503966421),(1364,127558852673672),(1365,15503851656),(1366,454892702778163205),(1367,1144052852139499615),(1368,3689691126247949647876),(1369,1108013067185807526),(1370,1099008066954502340),(1371,563003284902903825),(1372,563003286044024861),(1373,106115355779234),(1374,1148544911525945506),(1375,1098981675520778292),(1376,9261364504478491115668),(1377,797227850733527078),(1378,1108007568217268247),(1379,8560329703774234132630),(1380,7121271974300132548756),(1381,7859209291242790887558),(1382,14295670917),(1383,1044949476517675141),(1384,15503966358),(1385,8560316187477793636484),(1386,74357498236005667501834374),(1387,127557309087877),(1388,135254024773782),(1389,9002970490152766840979),(1390,468430989316923428),(1391,936857587298787463),(1392,122059078746150),(1393,17114652901),(1394,69827377872990),(1395,66498484090639526938181777),(1396,1148555360443285679),(1397,140204712829133),(1398,1139527816062607517),(1399,1148557009576632508),(1400,4362485782),(1401,4021840609817492029444),(1402,17114603665),(1403,56629211316271),(1404,56628204453895),(1405,468430992672694351),(1406,130300517253180),(1407,8560329705973257404550),(1408,563017030878896181),(1409,119859250946199),(1410,1148555359906750654),(1411,101167217770629),(1412,137998776655934),(1413,127006882168968),(1414,139105000005852),(1415,139103590645979),(1416,106113677393948),(1417,1044961021591658672),(1418,950348591616041092),(1419,139648111247486),(1420,101165808386183),(1421,1144039660952993897),(1422,9334921799940239065116),(1423,7859159753297432559764),(1424,1099008066954502308),(1425,135254226026646),(1426,7859128219301800099880),(1427,8781713125361339580448),(1428,2720990398098581449945922906538525632085196866),(1430,954862087519248519),(1431,129757943177392),(1432,563000535318634528),(1433,15101313184),(1434,139103590228131),(1435,123709823385745),(1436,9002961468658854166676),(1437,123709958095041),(1438,1098995421161300116),(1439,15369609380),(1440,73751743860435318383739014),(1441,15369674900),(1442,135254830178439),(1443,53332622934045),(1444,140204712976574),(1445,1013431976714281105),(1446,120960574529669),(1447,8191345277757144875156),(1448,101166412382356),(1449,981897982156111924),(1450,1841981044291584004),(1451,562985691106394148),(1452,101167217770643),(1453,14899290247),(1454,2150190453584585906418744278794244),(1455,140202632405182),(1456,292768063391268881),(1457,56629211340841),(1458,127557107253381),(1459,1076417492459208774),(1460,70126183868677649702387846),(1461,67076786634805),(1462,135254830104711),(1463,15503892630),(1464,1013431975707672733),(1465,12349341831),(1466,6510092336),(1467,15101190279),(1468,572025878662881333),(1469,1819512527936544812),(1470,292763116192899092),(1471,10133946418),(1472,16980287645),(1473,69823350931504),(1474,140204712960188),(1475,1130538761300000918),(1476,17614096561584327188230061121174118446),(1477,77078097870495645380886678),(1478,77078356097894928780533922),(1479,572010483352510493),(1480,1026943871617933408),(1482,15369674959),(1483,1062977070777794597),(1484,2150158272886700134584118252052486),(1485,436884902144081949),(1486,113812742635655),(1487,117110136447136),(1488,32040223973969267557703701),(1489,3837386693624248025165),(1490,9371990951015598104741),(1491,81073589989720068),(1492,1008926177124515936),(1493,139104194724045),(1494,14905446628854698606621),(1495,495453140527923222),(1496,69825901010991),(1497,454892702778335252),(1498,123709823754433),(1499,563003286044188737),(1500,14765695109),(1501,990909029970133125),(1502,101165808377992),(1503,69827377856604),(1504,1135026966690889852),(1505,9999654948),(1506,1035947774888738918),(1507,77076142272404161106804893),(1508,15100805215),(1509,1112492474403037317),(1510,56629009989673),(1511,2576175541549621358745259415650348),(1512,15101100201),(1513,8523137046),(1514,69825900912662),(1515,7121168344774156394517),(1516,95668787273879),(1517,69823350833181),(1518,60150036978055297937506438),(1519,69825297104934),(1520,981897982156013608),(1521,9408979010356273127603),(1522,468429893160902701),(1523,122604069830694),(1524,1044934630695026821),(1525,127557309087889),(1526,563009333223759925),(1527,2878011867357325082628),(1528,170158797597617920302580027809389938745390),(1529,68726725238869),(1530,572013783833624617),(1531,563000534983155748),(1532,16616688747296235092697038377055305734),(1533,14905446628856040955950),(1534,454896551270432809),(1536,4161232934),(1537,1643872141999194156),(1538,3837377684775725506565),(1539,262463237744544753136515039236),(1540,139104060407869),(1541,69825901010985),(1542,11207688214),(1543,15101116585),(1544,29140413980717),(1545,554003234286264358),(1546,2251609936497483573855380341899308),(1547,55617081739906142700634246),(1548,2398355985748044619813),(1549,1139548161256030396),(1550,468430992672546863),(1551,6198808639032118452264),(1552,53332622876701),(1553,123707206213789),(1554,12684107805),(1555,140202632265839),(1556,828755250907349137),(1557,9335115471767049879709),(1558,102266461036706),(1559,123705863176220),(1560,108864805871752),(1561,9408965512753544028359),(1562,9335047910077265846336),(1563,69826371108929),(1564,981897982155915292),(1565,130856984641705),(1566,123705862881296),(1567,9371648620262064889941),(1568,936861435723579525),(1569,8560118008751278063751),(1570,1062963875161702575),(1571,131398552559657),(1572,810745251047669812),(1573,1013431426018943123),(1574,114362498449553),(1575,55617229250801738645028916),(1576,572024227046481959),(1577,5172640922157994983524606187921570),(1578,1044961022799421573),(1579,8265145769249046364316),(1580,9335065932723052249140),(1581,4612140935321771057205),(1582,126455716831366),(1583,2535563671855448907461402672087084),(1584,32947139744644019507281964),(1585,20771337597365468528672608820727742493),(1586,129757943013552),(1587,7121271971552024608925),(1588,46733606690845),(1589,307041168638452088749129244700),(1590,307041168638461097597651427356),(1591,139103590703292),(1592,68912756696696125531791401),(1593,486445391383273513),(1594,9408947491206262562978),(1595,76472860120867243220533288),(1596,1139548160047816861),(1598,1026919682362122292),(1599,127556302217379),(1600,9335083931727190958242),(1601,1076487319165960318),(1602,79792683055667943508590596),(1603,604186074354943536044875063464),(1604,9335151509363181977757),(1605,2150098845719558045365482201071620),(1606,9335079424828760301736),(1607,14899790003),(1608,126459139391593),(1609,1144040760464621673),(1610,97315302416444),(1611,1144040764491153513),(1612,1035953270701236276),(1613,17613995112394178188941906138840055814),(1614,12684009508),(1615,77078356097894921062064160),(1616,126459139350633),(1617,124809201172684),(1618,1139544861982818523),(1619,9335047913926496157736),(1620,990909029164556421),(1621,860289795288826018),(1622,14905446628856040898589),(1623,14905446626656480772125),(1624,9335047913926496256052),(1625,35738289045533),(1626,55529364168745),(1627,139102919499972),(1628,56628405936150),(1629,127556302168104),(1630,12684795957),(1631,887268507200053349),(1632,12953395366),(1633,17047216301),(1634,127557241979016),(1635,9335061429123894853728),(1636,123709958095053),(1637,65894242622850078675615876),(1638,468430992873791529),(1639,571992889958408224),(1640,35737282355232),(1641,121502545199133),(1642,864776896872185889),(1643,495453140527947798),(1644,292758717542432797),(1645,896276805966422054),(1646,1035953271506542656),(1647,14631444613),(1648,571992890830880815),(1649,140202833756358),(1650,138553833906273),(1651,1108012517094138022),(1652,140201759916165),(1653,563017030140862524),(1654,495452590436827177),(1655,135254830129350),(1656,16443490502),(1657,1013431426018992285),(1658,292763115253374996),(1659,139103322226907),(1660,135255031431375),(1661,8302016731151454191718),(1662,9076870067984168173734),(1663,1071983719806976166),(1664,135255165747398),(1665,140204713033950),(1666,8302016732800855998516),(1667,16980386011),(1668,9076797972452616487044),(1669,485327204680259454180025704541),(1671,6510092348),(1672,12684369985),(1674,1148540514217656372),(1675,9408879921268060913716),(1676,32039412231650634287644678),(1677,94294533977181262300711623239246915224621961246457860),(1678,2109625644049427104852917405163524),(1679,772460822341068900767429617575910729520193178523731804164),(1680,27085576255250382758727810729191481348),(1682,1892515),(1683,1335398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb46938b630db9 0x22b600b8013001a 0xbb43b088810e2d 0x243e3db82dd05de) (w 0xb7417788810ec1 0x6dc35982b494fb 0x1aac34f8687031e 0x98a0c7c75b0e86)) (q (w 0x1a7e0a382638d6a 0x238c1ae81b70d0e 0x1d0c105818f065a 0x29f446e88ad0392) (w 0x2ec061894b0e2e 0x349c1428af7121e 0x3407c81f70dda 0x29f445e80170026))) (q (q (w 0x7dc376894b0e2e 0x5c009800d050a 0x1c1f7418f81f2 0xb0a359c6230c66) (w 0xb0a35ac1030e7e 0x4941d481090b1a 0x10a40948beb079a 0x1c4050809f0126)) (q (w 0x7f4009800d089a 0x52c0a3874d0df6 0x20041ae8717027e 0x1bb445e8253066a) (w 0x3414a81f708ce 0x63c07c80170026 0x4a468383ee824b 0x1c12094c4df02b2)))) (q (q (q (w 0x2cd436f8ca10d1e 0x22541b4885d0e6a 0xbac2ab8743066e 0x4a43a68af705be) (w 0xbbc3b082ed0e2e 0x1d6c1428d2703ee 0x5c376818f024a 0x10a607c8013001a)) (q (w 0x11b40fdc0bb03f5 0x3ac0db881b08a6 0x188c19a848111c6 0x104453984290de6) (w 0x2bdc35886ab0e86 0xbb438b81290e9a 0x349c0fb82ef0ec2 0xb7c3ad82eb050a))) (q (q (w 0x1bb407c818f024a 0x7de009800d002e 0x1d9421485c11401 0xcd424080eb0d66) (w 0xbb438b81290e9a 0x3e409282ef0ec2 0x5c376818f1a4e 0x3e60fb8013001a)) (q (w 0x2ec092c45708d9 0x115460e885c8253 0x63e3ad87430bfa 0x7de2ab88a71941) (w 0x10a60bb81711529 0x2d420788670035 0x103e009800d002e 0x1c162ba857b1975))))) (q (q (q (q (w 0x333438bc2930e69 0x3400b8b430dbe 0x103c0fb80f90026 0x145c09c852083ef) (w 0x1acc3118b5e8273 0x3ac3a886f3167e 0xad4666832b0692 0x1b740d9857b06d2)) (q (w 0x3e40b981711982 0x4c00b800d050a 0x2f7c0d98716881f 0x1cfe07c834909fa) (w 0x3400b81f70dc5 0x3e20fbc2850026 0x13544be47058e0a 0x149c16e88ba8e87))) (q (q (w 0x1d34279816306e6 0x80c1a98811100e 0x3e415e866b03fa 0xb7448e41fd8e72) (w 0x2474236420388da 0x2afc05a82028ecb 0x1ce40b881750552 0x169c69087168407)) (q (w 0xb74414865b0722 0x18b436f89eb0976 0x167c009800d002e 0x3e415e83830e92) (w 0xae2433c17502e2 0x6dc07782fd031e 0x2354300891d05d2 0x35c1c8846d0036)))) (q (q (q (w 0x219c15189e3016a 0x80c31686df13d6 0x1d840fe875b0976 0xaf41c187490b3e) (w 0x5c4207873901f2 0x4c00b800d02ea 0x1d340b189f4831f 0x1d840fe86f3031e)) (q (w 0x5c006840f01f2 0x18a455f418f8026 0x63c0fec739062a 0x3e42078739057a) (w 0x13ec57d8516831f 0x80c31686df0a62 0xe0c3b087490976 0x5c40ba873903fa))) (q (q (w 0x340098017031e 0x1c5a101c70501f2 0x145c20b841314b2 0x63c07c81f70976) (w 0x80c0c784fb0e0a 0x173c1b581e483ef 0xda4075873500ea 0x5cc0b8832b0566)) (q (w 0x1b7a15cc28501f2 0xa4c2dc86dd199a 0x18cc15c89e50c46 0x1c1410181f70ec2) (w 0x4c00b873f0de6 0x29520fbc0f9001a 0x6cc52c85630832 0x3e40c787170b82)))))) (q (q (q (q (q (w 0x27d437942038e0a 0x7dc3a681630406 0x4c00b800d01f2 0x1d4459f86b283ef) (w 0x5c415a8aa101d6 0x1b740d9818f0822 0xaf439082850582 0x80c37980f903ee)) (q (w 0x5e0068013002e 0x15820c7c5090a55 0x7f2022c563008a 0x15ba0fbc739057a) (w 0x132429341fd8b02 0xaf41c142038a06 0x2b220bac17102ea 0x5c407c82bd01ae))) (q (q (w 0x135426483ee8573 0x2be14280ae86d7 0x21b44a8838381d6 0xdcc16c8378881f) (w 0xdce317847685b3 0x2db22b1c50716d9 0x2dec1b0456f8a06 0x167e06e847c8b03)) (q (w 0x2ff22dcc0df163d 0x54c4aa4623927e 0x14c42bc8a488d67 0x1c5e1dc83288e0b) (w 0x7d410b822112b1 0x1cfe01b8ca8842f 0x216a3a8c28516ad 0x2d0c05a817910a6)))) (q (q (q (w 0x275c398475b8faa 0x138c268800e90cf 0x55c5818126914f 0xbbc39887a709a2) (w 0x8743fe8bf705f6 0x1e4c0d1862703f2 0xcc256899d08fa 0x5e458b873f006e)) (q (w 0x25aa0d1c21f08b6 0x1fca456c6350772 0x26741c68837153a 0x1fac22d8179034e) (w 0x1f543ad81a31636 0x243e17d8bf6917b 0x109450784e30e62 0x124424787fd093a))) (q (q (w 0x11f425686050c4e 0xdc22d81790e7e 0xdc4ce87930066 0x1f543ad81a3117a) (w 0x140c2648b4e8067 0xafc5a841a388b6 0x1fcc64b8a9c884b 0x1fac22d8179106e)) (q (w 0xdc58b48bd871a 0x22f63ea875b117a 0x339c24e80a908fd 0x11c0ee8a0f0de6) (w 0xf3c21e8443005a 0x2dbc1d98aa70796 0x7762ba8c970c6a 0x6a223fc62f15b5))))) (q (q (q (q (w 0x85e379847f042e 0x1b0c5fb8caf0e61 0xe4c3c984ad09a2 0x85c00e81950e7e) (w 0x159441383fb046e 0x32dc3fe85430a82 0x110c3f98a0f0a62 0xeac1d783b3076a)) (q (w 0x163c03a83cf07a6 0x1fac22d81790ff2 0x1d6c01988bd03ba 0xcac24040338faa) (w 0x85e22f847e83bb 0x10e21c9c2e7180d 0x117e290851b082a 0x2d1a23fc0710141))) (q (q (w 0x25d455d46c38982 0x1d6e40087308e7f 0x11bc236838d12c5 0x22f6281800688df) (w 0x167a396c3b30e59 0x134423d459f873e 0x1cc44a387fc927f 0x2d824a3c2ef05da)) (q (w 0x28e42904955828e 0x16dc63249598976 0x25ae078849092c7 0x25d654583af001d) (w 0x1274210840116a5 0x1304425847a93c7 0x2d4a4f2c467095a 0x3540804a558992)))) (q (q (q (w 0x946128809294fb 0x1c82545c161166d 0x2d4a54ac0f301e2 0x341c4c18c5912fa) (w 0x2afe21f8d0492fb 0x2b26293852d0a06 0x295256dc3ab104d 0x2c0e56489830e86)) (q (w 0x2c6e2f5826b0bb1 0x19542d1844b165e 0x221c5648983095a 0x144c33583550c72) (w 0xc2464085f49593 0x18943d68c59087e 0x14dc56487911042 0xd0c62f43098e72))) (q (q (w 0x7fc20c811b098e 0x270457288270452 0x2afc2df85d9092e 0x169c2fa85ed087e) (w 0x196432b85a30b4a 0x19ac3c6878105ba 0x1e2c3c886390a26 0xcac5e48804898f)) (q (w 0x1e24263816306ea 0x15ec184821b0f22 0x3462263c78b0ece 0x29140b685c3007e) (w 0x6cc2b88aa103ae 0x131c1298abb058a 0x1d9c2bd878d0e72 0xc2618487890f16))))))) (q (q (q (q (q (q (w 0x301a263c34f15d1 0x261429547ad8516 0x26160ab8bc69043 0x1c6a55dcb1b0be9) (w 0x2a8c68b4ac9828a 0x33b2551c739157a 0x101c3c483ab0a62 0x25842fa85bf0b5e)) (q (w 0x724551878b08ce 0x2a8468f44078886 0x291460285710aca 0x101c2c487890a62) (w 0x6cc3c6878107e2 0x1e4c551878b0af6 0xeac54f44078392 0x18cc2b8816d0b7e))) (q (q (w 0xeac52c49618366 0x17b45a985bf1082 0x1e242c485b102de 0x2a8c3c5857b12c2) (w 0x18cc68a8a9b0392 0x9d454d49618e72 0x18cc39c8d1512c2 0xf5c59f878892c3)) (q (w 0x26d40e985bf02f2 0x15ec4b0840704a6 0x1ce4551878b0366 0x101e3c986330392) (w 0x2c4a4b0cafb0a31 0x26f46404a9f8886 0x221c5814aa384d6 0xe5c5a94b038f0e)))) (q (q (q (w 0x116c456872d12da 0x2e5441c8a549627 0x2c4c64c862b000a 0x18d438b4a5588b6) (w 0xe8c2d78ab48e2f 0xecc4f183ca9627 0x12b429049e3954e 0x134438d814f000a)) (q (w 0x113c22186ff16a6 0xf240028b950866 0x278c3c5857b0ece 0xf262ba839d000a) (w 0x2a524f1c0751555 0x21ec37f4b1b9772 0x13cc4f18433089e 0xf2464c8c7d154e))) (q (q (w 0xf2452a87868793 0x278e68a881a8793 0x1e42128c42f04a1 0x301c15a442f9022) (w 0x33ba52ac60108ae 0x5242904b1f8c6a 0x2cbe4e888009657 0x112c37f8b2b0f0d)) (q (w 0x2cae2568433089e 0x203259ac14b0efd 0x108c20f8b4f9026 0x182430089128847) (w 0x18e419b85a10566 0x176445481a896af 0x59413d8c4303de 0x21ac3c845d9820e))))) (q (q (q (q (w 0x176442b88050f7e 0xd242278bf50ece 0x2d4c2818787028a 0xe5c1e383c50e42) (w 0x1e4c06c884b019e 0x1814319847b08ee 0x22843c584f30842 0x2c6c41b848d0922)) (q (w 0x119c59580051772 0xf1603a87c708b6 0xfd420b84ad1651 0x1c6c0a2851f0a36) (w 0x189c5c0845b0792 0xf1e3c887890f02 0x28ac2d585c51805 0x150e29f85430426))) (q (q (w 0x145c3c281870f0d 0x1e441fc83f3071e 0x171c5ef43f9871a 0x1bac4ca876717ea) (w 0x1e0421984170d5a 0xed45ee45c58f1a 0x24b422783cd152a 0x1c6c2cd86ff11f2)) (q (w 0x12f409f814b0292 0x171428b851f095a 0x19c431f86730e72 0x171640387910692) (w 0x82c61d8b831891 0x2fd4304876717ca 0x17143c3872d0f16 0x18fc2fb87f70f02)))) (q (q (q (w 0xd2433985bf0ce2 0xf1c3c345c7871a 0x18fc2fb8673030e 0x201c3c883490ce2) (w 0x1e2c5fa8766830f 0x17ac39683c78b1e 0x15043c385a30896 0x61c3c285c70b8a)) (q (w 0x16fc33885f7071a 0x150c29b83490ce6 0x19cc3fb878d0f02 0xd24338863f0bee) (w 0x135c32f4187900e 0xfdc1fe85170f0e 0x1e1442c853f0b46 0x202c0c3820107f2))) (q (q (w 0x19c42fb86370f22 0x2be20c3c8070692 0x34540644201947e 0x14fe54a883687f3) (w 0xfe22a0c9bd1519 0x15d432285cb1756 0x150e0a488e487f3 0x1e1c219844f0dfe)) (q (w 0x15d4607807507a2 0xfe43c983b318fa 0x16fc50043f99932 0x171e5878b528b8b) (w 0x2a7c2fa85d51656 0x15d439c8aa30a82 0x171a2ecc3f90b5a 0x2a7c2fa8b2b087a)))))) (q (q (q (q (q (w 0x171e1fc85ad0aea 0x1e2a2f5c4fd186d 0x1d9c643857b0a66 0x54c1b0463f8aea) (w 0x21ae68387868f8f 0xcdc454cc9f0f25 0x303a3e3c1530f8e 0x2c3426d873912ea)) (q (w 0x30b4324878710d6 0xfe431285ad0c7e 0x22a2472c5c70e72 0x1f1c47248a9919e) (w 0x94c31f827d0dfe 0x16b42ec877f0b8e 0xfe62ba83f90c4a 0x171e586849318b1))) (q (q (w 0x1dfc2e387c70f0d 0x9ec54a86ff0c92 0x1ce40cc827d185a 0x66612985890b5a) (w 0x171e24883ab09e9 0x52c45445d987f2 0x176454a87af0f0e 0x32c22ecc7670b12)) (q (w 0x1e2a002c005172a 0x187429785330bb2 0x18940cc8c870c22 0x1dfc12985890b5a) (w 0x22a20ccc7391546 0x6643d887870b12 0x1ec40a587868a5f 0x13f449945d98332)))) (q (q (q (w 0x2e2420b85ea8c7f 0x295c1fa851f144e 0x27e4297878d0f02 0x17642c48c9f0f26) (w 0x1e140cc87b10f0e 0x16fc0224005800a 0x1e4c27e80048a5f 0x1ec43c385d9193e)) (q (w 0x3292002c5890332 0x17d42ea8b531656 0x143bf8541153e 0x1ce42d685890332) (w 0x20542d040058c4a 0x150653283ce8333 0x175622d8a0913c5 0x146a2ecc06b1629))) (q (q (w 0xf741f046499592 0x112c62c852287c3 0x2ac44c47c78f0e 0x116c504847712ea) (w 0xed439c878510b2 0x146c3c284ad10e2 0xfe40c340ab9266 0x216627980050f12)) (q (w 0x226633289cf0efd 0x1d7c44080e30efd 0x1e140a489330e36 0x142468a85d50f0e) (w 0x13cc24388590f26 0x2e241af40e38dfe 0xfd428f88950c12 0x1e4c27e833d0fee))))) (q (q (q (q (w 0x15942df82371a06 0x1e343c088271492 0x1e2c29883ab07f2 0x52400287890766) (w 0x1bfc1d780e30f8e 0x61e27e818686bf 0x18142da8a9b0f26 0x191c26986630cca)) (q (w 0x46c2cd875f12ea 0x143c483f90e72 0x1dfc1d780e30f8e 0x13f4055435f86be) (w 0x209c2df8d030f26 0xeac002878907f2 0x1f1c0a483b30f16 0x1c6c37f83af01c6))) (q (q (w 0x163c08e40ab86be 0x27840f440e38ece 0x476039827d0b1e 0x14c408e81ab1365) (w 0x163c03983d3071a 0xeac002878907f2 0x2ac22783b30f16 0xeac1fc84f480e7)) (q (w 0x1e241d9878b0a62 0x1ce0398767000a 0x16cc10d84db1131 0x2ae3c3897d027e) (w 0x94c365852f0be1 0x4763df8bdb195a 0x10c41c6809712d1 0x168c2ed86ff149e)))) (q (q (q (w 0x333c19e811d12aa 0x1e2c0b185310efe 0x1c6c2c785830ece 0x274c26b84df0d2a) (w 0x2ac5a984110a0e 0x143c483f90f1a 0x4fc225886b00e6 0x1f1a04bc78712fa)) (q (w 0x1e4c31986510a12 0xf3204bc787012e 0x2d4c23184050bb2 0x1cc39c88410916) (w 0x88a055cb2b0c66 0x1cc39c80ab19e2 0x191468189fb049e 0x101c07140ab8f26))) (q (q (w 0x12b4615871a81c7 0x2eac122851b1266 0x16cc22187390bea 0x47604b8a090f0a) (w 0x1b642568c090d65 0x1c1428d89fd0a3e 0x163c2c187670f16 0x38c3bf814b023a)) (q (w 0x110c2d98a090f0a 0x2ac2798d1507e2 0x1e243c687810f26 0x25a055c097000a) (w 0xfe40c340e389fa 0x47604b80050f12 0x61e5fa83c50ecd 0x340a055c11d0155)))))))) (q (q (q (q (q (q (q (w 0x38c3c9411d8ba2 0x2b5a071c0ab023a 0x122c54a8635078e 0x10f40398349091a) (w 0x38c055811d0f26 0x163c1e2869481c7 0x1cc3c58bf50ece 0xd24279843d07ba)) (q (w 0x38c2878793000a 0x114455940e38156 0x1ce407186350b06 0x293a071c0ab087a) (w 0x29145d189f71456 0x163c1c687670366 0x1e042ec8695079a 0x143c483f90e72))) (q (q (w 0x10f420883dd00e6 0xec43c5846308a6 0x1e1430980ab0c3a 0x193c04b80e308b6) (w 0x17442878d02800b 0x25e2bf871680e7 0x142467b8abf0a45 0x221c2e740ab98b2)) (q (w 0x38e02882c106aa 0xb0439c827b18cd 0x130449a8910823b 0x51402780050f22) (w 0x47438d404f81c6 0x149a027c1bb009e 0x220a071c52b1656 0xb04455411d88b6)))) (q (q (q (w 0x2a6a027c04f00c6 0x19c54342238c66 0x26421afc6330446 0x12944ba43bd877a) (w 0x2c6c4b589510166 0x181423c83970e72 0xf1622d847b0c1a 0xf1e00288070f21)) (q (w 0x13cc3c98349030d 0x1e2c248848d0c66 0x2c1da853f01e6 0x29e43c8418788b6) (w 0x20143c843f9800a 0x25d41e64523800a 0x2ee41cf8b2b0992 0x68c4ba453f8e72))) (q (q (w 0x1c8454a80cf091a 0x8120d1c7390a7e 0x68c26a88391636 0x116c29184fd0f0e) (w 0x1e1a0d1c34907f2 0x13f43bf83c30612 0x2a545fa8685091a 0x68c03a806b0ece)) (q (w 0xd241fc8aa70f16 0x81606e89be8347 0x1922184c06b1529 0x206c4f184f309c6) (w 0x12b422d88110f26 0x51448587928787 0x2e04270871b13c6 0x12b422d83c30f22))))) (q (q (q (q (w 0x1c8406783c50612 0x1e4a0c3c18700d6 0x1e1c4d880650346 0x61e184845b030e) (w 0x1d9a0d1cb2f0e35 0x1e2c29884f5132a 0x1e241e683ab0766 0x2c6c5a1839f1656)) (q (w 0x61c54a80dd0792 0x287c437871a81bb 0x195410a86a705d2 0x1ab431d84b10cb2) (w 0x1e343c085c90dd6 0xfc4080813f1492 0xc24361884a8613 0x5b411b80050f22))) (q (q (w 0xf240c38531104e 0x1e1c233866b13c6 0xeac40d84f31362 0x116c06e86330922) (w 0xc241d9878a8613 0x37422d86330922 0x11dc669884a8613 0x1e2431583a308fa)) (q (w 0x18cc56c84670612 0x143427989b10f0e 0xc2606e845b1036 0x1e4a1d1c0050f21) (w 0x13cc1e1c309078e 0xf1e06c8892878b 0x1e4416e84d70cc5 0xf1c38d81a31002)))) (q (q (q (w 0xf0c27e87871606 0xf1424786050c1e 0x1e4c06e818708b6 0x8442a340dd8612) (w 0xc261068360830f 0x19ea1e1c509105d 0x189c1e2c64518a6 0xf2619b8364878f)) (q (w 0x22216bc2d71955 0x22604e809f02aa 0x1d41d9858715a5 0x1d5c1d98540813f) (w 0xb4410c8caa87f3 0x119623288ae8a47 0x14fe3cc82f50e45 0xe22a0c46111e9))) (q (q (w 0xe942a940e181c2 0xaaa1d2c62d033e 0xc7e316819d063e 0x126a2a3c1470e11) (w 0x2c2a24dc455096a 0x217225ac387070a 0xd7432d822d07ee 0x154e5988a1f06c6)) (q (w 0x1d522e7c5fb117d 0x19ac2eac0171342 0xebc5a745db869a 0x16243bc46138ba2) (w 0x5c60bb81710b5a 0xbcc1ad820f0cad 0x83e26b8cc682ef 0x24b2323c62f10bd)))))) (q (q (q (q (q (w 0x58c0c7464982aa 0xca62bf8328831f 0x2a7a2b7c4610add 0x118c4b546858b12) (w 0x108e28784228d87 0x2e3237fc5951521 0x15ec52c47058b12 0xfbe1f78cfa8e2f)) (q (w 0x29120b9c17308a1 0x18ac02944518af2 0x15e61998a3480a7 0x7c65c481f104b1) (w 0x154a12cc38114a9 0x90c04943819436 0x1fa2049c0a10136 0x293204dc7f10aee))) (q (q (w 0x168c5cb40a18896 0xe342348bed17ee 0x58c599424385de 0x11b450d8ba08aa7) (w 0x8fc475477988d6 0x14123c4c5ef0ad6 0x15f43bd45058c96 0x8fc2b547c78fd2)) (q (w 0x15ae31886171202 0x2372425c43f0861 0x216617c86ef0426 0x25c4b6839907dd) (w 0x1dba04bc5570e5a 0x26aa42fc7cd0af6 0x126432c486b83ea 0x10fc53744998c76)))) (q (q (q (w 0x28dc0e9463b888e 0x3c407986f690df 0xb2416382b29127 0x226606d89488593) (w 0x15a40cb83bf0f11 0x2ad459085330c6a 0x301a1dfc62d0afe 0xa2c2fd82af02ee)) (q (w 0x57459b42af851a 0x274c5e2457f89be 0x1e7c0a387be8f13 0x1fcc44082dd0636) (w 0x33242bf870d0a12 0x137c683878909be 0xacc15782b68aff 0x2b92157c001066e))) (q (q (w 0x2ca3c4c417082a 0xed41c3810f01e2 0x51c1ae40b392ea 0x37c084410f85de) (w 0x159a454c2bd00e2 0x30a211dc2330476 0x1ac53e48ab82c2 0x15ec0d9880e915f)) (q (w 0x23965b88974917f 0x181433c88cf0ff9 0xa3c16a82a90bc2 0x94c10c8523064e) (w 0xa8c3b08be903ca 0x30341aa80db032a 0xd6210cc7a5066a 0xb5619a82a305ba))))) (q (q (q (q (w 0x32433b8c470fe1 0x1ff432686330a12 0xb540cf87e917b6 0x3ac10c877b04c2) (w 0x1e940b08711027e 0x4240ac872f02c6 0x6cc46f421981b6 0x1f603e851085ab)) (q (w 0x1bc2193c0d71261 0xdf21acc0db019a 0x2d4193451187e6 0x178603587a2864f) (w 0x1d8c5838b190de1 0x23743a088528c9b 0x1e8e1d98bea8e83 0x1ff42e2c5c514b9))) (q (q (w 0x25c3ef853314be 0x1dec2bd87f10f8e 0x3cc07886f08f8f 0x1174264882a91bf) (w 0x135406f82389057 0x906120828091d7 0x17c42f985490b79 0x204c490847d0482)) (q (w 0x142c2e887530cfa 0xeac5704241887e 0x6cc3fe82819466 0x22b428387f10482) (w 0x1dec3e3833508b6 0x37c15e82bf0f4a 0x20ac4758bc10c5e 0x37c12045498fbe)))) (q (q (q (w 0x20ac4758bc10c5e 0x25bc41042418fbe 0x1d84285824102c6 0x20ac4758bc101be) (w 0x1932120c5490fbe 0x17ce2a4850b81be 0x5843d282cb0e21 0x9043fe85f302c6)) (q (w 0x1e92120c7df0ef6 0x30cc40642cb8f7e 0x212416587fd0c66 0x5043b0816310d6) (w 0x141c39788ab0e22 0xeec5a0895305ba 0x9044ce845b0a0e 0x2f040b484d90a92))) (q (q (w 0x37c3ef882b11d6 0x2e7c28542418c5e 0x142e07582c88597 0x1c422a4ccdf0799) (w 0x2b3446f83651166 0xb2c15e87a5066a 0x90406f8b9f0ef6 0x3bc0c180088597)) (q (w 0xadc54e8bad01da 0xd9438881550e5e 0x1fc43bd83350366 0x2dbc212838d0fd2) (w 0x1f043fa899d1686 0x60e09f824101be 0x4145a887630bc1 0x1f1c0c1424181be))))))) (q (q (q (q (q (q (w 0x90415f82bd0f4a 0xe7c46f41838596 0x2ce20c1c183133a 0x18bc06f8205005a) (w 0x1fc43008bcc840b 0x1b641f98a9908d6 0x148428d84f309f6 0x1f043fa814b13fa)) (q (w 0x1cba120c77b06ca 0x1c4425e8071114a 0x1dec19a89550482 0x1092165c1830fa6) (w 0x17ce06b880311be 0x163c38882710fd1 0x13ec0f884370d1e 0x12f417084f10a42))) (q (q (w 0xd8416e85f30e5e 0x52c19a8d0f13fa 0x60c3e987c10fea 0x26a0f8c2cb00ea) (w 0x7bc0ca8197013e 0x52c19a836104a6 0x7c42ba87c700ea 0xc0a04fc7a50306)) (q (w 0x15e41ae82c9041a 0x7c619a814b06c2 0x141c1d7825119fd 0x6cc04988c50fe2) (w 0xadc22680790356 0x5643bd89550e22 0x46c0f887df1846 0x3cc07582950fea)))) (q (q (q (w 0x1e619a88df00d6 0xadc159828d180d 0x1dec4008cd905c2 0x50c19a87c10fea) (w 0x9c655784f083e3 0xafc10c87df013e 0x1ac03c872f03e2 0x1f4c07588df003a)) (q (w 0x8ba03cc3550306 0x2da456b81ef0bc6 0xecc5b441f18b1e 0x6544cd858f03e2) (w 0xafc21280f311be 0x12f408941f180ea 0x21cc2c787df07a2 0x13cc06b872f00ea))) (q (q (w 0x33437883b5091a 0x60c3e980db11be 0x26604c81648227 0x2b02089c11303e1) (w 0x182c59c41f18c0e 0xb2651987f0845f 0x1fc441b863519f9 0x19cc0d581b30b7e)) (q (w 0xed424684f317be 0x2dcc15e87a5066e 0x1ff4089877b01e6 0x18d41d98cfc8597) (w 0x16fc3f88425906e 0x2f7c33981ab0366 0xeac1d982c88bc7 0x1e42f184f3091a))))) (q (q (q (q (w 0xcdc089877b0f8e 0xb437842c98ffa 0x4245ac85e08bc7 0x1e9415e82cb06b2) (w 0xd2440b42c98592 0x114c4a184f08597 0x1f4c06b83270e5e 0x17ce15e87a50306)) (q (w 0x1bc2326c2bd0f79 0xaf43548b7316b2 0x1d5c0eb87f08db3 0x1c4402c85e104c2) (w 0x1e42f988b30202 0x1f7c36c87a5013e 0x27e16481130ef6 0x17ce07884631361))) (q (q (w 0x178442183590201 0x1e4164809f0be6 0x8ba03cc6d90f4a 0x123c5ad84630bc6) (w 0x237c07d8218813f 0x9c4397421980f2 0x1c440b081550fbe 0x4fc3fe88cf04c2)) (q (w 0x204c53687f084e3 0x269430c83ab0192 0x1f1c13885091362 0x1f4c089877b00f2) (w 0x902164c7a50306 0x1c440aa872f097a 0x1dec138833506ca 0x1e940c187d300f2)))) (q (q (q (w 0xcd44aa42418226 0x1e407e821884e3 0x86612087df0592 0x41404f84f31265) (w 0x55c39782bd027e 0x8640b187df0c66 0x27e0c187d300f2 0xd6419384531105)) (q (w 0x8640b187df0c66 0x27c0c187d300f2 0x2f042198c40813f 0x121c286850f0a32) (w 0x3243f8424189e6 0x181c67883ab117e 0xa9c1b3867a8593 0x18cc2458c8f0c32))) (q (q (w 0xecc45f87f0864f 0x90416483270756 0x3ac46f80f501f6 0x44c09f877b013e) (w 0x55c39784bd057a 0x58c3ef81830fa6 0x146a04fc0790432 0x1cbc25e809f155e)) (q (w 0x8640b181570fbe 0x60c3e98079027e 0x23e45b98c4e80f3 0x27e09f81450e36) (w 0x9b2089c15f1169 0x13ec42e418384ee 0xed40388bdc8433 0x1c82136c48d0483)))))) (q (q (q (q (q (w 0x17641da897516ca 0x123c246800708c6 0x16a45f942778e72 0x1c82164c6e907b6) (w 0x19ac20343278196 0x14245db878686b3 0x2f440d0440789e6 0x2cfc1cc87af174a)) (q (w 0x304c32a45e18b12 0xd842d4822b0462 0x2cc442e83391482 0x178e36786e714ce) (w 0x199a36cc58f04ed 0xe04290460d8c1a 0x1b9e26082f50703 0xd8411582310acd))) (q (q (w 0xfdc32a42318476 0x2fd211dc4bf0a2e 0x1421743f789fa 0x1e141ac8793085f) (w 0x1e2a1acc7870ece 0x1d9c2bd8c7d15c6 0x159e09f86b4897f 0x10c35f82310d15)) (q (w 0x25645988ab1072a 0x1e3407580a50ace 0x1dfc3c284bb143e 0x242468d4043816a) (w 0x106c2ad85fb1226 0xadc45f82b50666 0x11ac3e88043175e 0x12ec3bf878d08da)))) (q (q (q (w 0x1592021c1b30f0a 0x114c2fe82b5158a 0x114468f40a58c02 0x15c4550816d0a62) (w 0x11ac02187d1071e 0x1e2c0d980a508da 0x12ec3c0878d1532 0x1e143b384070c66)) (q (w 0x10e3bf8793097e 0x10a118c3330d15 0x1e1c1ac83a31022 0x8c01481d88087) (w 0x19542fc877886b3 0x10e06e8042871f 0x27a203c42f0f0d 0x1e1c0a5814910ae))) (q (q (w 0x12ec28d80430392 0x1e143c380050f22 0xaec38d409f81ba 0x1ce415d442f828a) (w 0xaee20387930086 0x3ac4fb857917e1 0x163c4ca8277071a 0x18cc02187810f1a)) (q (w 0x256427984070f26 0x12ec29084150866 0x3743c280050f22 0x1e1c38d82bb0efe) (w 0x10543734277813e 0x1e4417a84990a42 0x1e0442b82bb800a 0x12f404f80430392))))) (q (q (q (q (w 0x1e1c06e878504ee 0x27c3c082ba897f 0x3743c28277097a 0x1b6402142778f0e) (w 0x13cc20387930c66 0x161452642bb813e 0x64c60b456584f6 0x7d415d8a9500d2)) (q (w 0x1dfc027827b0446 0x10c39c84bf04ee 0x27c27984070f26 0x1e1c39c842e809f) (w 0x13c20387930086 0x10e3c3804f166a 0x13e021850901c5 0x68c3c880730155))) (q (q (w 0x27e021804f02b2 0x1e141d189d11319 0x1dfc04f879301ba 0x2ae02181590e36) (w 0x2d4a0c9c97d0085 0x10c26e84cd0926 0x9de0c987910346 0x13fc11b8b570dfd)) (q (w 0xb8c179892b056e 0x9dc07589c10cb2 0x13742668b530822 0xcdc0218781095a) (w 0x64c3c881a30c72 0x27c3c980dd0f0a 0x404457832681bb 0x1d42928487076a)))) (q (q (q (w 0x10c06e844b181e 0x2ac0c987910346 0x7415740ab8efe 0x3763c680eb152a) (w 0xeac1d983d50f15 0x1e4447880dd091a 0x1d9c04f8793000a 0xa02002c77f0156)) (q (w 0x27e19b81b30af6 0x64c3c8886d01c5 0xd54443804f0f26 0x160218513000a) (w 0x19b417b84170f55 0x11541f987b71016 0x30447b84730bf2 0x1cfa021c4bd0a2e))) (q (q (w 0x9ec18a86291546 0x2ae42a89e6809f 0xfd428f820d1829 0x17ac51388950fee) (w 0xcf40a583610f7e 0x38e0d6886e81bb 0x120c9c0c10f6d 0x2b0c34241a38c9a)) (q (w 0x246c0024277967e 0xabe20c85608503 0x1215dc28516f9 0x173c3374327862a) (w 0x521d1c3370366 0x1f4a1eac56f0ac6 0x306446e43f3897a 0x104607983bc880f))))))))) (q (q (q (q (q (q (q (q (w 0xde2146c28d0f59 0x11b218ac315009e 0x284423944198976 0x6d4447823c885f) (w 0x11561a382350b86 0x170c0da8a0d0479 0x218a11ac347046a 0x8f6325850d1146)) (q (w 0x14f4236c3fb15e5 0x11ac45b8bf70cb6 0x33ac4a085f90186 0x214a25fc2850976) (w 0x14f4579456183f6 0x214c48c84730052 0xad41198b5c8ac7 0x1a119c2850902))) (q (q (w 0x8e22b3c6330a1a 0x18bc0ef423989aa 0x3340788b5083bf 0x160c1d98ad68adf) (w 0xebc28384308af3 0x173e17d86ee8863 0x14b22f5c27512c5 0x27022fcc52b093a)) (q (w 0x140c41746d98b7e 0x1bbe0cd88988dcf 0x1c6e25d84c10e45 0xf62015c02b07c9) (w 0x12b431143d98302 0x133400743d987b2 0x34c155462389ba 0xbbc3db40d38522)))) (q (q (q (w 0x1ce61778d0e8e43 0xa6c14f80ef1935 0x1cfe14280011376 0x23cc07581ab158d) (w 0xa3415b47619376 0x1c9a146c0010566 0x101a3b3c7cb1296 0x77c002477985de)) (q (w 0x417c839283bf 0x2d1a3bfc29b0727 0x30c1c9478189fa 0x117449f43938176) (w 0x1de619b87788f0b 0xe1a3c3c8e11601 0x332a311c6231896 0x307c3bd478b801e))) (q (q (w 0x543c5478d8ed2 0x6e616f81b88f17 0x1dfe142877f0569 0x1a5a0adc27902b5) (w 0xcb41184279866a 0x11042818be08463 0x149e4c1852d0a4e 0x123c8cca710c9)) (q (w 0x14345f043138626 0x12f458e86648f27 0x109c46947ab895a 0x109e319850f101a) (w 0x116c21380670f21 0x109e39a86450c66 0x1dec26084f3168d 0x181c0ee867a8f23))))) (q (q (q (q (w 0x26744ad80050f5b 0x123c0758b6d0f86 0x123dec45b0c66 0x181c317867b03ba) (w 0xcac40a86588f83 0x2a0c23d849f0cf6 0x46c28982fb0f86 0x123c07587c116da)) (q (w 0x1dec260863308b6 0xc444128b408f87 0x11ec24f867b069a 0x1f0c0028b251506) (w 0xd5439a87bd0f82 0x2db4213811b0a26 0x116c319848f01d6 0xd363be84270f22))) (q (q (w 0x19644b382ff0d0d 0x17ec30080a701de 0x1dd40da82b1056e 0x1aec3588a99068a) (w 0x88c36983db0412 0x256427984f709f6 0xba4326813f1266 0x1ddc3b586e1000a)) (q (w 0x29e25e83550e6a 0x18a42058c5706bd 0x144c39a8a511062 0x1dd46488ada85ff) (w 0xd7c06485bf19e2 0x191404a877311a6 0xd7e319873500ce 0x1dd457d820111a9)))) (q (q (q (w 0x14642fe853b135e 0x241c0c588f708e6 0xa1425e87350eee 0x2f841f8876f0182) (w 0x1dcc1af84f30a1a 0x140398067012a 0x1dec322814505fe 0xd343b78633014e)) (q (w 0x29e08d877d0e6a 0x139c269807317c1 0x16cc3c98a9a85ff 0xbfc33280730b6a) (w 0xbfe319831b0e6a 0x120432b828b0d6d 0x1c7c07589c90566 0xf5c41381b50756))) (q (q (w 0x168c2d887731922 0x88c10483550eee 0x1dd433d832b0e6a 0x192c33b85bf0192) (w 0x14dc156431b8c66 0x89c08f864c855b 0x1cd41568773033a 0x88c0028275062e)) (q (w 0x192c23084ab0e6a 0x1c6417f877b0636 0x47c0de8480823f 0x1184325867b0656) (w 0x2f0c096411f8c66 0xd544c2815710ae 0xc5c041822702f2 0x1cd411182750b6e)))))) (q (q (q (q (q (w 0x4b43098be0825b 0x2f8208fc719023e 0x2412096c4010846 0x6f633b85f10c6e) (w 0x4dc1bc848110ad 0x148428b8139027e 0x287436442ad86aa 0xab420988d5008a)) (q (w 0x209c1c881b7036a 0x5e42988a9d07ae 0x89c3b787731922 0x16dc04184e30d0a) (w 0x16fc2e88be107e2 0x82417f877b0eee 0x1dd42568275062e 0x1dec09681bc8107))) (q (q (w 0x2a6404184ad0c66 0x1cd4111827505fe 0x215c50a85668107 0x19ec1958355130a) (w 0x9d408f8083093e 0x18cc38c87350446 0x9fc03f847e8107 0x145c0a484330dfa)) (q (w 0x22c208fc4bb0a36 0x47c3b7412d81b2 0xbfc3bd8157025a 0x13cc287850d17c2) (w 0x1df405387190106 0x29e4ee80048107 0x1dc4225818f0ef9 0x20143bd40838106)))) (q (q (q (w 0x14ac2968c7709e6 0x58c041844b0692 0x47c0b18982823f 0x11ac0a48a84823f) (w 0x1dca0dac51b0a2e 0x62634685a30312 0x198c4388cbd0009 0x1dec31b862710d2)) (q (w 0x1dbc04188050ce2 0x1dc427e84ad0692 0x40213fc083023e 0x22a403880050706) (w 0x52438c86fd01b2 0x9fc28d813f028a 0x47c3b884fd0ede 0x126c42e427f8106))) (q (q (w 0x8541a581310f12 0x196428d85170476 0x12ec31c8bbf100a 0x1dd2098c4fd0fee) (w 0x16fc2ba8559031a 0x160c0c6423b8356 0x2c340c48608831b 0x12b425c8a730f56)) (q (w 0x6343ba85c1036a 0x6ac02080ed0476 0x16fc31b85f7102a 0x19c444a880b17be) (w 0x4c43bd83491402 0x1dac27e827f0fee 0x20c08f87710eee 0x6261d78b9c823f))))) (q (q (q (q (w 0x1e4a06ec4fd01b9 0x1cd403983c715d6 0xe7402941b58c66 0x2862c180a080a7) (w 0x26320ccc3370331 0x47c3b4423b8f1a 0x396072800484ff 0xab64c1897f17c1)) (q (w 0x2f8417fc4471139 0xc5e683850900e6 0xc6e2e986430cf1 0x250206bc0d70009) (w 0xa44002434b85de 0xd363158b128523 0x2dba15ec2bd0009 0x66c002435f81e6))) (q (q (w 0x6460c880048337 0x12152c2a50009 0xa9c00242a98552 0xc161828004854f) (w 0x12188c3110009 0xaac00240df81be 0xa8e15180048557 0x12074c29501d1)) (q (w 0x36c00240cd819a 0x39e073800481b7 0x121bcc6290009 0x18b400244138c5e) (w 0xafe15f80048847 0x120cac1950009 0xc2c002428f851e 0xc3618680048617)))) (q (q (q (w 0x120cbc1970009 0x67c002419d833a 0xb0e14a82c2833f 0x69a0d0c2950341) (w 0xa540d441a7852a 0xc8619080048353 0x12213c8790009 0x2514002447f92e6)) (q (w 0x127e4ce80048937 0x1228cc8d90009 0x266c002453b932e 0x7fe14a81fe8b63) (w 0x122daca050009 0x1d8c002416b82d6 0x184e40f80048bfb 0x12314c8310009))) (q (q (w 0x26dc00245df8bbe 0x18be58380048c5b 0x12321ca890009 0x2d04002464d944a) (w 0x2c605880048caf 0x12331c8690009 0x59c002468d93aa 0x17762ee800482cf)) (q (w 0x12364c7370009 0x5a40024737959a 0x1a8e351800482d3 0x123b1ca7b0009) (w 0x2d6400241db83b6 0x1e4656580048f13 0x123c9c2951659 0x1aa400247ab92e2))))))) (q (q (q (q (q (q (w 0x1ef65e580048d53 0x123e0cbe30009 0x99c00246698cd2 0x1f0e43a800484cf) (w 0x123e3c84d0009 0x262c002431d863a 0x202e57680049007 0x122ddc2950b75)) (q (w 0x3154002480d991a 0x1c163828004902f 0x12192c2950649 0x342c002436d86da) (w 0x5d60ba8004903f 0x1ad2410c9490009 0x16e400246b5852a 0xdce1b980048b73))) (q (q (w 0x1215cc2b90009 0x191c0024217842e 0x38607080048c8f 0x121d2c3a50009) (w 0xa542f0431f863e 0xefe1df80048bc3 0x1203cc0790009 0x8bc00241f183e2)) (q (w 0x209644c8004845f 0x12102c2050009 0x34c0024315862a 0x1bbe377800481a7) (w 0x12027c04f0009 0x2ac002482794a2 0x162b780048157 0x2ab2029c29500a5)))) (q (q (q (w 0x75214ac391113e 0x1aba1c8c8530726 0x15be004833f068a 0xaaa150c17b0541) (w 0x452185c28f0616 0x70434044a18942 0x12a42eb858719fe 0x122c30e8619091a)) (q (w 0x1aa20e0c3b30c6a 0x116c503458782c6 0x1e7c10d87f08baf 0xd242df81991382) (w 0x2a437a804d0862 0x3ac5dd860508f6 0x22b467c83af0fe6 0x116c2eb84930876))) (q (q (w 0x282420787f08153 0x20e4302839706e6 0xf0c3f9419988b6 0x1b9c1f741998332) (w 0x1cb40cc80a98152 0x2c8a054c0a9072e 0xe1a0ccc3b515be 0xfbe5dc80cf002e)) (q (w 0x2ee4067801707bd 0x8e441c86050332 0x2a422d8441072e 0x124c4d180148333) (w 0x3dc4b44239876a 0xf541f783851646 0x33c5dc819908b6 0x8e207bc0a9002e))))) (q (q (q (q (w 0x181423b838501e6 0x2ee4067801701ee 0x3de0cc80a908b6 0xe7c05480170709) (w 0x11ec30283d508f2 0x2a60cc845b01ee 0x140c00380ad0955 0x181c67c80a90032)) (q (w 0x66407b847b0c0a 0xbec4a040a988b6 0x3de31c8bce815b 0x132400c80f10925) (w 0xaa0ccc0a909aa 0xae23a83cd16b6 0x13421883490db1 0xac23e839f0dea))) (q (q (w 0x135c3f887f30eaa 0x175c22581990152 0x141c67888ad0926 0xf92026c45b075e) (w 0x33c422d802b103a 0x1341dd8017075e 0x112c0cc80a90a0e 0x196417d849e8057)) (q (w 0xe146718a0f0c72 0x3c5e08c39070e 0x664015801506d6 0x135c26484d509b2) (w 0xae22d80a9095a 0x13626584db12e9 0x2a615885ff09e9 0x26c41d58b671025)))) (q (q (q (w 0x2b4a0ccc509134a 0x7bc0ca86e3076a 0x1d4002827b0b1e 0x16dc2ed4239857a) (w 0x31d433c80150be2 0x10cc319871f0a1e 0x201c28e85bf0faa 0x2224279871b0ae2)) (q (w 0x12344508ad3027e 0x1941da8b73084e 0xd543a4800b01e6 0x8e43b787cb057a) (w 0x12441d5816c86d7 0xa4423185dd0c0a 0x179a1eac7cb01e2 0xba455085711a3a))) (q (q (w 0x3ac5e9880f08a2 0x55c082871b0e46 0x74354806b1112 0xdac0b383d50dc6) (w 0x14c42bb876f0366 0x1ea43e787cb0472 0x21a0b3c2bd06aa 0x57c1888225074a)) (q (w 0x208401c85b102ae 0x67c354806b0742 0x2a940b34039857a 0x217c0d982770f96) (w 0x7243a489af0f9a 0x8b41628a2e810f 0xb54103836918e6 0x1f342e988270f96)))))) (q (q (q (q (q (w 0x19c49b85b3012a 0x1d243e986451692 0x143c34d808707e2 0x1d24111884f0a1a) (w 0x19da043c7d50c66 0x256319864b0a1a 0xaa20afc0970f39 0x33c4647848d01fa)) (q (w 0xeac2af8ae0844b 0x181430a82a8845b 0x24644f985628473 0x53e0a78ab684ef) (w 0x1cf44ba8cc51415 0xac4100856e85ab 0x1522100c60108ae 0x217424b89f7071a))) (q (q (w 0x347410082cd1746 0x74228816d1542 0xb3629881b30afa 0x2962054c1b30151) (w 0xdae054832b184e 0xe960d880ef0569 0x14240c784011675 0x16bc2c4854a831f)) (q (w 0x1944cf43d58732 0xc0435d86e887df 0xbb41ae43018b56 0x2c041fe85a8881f) (w 0x1a72218c2ef0cb2 0x1dc46e84418462 0x148c2f640778186 0x90c4144457926e)))) (q (q (q (w 0x90e25d834b05de 0x11d619080d7054d 0xa9a23bc28f05b1 0x35c08444978522) (w 0x135606c8a028993 0x22c21485d90f05 0x136620084ec89af 0x1e2a029c58900a5)) (q (w 0x135c291c401087a 0x14e029808b08ba 0xf3c201841f0f15 0xe74315858d106a) (w 0x10a42ec845d0c3a 0x14e02984d70116 0x135c02985230c99 0xe1a029c08b08ba))) (q (q (w 0xf2e1e983cb00ca 0x1c9220fc1e10a41 0x133c20f8797015a 0x119c29b8065002a) (w 0x12b450180b509aa 0x112c38a84010866 0x16241e5843d089e 0x10a4045862b0b3e)) (q (w 0x2b61ce80530936 0xf3c27680750b75 0x2b41c383eb0716 0x16241e584010896) (w 0x126c26a87150b3e 0x18ac214808b00a6 0x176c4304053873a 0x2b657e854e8117))))) (q (q (q (q (w 0xbbc0158d0f0ee1 0x1fda1cec0830ed2 0x20441ce441f89fa 0x1df21cec02b0ee2) (w 0x1b72214c6331022 0x116c07980f10c26 0x11742148ad888bb 0xac3b8878517c2)) (q (w 0x104c22d80df167a 0x3ac5784429873a 0x12742fd877d1036 0x1e3454186591172) (w 0x5a432787690852 0xe7420989e501be 0x47c22d802b0ee2 0x10a606e8768873b))) (q (q (w 0x1dec0da8073194d 0x3743be41b5873a 0x1dac3bb80dc873b 0x1da4015877108bb) (w 0x6d60da877d023e 0xb74156813f0f7d 0x11743b888551a0e 0x126e13f88db0ef6)) (q (w 0x1df40468bb70ef5 0x1dbc24d80830ed2 0x317c1f444d5836a 0xf0c3be43e990ba) (w 0xf0e26a87710936 0x257224dc20b11b9 0xc241ae44d585ba 0x252c300846e8613)))) (q (q (q (w 0x14041ed446f8182 0x1b1c02244d789fe 0x29fc33786a70bee 0x13f441787708a47) (w 0x25d22afc3c309e6 0xb41e783d307fe 0x118430e860b0aa2 0xffe39a85890742)) (q (w 0xe241da80f30919 0x13cc39a846307fe 0x276c15543ff8786 0x2f8432584ab0246) (w 0x108c0cf80e10102 0x12041d083c309e6 0x1ac0758a0701aa 0x2db440d80f10dba))) (q (q (w 0xf0c27983350c66 0x157c3be80830ed2 0xa0c155408187fe 0x36c1ae82b305ba) (w 0x50c2078423033e 0x1b7419a80810e32 0x2db4041876901e2 0xffc40d80eb0c66)) (q (w 0xf0c279855f0efa 0x3860a585e28103 0x1202091c19f0555 0x1da020c8e30082) (w 0xbbc1a58285116e 0x13dc27d80e080ef 0x13ac634870481c3 0x144c04087350e32)))))))) (q (q (q (q (q (q (w 0x6d43b7845d0efa 0xeec09186dc8287 0x25d45f086c3191e 0x134c27383210c66) (w 0x35c21180810e6a 0x13dc547838e8247 0x48c3bd89591662 0x1ddc27984150a2a)) (q (w 0x20425685370ed6 0x1dbc0a1845d0efa 0x20425688cd036a 0x48e04084ad11ce) (w 0x159c24684e712e9 0x1ddc03b89cb0ef6 0x20425685370e6a 0x1dbc0a1845d0efa))) (q (q (w 0x23342798123036a 0xaaa091c081095a 0x48c13f4143922a 0x13742668be08247) (w 0x9fe09187710102 0x1b721a5c8bb0101 0xd2c3be85f30f5e 0x1dec09187711122)) (q (w 0xe8408b434b8f1a 0x10ec24980f10dba 0x132c0268be1022f 0x2244040873509b6) (w 0xd2a1c7c1230ee2 0x45a1a5c38f023e 0x1374266827f12ea 0x48c3b888910696)))) (q (q (q (w 0x2f82040c7350102 0x56426e84cd1306 0x1f0a08bc1590a4e 0x5ca091c8c30586) (w 0x143c30e8ca30886 0x2a6442087e714be 0xe7413fc5830766 0x1dac3bb811f0ed2)) (q (w 0x10a21a5c1170ee2 0x1dc43b58777023e 0x3845db438f822e 0x1dec070c4bb13d6) (w 0x1dcc3b587770f86 0x2041a58c910eea 0x6d43b781170ee2 0xe3c04187690efa))) (q (q (w 0x2d1445186dc8697 0xc3a1cec6330a1a 0x110c2d988810636 0x48c1ce8be10787) (w 0x316c3bd864500e6 0x20c31987690696 0x1dbc39a838f0efa 0x1dc40408773036a)) (q (w 0x1b1c2974083822e 0x13cc3bd86ad1a06 0x148428f84bb0972 0x1dbc524876b0eee) (w 0x2043b98531036a 0x1bac2e480448247 0xd2e35680458d8e 0x27f452481230d1e))))) (q (q (q (q (w 0x1dd464885310f72 0x1bf406e877d04fe 0x4fc0ab81550ed2 0x1dbc3b587770106) (w 0x1dc40408773036a 0x27f41a54083822e 0x148434784350f72 0x9fc3ba8c910a62)) (q (w 0x1dac3bb80dd0efa 0x2043b981b50ede 0x1a3c57d86da8247 0x1dac3bb8c910a42) (w 0x1dd429881b50ede 0x1df21a5c0810ee6 0x48c06e834b04fe 0x1da43b587770296))) (q (q (w 0x20c2568123823e 0xa52041c1170ee2 0x8540c341178186 0xa5668382ac830f) (w 0xab623886011295 0x124c584889b17c1 0x276c153434b9a0e 0x3ac07e80f5071f)) (q (w 0x264c16e83790696 0x4fc04187190f7e 0x47c3b48295067a 0x3d411d877a81eb) (w 0x20c38c81b50ede 0x272432c40f5823e 0x18cc041877b0f1a 0x14c40cc831701d6)))) (q (q (q (w 0x20bc3ba8c91095a 0x3d43be85091532 0x2060408773023e 0x6d43b784bd0245) (w 0x2043b880830e32 0x20e26d887e8103 0x1a9207ac2c10101 0xa145fc411f8082)) (q (w 0x314447141238002 0x159c08a4199868e 0x8ee25d8918836b 0xa561a388590681) (w 0x1cba160c2c11115 0x196218bc71b07e6 0x13a21a0c4ad05f6 0xab21a3c3dd07ce))) (q (q (w 0x224c08e42ad8182 0x17f4309802b070a 0xaf43d5805306da 0x47622d849f02ea) (w 0xc4c18284a10d19 0x104c0ba8657070a 0x37c15e849f02d2 0x1f1c19384ec82eb)) (q (w 0x12c5ad8b23093a 0x2c64082870f02c6 0x101406f82bd01e6 0x1f82025c169093e) (w 0xd2e279880715d2 0x169428084ff1059 0x201c4e080a906db 0xeac3f08349177e)))))) (q (q (q (q (q (w 0x2e441a582250cf6 0x1f6c06d80010102 0x8a403c80370fae 0xd9c03c84c50f6a) (w 0x7c411c83270502 0x1f2400680370546 0x36c15e81091622 0xc9c4c680788453)) (q (w 0x42458882a305ba 0xdb211cc0db057a 0x201c4e081b3035a 0x1f5c3ed8bd3177e) (w 0x426280810692 0xde4193838e8697 0x8e40ca834b00f2 0x3ac0848b110692))) (q (q (w 0x1f2406d82bd020a 0x121c28685488473 0x66e0cd800d0446 0x7c4140836700d9) (w 0x8e43f0819b0546 0x414084800d0452 0x202006c0db057a 0xe4006406d83de)) (q (w 0x161c08e806b01b6 0x296c00b86f4801b 0x11fc28481a30bb6 0x42615e81630f12) (w 0x424379886d1665 0x58c10d878900f2 0xc9c1534109857a 0x1e2437b419b86f2)))) (q (q (q (w 0x7be0068109057a 0x129411188b90fc1 0xb741888305022a 0x19ac44242298e9a) (w 0x131411487c708c6 0x7bc1aa888d1622 0x1a340cd80790f92 0x1bdc06682911126)) (q (w 0x4740068109057a 0xaf404581a48473 0x7e40da408b9042 0x108c11c87e10116) (w 0x2c442628229054e 0x224c1aa81ef111a 0x66c03c868d0f92 0x42437b80cd0522))) (q (q (w 0x3615e800d023a 0xed4079886d0919 0xf8462b86628117 0x1e41da848d1142) (w 0x2234079866b0116 0x102c41d408b86aa 0x2ba2084c3270c52 0x4c0f7c28106ce)) (q (w 0x4c4a782a68027 0x1e2c0848079098a 0x143c305862108a6 0xaf424688a10922) (w 0x1f842b386331622 0x1f2400880f30116 0x22e1bc81088027 0x47400683b50025))))) (q (q (w 0x42613d80808027 0x2dca08ec1970101 0x4e00682bd0026 0x2dca0cbc8070e61) (w 0x3400982bd02c6 0xaf41028174801b 0x81640886f28027 0x148428d84351501)) (q (w 0x8a635884c1029e 0x8e615c81570345 0x9fc00bc0170ea9 0x95c11441a38346) (w 0x1b54394870d05d2 0x8a638d8a3b0c9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,15089819494550180372486),(2,101166412357684),(3,135254830178454),(4,1823994134176776196),(6,12952797236),(7,119860593524869),(9,959372832697008180),(10,119860593524871),(11,1884323),(12,119860593524883),(13,702641815212294172),(21,1843413),(23,108314244595845),(25,139649050722388),(28,1031430427473125428),(32,4161183751),(33,314468810091798112895806906397),(34,118479379370171226600882222),(37,117110941474868),(38,1139534415615549602),(39,9334921797192064974900),(41,1876181),(43,747680011046158471),(48,127556637565063),(51,9408979023550479835298),(54,8560118009300698333224),(57,17114833103),(59,2535563673971511876705613370531880),(60,16912449588),(62,779210707002597512),(64,1376296),(65,139103322087612),(67,7822288776547388784681),(68,515044718053547153251739172996),(69,1148557006959288372),(70,140204712960220),(71,4422080338314117699579800034803847),(73,62871743399174749788635270),(74,17114710235),(75,15504023777),(76,8265082702908995412124),(77,1135033565236396137),(79,999868943177359401),(80,140203236532400),(82,9076797940563893182502),(83,9002857885867223064628),(84,468430990793490473),(85,9335043396581497045044),(86,70126147029229946415054908),(87,8523259926),(88,58337607600927875240460340),(89,519996479059265932686594834564),(94,454892702778236933),(98,1918587497101152796676),(99,3099179117818564100100),(100,140204511650014),(102,10000425012),(104,117111746961555),(105,9002970478055991173172),(107,10537312308),(109,10000310324),(110,572015433302425665),(111,14295408692),(112,2535563675180659097788122118242369),(113,468401852191678500),(114,117108525670452),(115,117107988668468),(116,7822122130718134927413),(122,12953526312),(123,314474552710721136029979852844),(124,1573027),(132,12953460776),(133,127558852812933),(134,4501284810151336230941),(135,562985691710398481),(136,9039904516195933970589),(137,106115221340305),(139,55531041890309),(140,122608030015634),(142,125905154768936),(143,2068969206397961819525047444979716),(144,1139534414541717664),(145,247607655189311302961283088390),(146,50583239294995),(148,50583239565331),(150,14295867549),(151,4501275802401721557015),(152,4686036002956273950786),(156,53332488618047),(158,140202833731774),(161,604171565252566992884712636468),(166,292766964349378577),(167,563003284902879249),(173,7121289990348245016721),(175,1040455221866430528),(179,68916594006784570280280116),(180,14765695028),(181,990909029164490804),(182,56631627399206),(183,140203303493808),(184,16980418723),(185,1044962121237528743),(186,959372832495665204),(187,563017027993190445),(193,102266460979345),(195,468429891147636781),(196,13893140615),(198,15973802150),(199,140202833715393),(200,95119098552372),(201,46733271146525),(202,92919806599220),(203,1144000075648450588),(204,69827176079407),(205,9334921797192131969076),(206,125905692565556),(207,125905155432500),(208,774711505958502453),(209,1148524019127156788),(210,1026915284316102788),(211,1026913085091250229),(212,1026915284114505781),(218,1148520170031112342),(220,17614339910880350967769306588158156806),(222,631423777755100332456842076252),(224,140203236507855),(225,126455515512999),(226,126455112851590),(227,126455515504774),(229,4058770141607484596265),(235,56628070391816),(237,1008923427472744500),(238,12818227222),(239,7859159753295217606708),(240,85771571437601),(241,981897982155816976),(247,631424986975937237429876170804),(248,1130504672546816052),(249,307041168638452088749129302044),(251,139101174259764),(253,14647097636781151133702),(254,15504023715),(255,1135011021691519029),(256,17614380569794185001388756693380546564),(257,123709756711072),(258,9371603588666186768481),(259,102266259734690),(263,1139532216055480416),(267,117111142899764),(268,2150175607070007400802309141545004),(269,16980385985),(271,125355601207437),(273,1148539963723579554),(274,8191246171624019492916),(276,313095005273564149340606801012915817488416),(278,999860147084386366),(279,950360687451996212),(280,1751958533525987372),(281,2150190453584585937943940529537028),(282,69825900986415),(284,140200685838388),(285,563009333559468052),(286,77077138554222772764254340),(288,896305396825899153),(289,70126146709437536547643445),(293,1148541614132084886),(296,16040190086),(300,262468981064588178354757353476),(305,14610042008051426590736),(306,32038895664264827462058000),(307,8449478073406662443060),(310,999888188255420561),(311,170161456337575601869779096912309474443270),(312,4362412049),(315,4612100396325907300372),(316,68723839246368),(319,17114652840),(324,2150098844208105591415719610859524),(326,3910988990995329368068),(327,12550823988),(328,12013690932),(329,12953395363),(330,14905541237436584550453),(336,270245117720600596),(337,846777896022474804),(338,9002857885867223318580),(339,9002857885867223187508),(340,9002839868169239298100),(341,9002857882567748780084),(342,3394583752918641844253),(343,4058752127208774164559),(349,35737684910100),(350,12953526324),(351,12416524340),(352,1044941227764777096),(353,105565532782645),(356,8275532635339926829490472726577196),(357,8523595798),(358,32901151632706855266162018442960977961),(362,8560271147083070767168),(363,860284847150874779),(364,7121289991448763343008),(365,1148553159809392795),(383,139103322226893),(384,307042075775552169938994429980),(385,307041168527758110209454997532),(386,106115557187636),(387,869298643609600157),(388,35738289020960),(389,9002853371271070253108),(390,139100906020916),(391,1139514621251829917),(392,106115557072948),(393,106115556941876),(394,9334921797191058325556),(395,1135023664799686749),(397,9408965512754483560623),(398,6789185535631103860788),(399,9335083923479846879284),(400,139100905775156),(401,463926291520200745),(402,7084410015748688412725),(403,139101174472756),(404,1108012517295775942),(408,572025876515348512),(416,995364245313331229),(419,1008927826794635420),(422,8523427206229543993549),(428,468412297619251205),(431,15503892615),(434,436884902143926289),(436,56629010014249),(437,9408839333890665005097),(439,436895897461628957),(441,990909030104334388),(444,16980549684),(445,80273342496835),(446,32040223973969267557703684),(447,3689691127350883926025),(448,2535541388632694783153534759567392),(449,10134478901),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(456,2535563675179994834833291270717448),(457,309517049491786097645614063637),(458,1459221259950268420),(465,572017632728326185),(466,3355779079),(467,75566055071188231870718099),(468,1026937276964839556),(470,179225630400518),(472,135255434215631),(477,14899863687),(478,127007687098503),(479,1071986469190279220),(481,77078356178969067452121245),(482,77078356160953570572337314),(483,77078356160941475810156706),(484,572010483352412177),(485,8560226106686737367172),(490,134155788370125),(491,60480052568102),(492,64379912048927321551708201),(493,15053020595190753755202),(495,923326993851793540),(496,139653010940109),(497,110621361574201334557949990),(498,932334193106534532),(500,20771337580030681127386425495774412844),(501,986377388634980484),(502,68725584339004),(503,10738630791),(506,53332622811168),(507,572013784034951209),(508,1044962118217040006),(515,292768064666509353),(520,15503868039),(521,16443416628),(524,563003285440184340),(527,8523620411),(529,16443547700),(530,130857387212950),(531,106113409286196),(535,110016271425549869557055508),(536,110016861820443816769265708),(544,262473513872351464558688509956),(552,463926289976598566),(554,572014334193319983),(555,631425893670504636228209975458),(556,1824007332746125330),(559,12396648917279309037584),(562,74357940935342691024519315),(566,490947339595644932),(567,9335083872345307652125),(570,9335151480773127938100),(571,58337607600938321272111156),(572,120960574849172),(576,4161183766),(582,14899789974),(585,15101190294),(587,9002857885865209913396),(588,68725852823612),(589,32988906004525),(591,14295793716),(592,121508518396059),(593,9372053998111913722006),(595,1148555359436914878),(596,1148545463832297679),(599,31435797989182994966487072),(601,572010485097168925),(602,8523125425466923597956),(607,563003285440004149),(611,1148555360443310255),(612,828750302903599156),(618,103914653884478),(619,15053115179580162408514),(620,9298167940976811319452),(632,436900846606229533),(634,468430992672604201),(642,140203236532443),(645,10133938235),(648,32040223973970916959363076),(652,1139514621251829812),(657,2576138398512776533970430170873900),(666,15436906723),(668,4501496501875354517541),(669,1022420481855488052),(671,7822284264151601283133),(672,9335160520960953245874),(673,69825498578961),(674,69823350874141),(675,1008885487811174433),(676,981893583572369541),(679,1062977070777794724),(681,15101313217),(682,2576128482901506729126833940480006),(688,14647097636781151256582),(690,1148544912532709545),(691,17114554518),(693,631425288912419899384035377314),(694,1071984270166769830),(695,32038969473756369778688004),(696,60480052568105),(700,15503851653),(703,1139537164662710374),(704,14905446628855168466976),(712,563017030409134125),(717,1139514613868953628),(718,8302030241949530955840),(719,134154714497157),(720,69827176546369),(728,1022418281489924148),(730,1139527817807241268),(732,959370087072415796),(734,1135037413527748780),(738,127008961978465),(739,74356686214407777879343145),(743,572025879400980509),(746,1335422),(747,17114505423),(749,140200686117036),(751,77078356160925530475216948),(752,9371981943267929989173),(757,127557107720365),(761,17114603667),(764,123709756670112),(769,68726725247027),(772,314470321470415540720478142508),(774,9335178530961013309619),(777,117112082309172),(785,68010231742054406217244806),(790,76473671809121789301555252),(791,101165808263220),(797,1026944424730042468),(799,572010484694515741),(801,9408978994413287260212),(803,959370087072161844),(804,990895282651799685),(808,1148557009711014095),(818,139104060407996),(820,1031430429486587956),(830,140203706269886),(831,13825794191),(833,1751936540138848260),(834,15369609392),(835,1787965337157812228),(836,869298094524981415),(837,1751958533056086060),(838,10335969332),(841,3350793),(842,8560316187478465282246),(843,562985691710398496),(844,69822545518633),(847,119686054439279543999332385),(848,2028404386586195586886435954900998),(849,66498779337645338905329716),(851,1769972931565568044),(852,106113610588212),(853,1783483730447679532),(855,1819512527466643500),(856,1842030525603495980),(857,436884902009708561),(858,864779099452899381),(859,262462633392378466706752110620),(860,127558449938628),(862,105561505751093),(864,3252549),(865,16510402707),(868,990898031430942772),(869,3318087),(871,14942340130748496445506),(872,3318097),(873,14610298737421724516418),(874,16912310364),(875,80273342496875),(879,1026900988382969956),(880,68725181423645),(881,954843394345042004),(886,864771401797632064),(887,869298093786439732),(888,1134987379439861884),(889,1143994578694602878),(890,1035908187637710950),(891,1008886589873487968),(893,657604719426961424),(895,4095636594410358423596),(897,1040453570586132612),(898,9408979014205905846324),(907,60480052314153),(909,954848891298914397),(911,140202431004822),(912,68723839246356),(918,15503990980),(921,139103590383803),(923,14295277620),(924,68725986828341),(925,4094124070),(927,314468809648945633144055562258),(928,32038969428721474224758790),(929,123709353992352),(930,15503990919),(931,1139538264174731440),(933,114905475432480),(935,140203236507798),(936,68723839246372),(937,15101313169),(939,1892499),(940,59380540940324),(941,1144000075715321916),(942,1134992872366907445),(943,139101979811997),(944,70126220933318523396562997),(945,1139536614906896436),(946,563000536660934676),(947,68916593840137637621833778),(950,2150098844208105591415721020260358),(956,572025876515299369),(959,309517048311104395588531273732),(960,69825498677277),(962,1098998719897116820),(963,37782916828106973918961700),(964,101165808377908),(967,127007553274052),(968,7859209280796557885492),(969,954848892909838389),(970,68726255427661),(977,127558852673681),(982,9408947497805277470742),(983,15369773189),(984,139103590686896),(985,524944913231458390017005650052),(987,4026966036),(989,70126220825214540153864254),(990,1112492474402644020),(991,69823350931488),(992,9408979010356273111092),(1000,468396903785209861),(1006,468400752277233669),(1015,292763115857453076),(1019,8523595835),(1021,7822356348138817650820),(1023,4362567712),(1024,4362567709),(1025,1139511871801630772),(1026,69827377741886),(1027,8523849822),(1028,563009333223923780),(1029,1139527816062410804),(1030,9335079424828760195124),(1031,468430990793293846),(1032,8523849825),(1033,140203706269907),(1034,8254898198),(1035,1044961022799028276),(1036,1144037465621504206),(1037,140202632429718),(1039,485316626136606957356293267508),(1040,869298093182582836),(1041,139104798736604),(1042,869298093182459956),(1044,563003285440069692),(1047,15101313244),(1049,1139544861513105604),(1051,15503868054),(1054,69825297096763),(1055,69827176415297),(1056,17114554566),(1058,1035953273654026336),(1059,127558449938568),(1061,8781663611061588770958),(1064,15101296800),(1065,3557064724),(1067,101709120962600),(1068,69827377405997),(1069,1143996227424780340),(1071,1035944473802907732),(1073,109412279795844),(1075,1144000075715813441),(1078,14966317181),(1083,127557107761288),(1085,53332622835729),(1086,68723033743380),(1088,139101979771037),(1094,88521222914112),(1095,57181517258799),(1096,15369773191),(1097,123155436830816),(1098,69825498669118),(1099,1139541563179573456),(1104,16845947030),(1107,995412629462950021),(1111,87971467542661),(1112,117111746961556),(1113,87970997764241),(1115,563000534513369133),(1116,69827377725500),(1118,135255031505046),(1119,56629546786838),(1120,101164196749333),(1121,101165808459909),(1123,127557107744904),(1124,127557644689544),(1125,414377898989232148),(1126,53332622934081),(1128,3837197511650619736100),(1131,9335047902374241239068),(1133,69827377741889),(1134,4026966052),(1137,4161183782),(1138,68010268689585749164818589),(1140,95668787273862),(1142,137997232881726),(1143,3837377660034230853670),(1145,69823350874150),(1149,869299193499615293),(1150,130857454665901),(1151,9298230997419579539660),(1152,1148555905367113890),(1153,114905475416096),(1155,414377898519330836),(1156,563017029805154349),(1157,69825498677280),(1158,138001393885276),(1159,563000534513254429),(1160,14899331207),(1161,563017029335531597),(1163,495453140528119846),(1166,68725651431484),(1167,563000536661000252),(1168,12886466733),(1169,1139538264443338916),(1170,1071986469257322701),(1171,382843355278901268),(1172,46732801286149),(1175,69825297104947),(1177,436900846605959197),(1178,122602056810528),(1179,1148557009711120574),(1180,3557081110),(1181,35738289086493),(1182,135254023856151),(1187,76774648804329548205760565),(1189,382841706011574301),(1190,4362510374),(1192,135254830129302),(1194,35738288988177),(1195,7084252354570109820981),(1196,563003285440143392),(1197,134154714382484),(1199,563017029335293981),(1200,257522661627212913174414745632),(1202,617050326306177060),(1203,562996688168656916),(1204,123708347285640),(1210,119860459266210),(1211,262473817100029646078455365636),(1212,127558449922184),(1213,101166278246535),(1216,76473782561597090781634601),(1217,15101190304),(1218,9408708773486836072605),(1219,123709756276893),(1220,101165808402565),(1222,572025877857533981),(1223,8486511185232728072233),(1228,68723839320093),(1235,1144038561307148390),(1236,15504023718),(1238,16980385949),(1239,1148544912331382946),(1242,9408947493955041632418),(1244,1148547662855143593),(1245,69823350874134),(1248,69827377872958),(1249,9408947485158747242658),(1250,9298194926832661831741),(1251,1148555360443547711),(1253,10133970997),(1254,9408979023552426016954),(1257,15101296847),(1259,8389140509),(1260,4362510365),(1263,4612172464368527310884),(1268,562979093835259945),(1269,563007134804648013),(1270,53332488708128),(1271,563007134804353069),(1272,140204511649982),(1274,17114603680),(1275,53332421550148),(1276,572010485097603104),(1277,140204712902846),(1278,53332421550112),(1279,468430992873930793),(1280,8523726945),(1284,16980287693),(1285,981897982156210240),(1286,8523227183),(1289,110016861721360227189096492),(1290,10133946421),(1291,16912310332),(1292,9408974452874400833575),(1295,68725651284027),(1296,1148555359906676926),(1297,572024227247915055),(1300,414377899123326996),(1302,15503966418),(1304,58830852235300),(1308,68725181653069),(1309,68725651152941),(1310,8560316187477793742984),(1312,3837386693622905561120),(1313,9408974506756511072358),(1315,14905446628855839596585),(1316,3837386691975785865248),(1317,12818202662),(1318,1148545463832150192),(1321,17046528094),(1324,495453140528185385),(1325,140203236507838),(1326,15973802213),(1327,17114652898),(1328,468430992873545735),(1329,126459138875433),(1330,108312969494662),(1332,1035953268285317136),(1333,55528894308372),(1335,1026940575633997924),(1336,1139540462862344349),(1338,4362469408),(1339,1148545463832068262),(1345,623995532539951397781544075412),(1347,1148557009576493229),(1349,15101296785),(1350,1139536612759666850),(1353,121504558489632),(1355,477438192128532521),(1357,9408947485158948569250),(1360,56631627472937),(1362,56631627259945),(1363,15503966421),(1364,127558852673672),(1365,15503851656),(1366,454892702778163205),(1372,563003286044024861),(1373,76775497453693314849685697),(1374,1148544911525945506),(1383,1044949476517675141),(1384,15503966358),(1385,8560316187477793636484),(1386,74357498236005667501834374),(1388,135254024773782),(1390,468430989316923428),(1393,17114652901),(1395,66498484090639526938181777),(1397,140204712829133),(1399,1148557009576632508),(1402,17114603665),(1403,56629211316271),(1407,8560329705973257404550),(1408,563017030878896181),(1410,1148555359906750654),(1414,139105000005852),(1416,106113677393948),(1419,139648111247486),(1420,101165808386183),(1423,127008492921030),(1425,135254226026646),(1427,8781713125361339580448),(1435,123709823385745),(1438,1098995421161300116),(1444,140204712976574),(1445,1013431976714281105),(1446,120960574529669),(1450,1841981044291584004),(1453,14899290247),(1457,56629211340841),(1461,67076786634805),(1462,135254830104711),(1463,15503892630),(1465,12349341831),(1466,6510092336),(1467,15101190279),(1468,572025878662881333),(1469,1819512527936544812),(1471,10133946418),(1472,16980287645),(1473,69823350931504),(1474,140204712960188),(1475,1130538761300000918),(1477,77078097870495645380886678),(1479,572010483352510493),(1484,2150158272886700134584118252052486),(1485,436884902144081949),(1489,3837386693624248025165),(1491,81073589989720068),(1492,1008926177124515936),(1493,139104194724045),(1494,14905446628854698606621),(1496,69825901010991),(1497,454892702778335252),(1498,123709823754433),(1500,14765695109),(1502,101165808377992),(1503,69827377856604),(1504,1135026966690889852),(1505,9999654948),(1506,1035947774888738918),(1514,69825900912662),(1515,7121168344774156394517),(1516,95668787273879),(1519,69825297104934),(1523,122604069830694),(1525,127557309087889),(1526,563009333223759925),(1527,2878011867357325082628),(1529,68726725238869),(1531,563000534983155748),(1533,14905446628856040955950),(1534,454896551270432809),(1536,4161232934),(1538,3837377684775725506565),(1539,262463237744544753136515039236),(1541,69825901010985),(1544,29140413980717),(1545,554003234286264358),(1548,2398355985748044619813),(1549,1139548161256030396),(1552,53332622876701),(1554,12684107805),(1559,123705863176220),(1560,108864805871752),(1562,9335047910077265846336),(1564,981897982155915292),(1566,123705862881296),(1567,9371648620262064889941),(1570,1062963875161702575),(1573,1013431426018943123),(1574,114362498449553),(1579,8265145769249046364316),(1581,4612140935321771057205),(1582,126455716831366),(1583,2535563671855448907461402672087084),(1584,32947139744644019507281964),(1585,20771337597365468528672608820727742493),(1588,46733606690845),(1589,307041168638452088749129244700),(1590,307041168638461097597651427356),(1591,139103590703292),(1592,68912756696696125531791401),(1593,486445391383273513),(1594,9408947491206262562978),(1596,1139548160047816861),(1599,127556302217379),(1601,1076487319165960318),(1602,79792683055667943508590596),(1604,9335151509363181977757),(1605,2150098845719558045365482201071620),(1608,126459139391593),(1609,1144040760464621673),(1610,97315302416444),(1611,1144040764491153513),(1614,12684009508),(1615,77078356097894921062064160),(1623,14905446626656480772125),(1625,35738289045533),(1626,55529364168745),(1628,56628405936150),(1631,887268507200053349),(1633,17047216301),(1634,127557241979016),(1639,571992889958408224),(1640,35737282355232),(1642,864776896872185889),(1643,495453140527947798),(1645,896276805966422054),(1646,1035953271506542656),(1647,14631444613),(1648,571992890830880815),(1649,140202833756358),(1650,138553833906273),(1652,140201759916165),(1653,563017030140862524),(1657,1013431426018992285),(1658,292763115253374996),(1659,139103322226907),(1663,1071983719806976166),(1664,135255165747398),(1665,140204713033950),(1667,16980386011),(1668,9076797972452616487044),(1672,12684369985),(1677,94294533977181262300711623239246915224621961246457860),(1678,2109625644049427104852917405163524),(1679,772460822341068900767429617575910729520193178523731804164),(1682,1892515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e441081f103dd 0x5c11481b303aa 0x20415e800104fe 0x68c09f82390c66) (w 0x1c402c81a301fe 0x1c4a0f7c0650026 0x318c39841f19022 0x27f42908157086a)) (q (w 0x1f543c484bb12b2 0x20440a487f90de6 0x97412b82bd0002 0x1c400981ef03e2) (w 0x34040806b00ca 0x1d5c40887f283df 0x45434641f1840a 0x208441b83050dea))) (q (q (w 0x3ec07f8567045e 0x1940f882390346 0x208207dc2bd00d6 0x3ea07fc0d70626) (w 0x2040ec817903ae 0x3ee00681ef00b2 0x1d5c1d9838b15a9 0xa4415441158c6a)) (q (w 0x1bd421181a3819a 0x1ac03281151922 0x2042bd8575057a 0xc140da8c9283df) (w 0x19a4153813f1216 0x334148868d0f12 0x1bd425d842301e2 0x4c08a885f1922)))) (q (q (q (w 0x15ec2ba82bd00ca 0x3ec0f7802d0102 0xc443774013801a 0x89453283cc805b) (w 0x269a07dc0f301e2 0x3ea08ac7cd0262 0x203c1d585210866 0x454d81150366)) (q (w 0x4fc29a801701d6 0xe464886d50d52 0x1cdc38d808101b6 0x3ee016864f084e) (w 0xb3416e88b90fd5 0x45424487bd02ce 0x714000822301f6 0x1b5429a801701e6))) (q (q (w 0x109c38d802d0c9e 0x20406d87370072 0x24d415e800d0026 0x1cdc354871b027e) (w 0xb60068013084e 0x1c6c0a289030799 0x5d400d8387070a 0x4c2138017005a)) (q (w 0x6e07980f1001a 0x16c2016cd250969 0xecc31a8ad507f2 0x6c01680db0b06) (w 0x4c15e80f101e6 0x9fc1d884a28037 0x18d41d988370c3a 0x24d424640398a26))))) (q (q (q (q (w 0x1c6c01c801710c6 0x78406d80df019a 0x109c00d8113020a 0x4e009800d057a) (w 0xaf406682910335 0x37c02581de8037 0xaf418a4039857a 0x1d643f9404b83ee)) (q (w 0x19842d1890b0fd6 0x209405381790c36 0x93c488818d1a12 0xd4c40c8689049a) (w 0x203431684ad068e 0x13c54680ab06e2 0xe40ab801b06f2 0x12c09f8513064e))) (q (q (w 0x1e400682bd03ee 0x18cc2ef401b8026 0x4c03c81f70036 0x218c5694013857a) (w 0xa4c1608267032a 0xaf400280750b1e 0x4c006851303b6 0x3fc23b8668800b)) (q (w 0x125a006c2bd02ae 0x940e84013819a 0x10340ad80848037 0x1b240938031043e) (w 0x3416c80b103f2 0x360ab8821057a 0x78439281410e11 0xe603180808063)))) (q (q (q (w 0x202025c4dd1769 0x21f43ef404f83d6 0x216075893880c7 0x30c2016c7570059) (w 0x17c2053c385070e 0x185c06440ab8802 0x2ea4058c50f0952 0x26e42b285850806)) (q (w 0x172c04a874d157a 0x12545ec857281f7 0x324409834f0c2e 0x172c28783b914b6) (w 0x26bc5d440ff8c62 0x172c07d809501fe 0xecc68040fb8e9a 0x1e1a07fc63114be))) (q (q (w 0x9d411341138302 0x168420e86fe822b 0x56e2fd892f0283 0x151a063c025018d) (w 0x52c37b41678296 0x112c2c4889682eb 0x29e03a80a68337 0x306a0dac58315fd)) (q (w 0x237424888a105ba 0x31cc49c85a301d6 0xe2c0da8bc50366 0xfac1f28389070e) (w 0x20436f818107be 0x1c413886fa838b 0x2041c3838512d2 0x76e0e280050dda)))))) (q (q (q (q (q (w 0x346a0efc44f1899 0x80468e8ba30792 0x30142b884f51542 0x1b8c0ed86f708a2) (w 0x714002849f0dda 0x15ec0d9837b0dae 0xe140ef86fb0102 0x6d45e286df0a62)) (q (w 0xfac1f2838b070e 0x189441941b587be 0x76e6928016838b 0x161463f41eb870a) (w 0x7be040801701f2 0x6d20f8c1fd002d 0x1bc40e281db014e 0x202053c38b03d6))) (q (q (w 0x104c06941b58b1e 0x7165eb800481a7 0xd320b8c1711519 0x33cc31141f787ba) (w 0x70628781c083fb 0x1c12100c37908e9 0x164c630420580a6 0x8960f5881e843f)) (q (w 0xc02113c0c31559 0x18e45114229842a 0x8e6000856e845f 0x202126c86d014d) (w 0x644040424f84e6 0x95e2c580808323 0x20212ec5850101 0x9a4040426784fa)))) (q (q (q (w 0x1be037808084d3 0x20203ac0750101 0x654040406980d2 0x6ee0dd8080832b) (w 0x2020dfc1bf0101 0x79c0404273857e 0x7960f2808083cf 0x2020f6c1ed0101)) (q (w 0x7240e1408183d2 0x7a60e488e88387 0x6820d2c1c90349 0x7240d341a18392) (w 0x7260e482c2834f 0x68213ac4b113d9 0x6862a8854b0442 0x240a110c0f51309))) (q (q (w 0x2ea40ba83cb044a 0xf7c1c381eb0d72 0x1bb42c483e507d6 0x146a0bac0a7000a) (w 0x12ec37d84f30292 0x1ae45d481df1a12 0xf7c1c380a703d6 0x18142c483e507d6)) (q (w 0x5d40d0862b0dc6 0x5d62c481eb0716 0x5d40d0c075079d 0x5d61c381eb0b12) (w 0x7ac112c1b50341 0x14c3cc427b870e 0x424110427d8f3a 0x7bc1c382248443))))) (q (q (q (q (w 0xec440c41ef83d6 0x11e45538a5f0c6a 0x2ecc55280b50dea 0x7ac029802b0dbe) (w 0x89614281ef0716 0x1407c838908f9 0x7ac11280df0826 0x1407c827a844b)) (q (w 0x9c40ef81e284f7 0xfac1ef838703d6 0x1437680f907ca 0x7c40ba40f984f6) (w 0x1cb400b41758dbe 0x1424379401783d6 0x2f5437a41df849a 0x18cc31a80eb0de6))) (q (q (w 0xe1c0ef8d09091a 0xf411c4017802e 0xe4c3bf88e303c7 0x277c5fb82150722) (w 0x12ec48380c30176 0x15f40c080170dee 0x1b8c05386d702ea 0x5e0f780f9044a)) (q (w 0xadc145823702b5 0x12641c040a78566 0x146c07cc521082a 0x16842c880a682b7) (w 0x2aa2053c639066e 0x104c15541758896 0x15cc0f4825c83d7 0x3242e586170ad2)))) (q (q (q (w 0x496092800883d3 0x7be1278269040d 0x7c603a81b507a1 0x2ea2067c0cf002d) (w 0x85c37b42259082 0x229c5a642178e6e 0x22c43c28ba8846f 0x8f2126c41301ca)) (q (w 0x175c11b884109a2 0x15f417783d8847b 0x2ea4287848c849f 0x9ee2b3874d12ea) (w 0x16fc2ff8a4b1441 0x9fe0d98a5909ea 0xa061db81bf0ad9 0xf4c33f84090139))) (q (q (w 0xf740da826703da 0x41c04ec165088a 0x9ea149c07504f6 0xd3c0e385eb01e6) (w 0x71a13dc0fb0bb6 0x14345d48877076a 0x19c10e81ff0446 0x7b4036827b06e2)) (q (w 0x1d3403a81b502de 0x42407d8633000a 0x13641e641c781ea 0x2ea4504839706e6) (w 0x7fe2eb845b1082 0x2a0c1d9853508c9 0x1e44029820f0522 0x7fc1da86a310c6))))))) (q (q (q (q (q (q (w 0x18cc3a684130c26 0x8920ffc5d708b6 0x8762eb83970782 0x85c1da80471645) (w 0x11e31981ff043a 0x231a0ffc10900d9 0x331210bc3990b12 0x8763a68ba912ea)) (q (w 0xa8a112c0ed1915 0x218a13dc0db032a 0x317402742a788c6 0x9c42942a980da) (w 0x59c53a42b98052 0xafe09b835c857b 0x96c5238b7b1801 0xcec2e189c08583))) (q (q (w 0x1e6c07d87d88587 0x14c42242cd8fc2 0x189c107847a85b3 0x16c13242e988b6) (w 0x2dc60388ef03aa 0x38c17b82e50e82 0x2f465a81811766 0x18cc033405b850a)) (q (w 0x42407a81e48603 0xad465c80690356 0x1414280eb1126 0xc1c65a81c683cb) (w 0x181c31584c70fae 0x159c56c8ba9167a 0xb74319874d08b6 0xe9411c4305800a)))) (q (q (q (w 0x3d44f4831186d2 0xc1c135834f06ee 0x3040e280bb0e4a 0x5e40f283050f92) (w 0x1edc14d80b5004a 0x1f643a687db050a 0x1f7c00282dd01f6 0x5fc3e88852838b)) (q (w 0xda44f481e58472 0x3b407782850366 0x1d343ed82210473 0x71a110c0fb0fb2) (w 0x1f643ed82210472 0x3d41b841c781f6 0x120465c832b0212 0x1407d87d9038e))) (q (q (w 0xc6a07dc7df038a 0x2bbc32f85190802 0x7161bc86450b66 0x27ec16887330a69) (w 0x3243e089cd0a82 0xde40e28ba90a1a 0x18cc03986450e9a 0x3244c741c78fbe)) (q (w 0x886322850d13f6 0x33d40c0846f0fad 0x2ea457587c90182 0x1f5a11cc0730442) (w 0x220463c82dd196a 0x8845d482390e4a 0x1cc322879b038e 0x4441e241c78fbe))))) (q (q (q (q (w 0x18cc28684d3139a 0x886221831a8223 0x1c9408883c31751 0x18cc03986450e9a) (w 0x2d417442398fbe 0xbb463487b70f92 0x1e6c3ef80730472 0x282c2e980948473)) (q (w 0x1cc31981c50a32 0xe34239426b8602 0x1e6406088ca85a3 0xb7425684cf05d3) (w 0x1cc0468c350e3a 0xc165c2826b0602 0xc145058aeb05d1 0x30d438e82dd095a))) (q (q (w 0x9ac1808073011a 0x133c1d4408d970a 0x206a135c4051416 0xba6231850d01e2) (w 0x6d4182c07507a5 0x1cc1748a0b0802 0x76c046807304d6 0x115c332426b802e)) (q (w 0x97404a8a0b0b66 0xc1e03986330b96 0x12f406082d10609 0xc3c22187990e3a) (w 0x7142d984570ba6 0x19940da8aeb0c66 0xb6c1a842d18b66 0x2544fd84ab0ba6)))) (q (q (q (w 0xb4450582db8a1a 0x1cc319864504d6 0x9ae0ed801708c6 0x60406084bd120d) (w 0x220416e8cb485a3 0x7143cc82d10e3a 0x9ac1748a0b15d6 0x23403986330f3a)) (q (w 0x32d2135c01703b6 0xb1439487590452 0x4542ed82071692 0x1c9c0ed81a70302) (w 0x4240da85f48453 0x19142638229058b 0x1004045875f07e2 0x8a62d98665081a))) (q (q (w 0x241c0bf82970621 0x1f943f188cb05ee 0x28c11480c105a2 0x4542ed8b49095a) (w 0x1994206808b034e 0x45404380170b66 0x100420682c5034e 0x2bac2d9808b0cca)) (q (w 0x18cc0ed8301011a 0xba400c408b84d6 0x22e03980170116 0x28e07581dd13f5) (w 0x3c1cd806b0a91 0x1cc051850d090e 0x6d403483d28147 0x1e744c0879e822b)))))) (q (q (q (q (q (w 0x3c3058aef0602 0x18cc3228007091e 0x337c56741a780e6 0x1a40da8007001e) (w 0x1cc31981db034e 0x31d41b4879e834f 0x77619586750be2 0x1f8c3af82d10e51)) (q (w 0x16fc52c879f0f9a 0x298c1d581dd126e 0xe6c08a854907a6 0x2bac319806b19be) (w 0x1cc286800f0b66 0x199412e8924822b 0x16cc38e832505a2 0xc1c16e8bfc83bb))) (q (q (w 0xa140ee84e71102 0x2d243ce87991242 0x18cc0e28aeb0b96 0x2af4055866483bb) (w 0x542d981dd0602 0x2ae03985cb012a 0x62c4bb84fb12c1 0x62e0a28531120e)) (q (w 0x44418782210029 0x199416e81930e3a 0x76c03986330c8a 0x5423082da83bb) (w 0x18cc32281dd0b66 0x3040c541dd80e6 0x7742568c350e3a 0x1e7c66e87a10076)))) (q (q (q (w 0x1cc046879d0156 0x172c14040ab83b6 0x644036418b836a 0x1260dd8049040e) (w 0x21429886330b8d 0x297a042c45b0366 0x6462e58b050c2e 0x19f428786851781)) (q (w 0x18cc0ed89b5012a 0xc64661837083bb 0x79c03481a88443 0x245a0d4c1ab03da) (w 0x6400b42298366 0x132c007c00f002a 0x9840eb401989b6 0x33fc124809084d7))) (q (q (w 0xee442587530776 0x8b411440918a0e 0x248a116c3490152 0x4742a7424998de) (w 0x224400b428184ae 0x3f415442978f5e 0x29941cd84ef000e 0x1d41da886312f2)) (q (w 0x18cc28481b503e2 0x1e0ac85f30896 0x172c52688fd0ad5 0x3ac409824a81fb) (w 0x8a415b83ab0b7e 0xb1628481b306d6 0x92a024c04903cd 0x18c40f4857300a2))))) (q (q (q (q (w 0x32430b85cb1026 0x16dc2f840518a12 0xee4007844703cf 0x302c3f8405180a2) (w 0x1d0c00741e98ffa 0xb6e4c1800e8497 0x80e4c182030495 0x260c4c3804b001d)) (q (w 0x102c007404b82c6 0x92e4c185f90a5a 0xe4174c069002d 0xcfc1a281f285ef) (w 0x316c25d80768603 0xc1607686a080ef 0x1fd2183c257193d 0xba4036430f8d7a))) (q (q (w 0xc7418582690092 0x108c0d1825701ae 0x56a174c11d04e6 0x56e3d4871b0a7e) (w 0x253419a81b70245 0x6de2bf87288247 0x98a188c2ff001d 0x10410581fb021e)) (q (w 0xcd43a882ef06b6 0x1cbc0468726821f 0xc562df8a2084c7 0x3a18cc6190915) (w 0x191403981110786 0x2f0c35a41118c66 0x6ac04080eb02f2 0xcd44a682530902)))) (q (q (q (w 0x1aaa18dc07516ea 0x20416f81790ac2 0x97c020835d0356 0x2dd419a894d04a6) (w 0xc6c09f81550e22 0x1d403b87f115ee 0x97e18782850002 0x9de14288b704ed)) (q (w 0x27f407784151731 0x4fc4ac85210a36 0x30c11980eb0d6a 0xb9c13b80b50176) (w 0x1e7c25d84bf116e 0x444187825f0f4a 0x6d4142800103b6 0x2fec08b800884bf))) (q (q (w 0x1041ae876701da 0x52c19a83070902 0x1cac57b80770e5e 0xa140008c690e52) (w 0x28c08a81a680ef 0x1e94055808d0116 0x97c03b871d0dc2 0x1c8203bc1db0cd6)) (q (w 0x1e6c11c8af7021e 0xa1400080770fb2 0x7c4026800680ef 0x1e225882f0a56) (w 0x1dc026c50903b6 0x1e284800680ef 0x2d435a813f0ffd 0x22e3cc89cb0f6e)))))))) (q (q (q (q (q (q (q (w 0xbb43e981110e45 0x22c3cc81db05de 0x5440ad407780ee 0x28e3cc808b8e46) (w 0x1434055c7c10a81 0x8140e28535001e 0x43e319837900e6 0x3c41548195002d)) (q (w 0x1e2088c27301e6 0x206a08ac1db021e 0x44413d848d054e 0x3e416e807504e6) (w 0x175425d851b09e6 0x56e00081b50cd6 0x1d41398111020d 0x6d40ad813f034f))) (q (q (w 0x35c1494115822a 0x1d41398111020a 0x45603b8115036a 0x159c06b809d05a9) (w 0x1d40d38111020a 0x1dc08a81b510ae 0xf4426688e4813b 0x11340378b4b02ba)) (q (w 0x187c0a1411183b6 0x108c2a7854d071a 0x2720a1c5a3022b 0x564264404d809a) (w 0x12ec48e8418813b 0x13c0dd82a882b7 0x57603a8273063a 0x2b648f838d0159)))) (q (q (q (w 0x5a0d3c1db05d1 0x4140ca80f301e2 0x1d413980d702ba 0x13403b8749036a) (w 0x1f4c3cc87c90116 0x13403b8749021e 0x1e0268749000e 0x13603a82730139)) (q (w 0xaa203bc0a30fa5 0x3a02ac04f00aa 0xb740a1408b8a1a 0x214c46082b4813b) (w 0x1b40f681790356 0x4240da828500ea 0x1400380a381ea 0x8340dc4007800e))) (q (q (w 0x2dd4115835d0082 0x43e4a6814b066a 0x1d40d083a10059 0x26a40df83b304ba) (w 0x5cc674802c8287 0x6340c5825d00ea 0x297c30e83b30b96 0x111c0074007800e)) (q (w 0x185c07e84a902bb 0x3f628285090192 0x4d609a813b0a35 0x172c04a80b1001d) (w 0x71404a800e8163 0x62e03c813b80e6 0x2e1c33d41b98b96 0xdac19580eb0756))))) (q (q (q (q (w 0x6ee31983691972 0x123430c83ab04fd 0x3ac0dfc633091e 0x97e0aa8ae68457) (w 0x33aa13fc1fb0511 0x101a144c2e70c7a 0xcd40d68481044a 0x89614283a5129a)) (q (w 0xadc66b832b0629 0x31420c42938366 0xcfc1a286aa854f 0xa4408c42e9851a) (w 0x18646714119851e 0x142445f82930756 0x6fe28481bf01d6 0x8ae2bd822b0525))) (q (q (w 0xdac11583ab0631 0x6fa115c57b0c66 0x38c3a041bf8af6 0x3b40f24293850a) (w 0xe941b48cb90366 0x2d243ec41e5850a 0x2d243f443078fbe 0xc3e003857d14c6)) (q (w 0xc3c571808d0fe1 0xc3e00381db0af6 0x2af44f8890d06e9 0xc6605d8c06862b) (w 0x27ec03981c50115 0x284c414408b8c66 0x301468d431b8976 0x2a84298816d08a2)))) (q (q (q (w 0x1aaa0b6c1b30ae2 0xd1419f83a504fe 0x1f9213fc2850002 0xc760ed87f5011a) (w 0xc74003892904fd 0x30425e812484ff 0xd141d283010d5e 0xb1c14289290002)) (q (w 0x496003831d04fe 0x23bc1638a310631 0x49465a818114d6 0xcac19a830f0002) (w 0x286213fc0071252 0x1c0ed82631102 0x146c0a48ba684c7 0x3c131818708d2))) (q (q (w 0x2ec06082dd0362 0x764279850f0a1a 0x270c42988dd03a6 0x24a413f820902f6) (w 0xc3c319800703b6 0x1e2060c32b066a 0x76c06081878116 0x24a40f140c18656)) (q (w 0x78e14289e90252 0x74425f829904ed 0x27a4603893903c6 0x24a414282890252) (w 0x193c25d86d50002 0x196c3ee846c83c7 0x98e25d87651052 0x28e435f839508d5)))))) (q (q (q (q (q (w 0x4d409c868b04b2 0x193c25d86d5068a 0x10bc11d4277858e 0x9dc131427f8976) (w 0xd643ee847284c7 0x1a4421a805c84ef 0x1a2c1f481b10272 0x14f407181d303b2)) (q (w 0x20a432d85fb0c7a 0x193c36a80010cb2 0x1764f584bb04ee 0x51413a82191265) (w 0xb1c00083450d6e 0x1b5413189eb00ba 0x12ec13b81e30c9e 0x1b1421a8b5480bb))) (q (q (w 0x1b5409c839506fa 0x6c4071c64f0976 0xfec10981d303b2 0x9dc41483ed0cb6) (w 0x28e407142138976 0x20240d884bb0272 0x8540e981d917e6 0x12ec13b82130422)) (q (w 0x5f42d389de81c7 0x17625d805d01c6 0x20a432d802708d9 0xe52071c4bb02b6) (w 0x1b040a2846b12b2 0x4d417486b704b2 0x193c25d86d5068a 0x15f407181e3058e)))) (q (q (q (w 0x2fc13f417d80ba 0x2fe34586b70dca 0x8e014802303a1 0x8c239801f0035) (w 0xb1c0be80bf035a 0x193c25d86d501c6 0x6e02e857d03c6 0x1e7c39483130019)) (q (w 0x342e5818c801b 0xad434181ab0172 0xe5435f8135074a 0x196c2fd80b507f6) (w 0x432c815b1052 0x1c2be857b0976 0x172c0d5818c803f 0x12ec09a800d056a))) (q (q (w 0x180c05a80070af6 0x7c17e82150476 0x9c414400d8976 0x9c404401f82b6) (w 0x3400f82150476 0x1c0f1805d0036 0x3606084bb066a 0x8e43eb80671709)) (q (w 0xc1c0458a970c66 0x1f6c00381db0fbe 0x1f6457187d68037 0x7e003857b0afa) (w 0x3ec011c3350f35 0x3400d864f003e 0xf543f1400d8656 0x185c3038007037e))))) (q (q (q (q (w 0x192c007867d0b96 0x1424319813d0cf6 0x15c40c7879e804f 0x19f42e585bf000e) (w 0x18cc33d864b001e 0xcd4013813d0a12 0x6a006c32b001a 0x294153402796ea)) (q (w 0x9dc0eb81b3007a 0x3ac5c540298976 0x2a415b85bf0756 0xf631981b30452) (w 0x2dd401e8a5b0fb1 0x28a202ec00d000e 0x3bc07680c5180e 0x97c2568277051a))) (q (q (w 0x2dd43ed872501ae 0x143c2868167001e 0xbbc17a82e300ba 0xd841ad82dd004e) (w 0x9e0008007001a 0x1764fd803d1485 0x1e7c3af8c210e51 0xda40c880bf8fe2)) (q (w 0x143c00784f3000e 0x6c02e81870a1a 0x301a02ec00703b6 0x447182890252) (w 0x30632784bb0daa 0x296c062c0050f3d 0xb3425d82770182 0x174003866b007a)))) (q (q (q (w 0xb3201ec00d004e 0x38e49483690182 0x2a420b855b1a3d 0x4f600081b30452) (w 0x1c7438080d71165 0x146c09f81450292 0x51607584f30976 0x4fc09e80c5062a)) (q (w 0x9dc28d8517051a 0x76c33584bb0daa 0x13cc3278007001a 0x1434287800f07e2) (w 0x52607d879a827b 0x193c01e80e3027a 0x1c335802700ba 0x224c1364027801a))) (q (q (w 0x9b201ec2dd0c92 0x9dc146813d81d6 0x76c15e803d095a 0x71c17a87250fb6) (w 0x34003835b06aa 0xb5c2f8403d96ea 0x1fc12f81270816 0x248400780d70892)) (q (w 0x143c2868675057a 0xbbc17a8725007a 0x4fc16e8b75038e 0x76c1aa836106b6) (w 0xf60038027001a 0x88c543860b091d 0x76c3f8879f00ce 0x3ac00383690c66))))))) (q (q (q (q (q (q (w 0x1204075874f0902 0x340c2df822880cf 0x1c00280790f3e 0x18cc0ed80670372) (w 0x6ac0c680be80cf 0x62c003836911c6 0x143c2868675001e 0x18cc0ed806709e6)) (q (w 0x11ac29e837e80cf 0x2e42fd86031226 0xac40e980a512ce 0x75c0d980a90052) (w 0x1d3c06240298976 0x3403386330052 0x79a014c0eb000e 0x3c2ed89b50866))) (q (q (w 0x143433a81450a2e 0xa3401484f30a1e 0x12ec07186d504ee 0x76c33580670c9e) (w 0x1c0138633001a 0xda4321407f807a 0x1e6c16680fb014b 0x19ac013803d00fe)) (q (w 0x9e006800703b6 0xd6c179814b038d 0x34003835506c2 0x19c02e403d804e) (w 0x19e14289e880bb 0x1fe32c82150ca9 0x63205cc9f10189 0x2e401480c50cea)))) (q (q (q (w 0x205415881ab0366 0x19c03f85fb0c6e 0x9c006805d0976 0x22a014c007007a) (w 0xb3407d85db06d2 0x82401e80290f36 0x1c0ed866b004e 0x33dc1884027801a)) (q (w 0x142431986510053 0x1fe177835a807b 0x341b0813f13e9 0x30bc4fa40b9804e) (w 0x1e7c00287f10dc2 0x1c16280ff007a 0x9c05c8509001a 0x180c489821e804f))) (q (q (w 0x9c5ba801e8173 0xe4c0b887f0817f 0x73446e885305ba 0x15ec3f68a6311c6) (w 0x343cf800501c7 0x2fc00380270af6 0x6ac1d98a76824f 0x9c2ba800d11c6)) (q (w 0x16bc058400d824e 0x1e72058c5cb077e 0x15d40588145800a 0x49c00680070afa) (w 0xa5a006c027017e 0x1c53180b18be6 0x3407e800d004e 0x360ed80270aea))))) (q (q (q (q (w 0xc6c1ab895908bd 0x1abc34586d10dca 0x2aa013c4bb143e 0x71409d800f0cea) (w 0x1e4039808b06f2 0x2ae0a5845e8117 0x89205fcb63000d 0x449480bf0fda)) (q (w 0x81403c40bf800e 0x89205fc1db017e 0x3f600389290002 0x16543f281cb0fd9) (w 0x3407e81278b26 0x2fc29a808b000e 0x22e1aa81db0c66 0x2fe0068c110249))) (q (q (w 0x3ac38f8685001d 0x174438b8cd70756 0x1fc43d281dd0b7e 0x3412981db011a) (w 0x22c02e832b000e 0xb441068300811b 0x3414280bf196a 0x2340938187000e)) (q (w 0x340ed805d0656 0x29202ec08b000e 0x71c00d87df0656 0x1c0ed805d0fb2) (w 0x301c09a89388037 0x24a414481290182 0x28ec32786d50002 0x1e54055405d8976)))) (q (q (q (w 0x287c52380270da2 0x193c36a826104aa 0x34046c4bb1476 0x10d416440a5800e) (w 0x4e413286b1086e 0x193c36a8001067e 0x2e2055c4bb1476 0x2e62fd86010516)) (q (w 0x223c05c80ab0561 0x2ae25d8a3b0366 0x2ac05fc79502d9 0x17405280c5111e) (w 0x3433584bb0daa 0x2e202ec64f000e 0xac420d828b18be 0x401182290152))) (q (q (w 0x96c44781b30fb6 0x3ec44780bf0f36 0x193c02e87db0fb2 0x1c006866b0036) (w 0x2e1464e82048037 0x95401340238fe2 0x9e25d8a3b04c2 0x31428689c701c5)) (q (w 0x1a14007864b0c66 0x8c013879f02de 0x1fb40ed81cf14c6 0x34129857b0afa) (w 0x6c00f80070aea 0x16cc1ab8b268037 0xcac279800f080e 0x2d2409d8d03012a)))))) (q (q (q (q (q (w 0x172c318825300e6 0x5cc221800e803f 0xecc30e81c11082 0x172c2c1818d14be) (w 0x113c3d1401b8036 0x28404540238b06 0x17600d800d04a6 0x142401e81bb00f1)) (q (w 0x142045c0070036 0x1460fa85cb0a0a 0x1443f8857b0115 0x142401e87a50446) (w 0x94c00381db00ba 0x1c3201ec01b001a 0x14240038af50456 0x1c00d800d04c2))) (q (q (w 0x131461e852880bb 0x111c2f881bd0816 0x91c2b983b9001e 0x14433e86171202) (w 0x1742e585050192 0x98401e825303b6 0x1424319800d000e 0x154c3cf403d8036)) (q (w 0xf428480070456 0x94c050403d8036 0x3601e801b001a 0x27ec2df832b0451) (w 0x4f4383401b9a06 0x76c19a8365056e 0x1c00d80770366 0x10e200dc355001a)))) (q (q (q (w 0x147c1fa86d10836 0x98416082290152 0x13cc5ba83350296 0x6cc00687cf0036) (w 0x343e687c9000e 0xf616085808037 0x1f2c2f785a30225 0x11241298ae30b06)) (q (w 0x14340a5800f06c6 0x1c1c00d85cb0a1e 0x1c3e482ef0d66 0x7c5ba4051801a) (w 0x18dc218401f83b6 0xcac11884a70dca 0xbbc03381811832 0x7c3e980510ea2))) (q (q (w 0x6c00687c90f9e 0x3fc00d401f800e 0x1c1c16e825e80a3 0x9c400784ad06ba) (w 0x143446683350296 0x35c02884f30a1e 0xd540ed813b00ee 0x172c318800d0f92)) (q (w 0x6e00f80070036 0x6c1388af50e0d 0x1f2a00dc00d000e 0x15ec3e6857d15c6) (w 0x6e00680070036 0x15ec3e781e50009 0x1c33580870412 0x1f34006801b0f32))))) (q (q (q (q (w 0x26bc0074007801a 0x172c04a81db0a1e 0x6c3cc800701fe 0x133c0074007801a) (w 0x2bac03983c7001b 0x130407c401b8c66 0x7e0a882f51572 0x8f443180d112e9)) (q (w 0x1460ed85d7046e 0x1e94397875d1001 0xa442328a8280bb 0x218c3c880510d46) (w 0x1cdc5b6848b0a6a 0x6c22d863300a6 0x167a00dc1db0826 0x3ac07880170f5a))) (q (q (w 0x116c319895116da 0x93c38e4051800e 0x2a9c00d40738e4e 0x1c0158051000e) (w 0x1460fb87d68037 0x116c03bc0df1679 0x2e0439240878826 0x22e17782ed0fbe)) (q (w 0x3c0da80751191 0x1c00d850f0a1a 0x4b4504805c812b 0x6c287850d001e) (w 0xbbc4ab405d800e 0x96c10f8bec8143 0xd741b18339065e 0xfc403984c1049e)))) (q (q (q (w 0x3c09680a100a6 0x1c00d850f0a1a 0xecc3c7407380ba 0x604260890e8143) (w 0x119c039827d0e3a 0x143c286800f025a 0x25402e80070036 0x26bc04287f080bb)) (q (w 0x2bac04a80530fd2 0x143c286800f00ba 0x1ce0ed80070036 0x1f8c033c06703c9) (w 0x1ca2042c3d9142e 0x21417d8727154a 0x1cc029812d135e 0x3c02e8aeb012a))) (q (q (w 0x1c00d850f0a1a 0x26bc531407383b6 0x3c003807300a6 0x25400d850f0a1a) (w 0x335202ec1db00ba 0x1ec06740738296 0xed424380930202 0x7840388445079a)) (q (w 0x3c0038397025a 0x4fc00d850f0a1a 0x104c03b405d80ba 0x3c003845b00ba) (w 0x17600d850f0a1a 0x1f5c1ec82ef0291 0x1c50487df00a6 0x174287850d001e))))))))) (q (q (q (q (q (q (q (q (w 0xb6203bc01b0a12 0x1c03b857d00a2 0x143c286800f0a12 0x14604a805d0036) (w 0x174028824d008d 0x1c00d85090a1e 0x11e61f87d48037 0x1464298c6b0f6d)) (q (w 0x1762cc85950b41 0x1fe4112407781ba 0xa74636829e80f7 0x24e0768686810b) (w 0x22ca04ac61b0c19 0x8fc0e140a582aa 0x2ae0d988f28153 0x5a05cc57f0fb1))) (q (q (w 0x1d44618b73177a 0x341c4e9800e817f 0x12ec3d240c185fe 0xa82064c7990f36) (w 0x134400740cf85f2 0xbe435540d189c6 0x22f400740f985ce 0x76c10340fb8926)) (q (w 0x3fe0ed851881fb 0x1c0a089c1db12e9 0x76c059412583b6 0x49e0ed81828167) (w 0x218a094c1db0481 0x76c0f7413583b6 0x1260ed80488273 0x24209dc1db0409)))) (q (q (q (w 0xebc0f840918b9a 0x3bc049413d887a 0xca421e86948127 0x12420a4c58307ba) (w 0x1de43f841298252 0x59e26282ac82b7 0x1db20b6c0530fc5 0x56c3f9416f845e)) (q (w 0xa14042836882b7 0xd0c09982ce810b 0x18e417382870fee 0x5c600d87f28267) (w 0x1ff20b9c503001d 0x165c638417d8036 0x6c3d341818b26 0x61e00d87e08307))) (q (q (w 0x1fe20c5c2570491 0x844429418d8036 0xafc41f418f8f6e 0x2e0a0c8c3371376) (w 0x6420d6c2eb0936 0x320c8c2ef0c72 0x2e4394400d89c2 0x47c47141b98fe2)) (q (w 0x6ee29c829a823f 0x1eea0dec01b0fd5 0x23cc3b081ab09e6 0x156447141bf866e) (w 0x71600080dc8383 0x148c33985f7055d 0x71e19b805d0b42 0x1f520e5c2d90f91))))) (q (q (q (q (w 0x73600d87e10056 0x170c0d78c130cd9 0x73e00d8730835f 0x1e7a0e8c0070fa9) (w 0x57e2bd857d02be 0x5c20b7c2ef02dd 0x141c0b941db812e 0x6d40378111042e)) (q (w 0x446000813080df 0x4f401688191771 0x6c1af8aa702ea 0x7f41d3417380ea) (w 0x97403a817483bb 0x1d1c16e8c9482eb 0x24f424041e18106 0x6e20f1c349100e))) (q (q (w 0x6460b881910a8a 0x80c17d898d0f99 0x12c0b187f10e52 0x5c40c8879f0436) (w 0xecc0df419182ea 0x6e63ec818704ba 0x47c25b84590529 0x173c05b88b90376)) (q (w 0x18c17d86e1017a 0x193c14287db0002 0x18e0c386390332 0x18c3928b11017d) (w 0x18e0dc879b01ea 0x8841a481a911c5 0x3d408480630fbe 0x1f5c12e81b90f36)))) (q (q (q (w 0x6c0c881870fb2 0x18c0a187d880c7 0x9740b940638322 0x4260878062817b) (w 0x31e14d80c70539 0x1c3fc81090f4d 0xb2a084c557017a 0x20dc51680eb09e6)) (q (w 0x21dc34a8cdf08c2 0xecc0a1807515a6 0x42608480bd04ba 0x684569803703fd) (w 0x50c03a825d0766 0xde05e810901ea 0xfa434b812f1375 0x19644e084c30b82))) (q (q (w 0x2ec4142800110b2 0x3d619b82ef0c72 0x1ac2084c2ef1171 0x1efc26b813302ee) (w 0xbbc31c8001067a 0x47e39c8182821f 0x8cc2208a610011 0xd8c196820b0d5e)) (q (w 0x73c0a88b9b016e 0x408f817d1702 0x1fcc1428af70ff2 0x251c46e87b7004a) (w 0xdc00d845b0306 0x2044012c467039a 0x1b4c0c28686816f 0x170430480ed0e82)))))) (q (q (q (q (q (w 0xb2c25983f50082 0xd2427e8a01083e 0x1e945c0871d00e6 0x1e841428235016e) (w 0x9401b80010f3e 0x2de012800100ee 0x201208fc02b0f35 0x22e41fe833d021e)) (q (w 0x22a087c2ef1602 0x26ec02080c70056 0x119c14283370a8a 0x9601280b7023e) (w 0x712045c639021d 0x5e449340b780ba 0x2404082b90186 0x6ac0768bfb036a))) (q (q (w 0xacc020835d04a6 0xcd45ba814b129a 0x2bdc3fc80750002 0xdc00d87f3050a) (w 0x9400d80b70faa 0xf6c09f83f4818f 0x3ac05a80030d6a 0x225402185c100a2)) (q (w 0x280420f82b30082 0x1e84000834909fa 0xa1422a80250f32 0x6c063879f0f4e) (w 0x1e843d38131006e 0x6c00080c70f32 0x32c09a4003804a 0x112c35a88af03e2)))) (q (q (q (w 0x1c8a021c72f02b2 0x2eac61c4051935a 0x31e4d681b51a0e 0x1f22087c0430fbd) (w 0x99c15e405180a2 0x2060da808104a6 0x5e40408493018d 0x16fc08780510e7e)) (q (w 0x1740128075038e 0xa1422a81ad0a8a 0x6ac075800300c6 0x1464dd80ed11e6) (w 0x235c4c1815d0a59 0x31e3cd8d07185e 0x62c00481170f39 0x1d0416e8caf02f2))) (q (q (w 0x10407680c70326 0x1e8400083490566 0x18c14284550f4a 0xc01280510f32) (w 0x31a44d681ce8013 0x1f540c1817d030e 0xc012801b0012 0x18c161808a8013)) (q (w 0x5e412b854c80a3 0x181430885a30f3a 0x78c5df822710a6 0x114c62f809303f6) (w 0x9bc5b582e701f2 0x270428080ed0aba 0x201c15988e30082 0xa1435e80010692))))) (q (q (q (q (w 0x1e6431c8bb110b2 0xc031802500a2 0x1a7a028c0090d7a 0x1a5c03f89ef0126) (w 0x419a81230566 0x2ec1428af705de 0x1f540c187210186 0xc031800900a2)) (q (w 0xa5a001c01b004a 0x1f7c04d804301e2 0xc12004c003006e 0x6b44dd804105ba) (w 0x16b410b821d1912 0x442287250c4a 0xcdc1428575006e 0x9603a80630aee))) (q (q (w 0x85c683811303e1 0x944d687270896 0x18c2bb80750012 0x262a280b70006) (w 0x1e7c1a481c11401 0x341c3cd4025806e 0x4f410b800f004a 0x243d28cdd00ea)) (q (w 0x2de4004c003006e 0x72c3ed80f4804b 0x1c1a021c063006e 0x1c8c3e5814700de) (w 0x29a2028c02b04f2 0x121c09480fb0bc2 0x14942418485028e 0xdc22581f106ba)))) (q (q (q (w 0x1be0ac82ef0036 0x12b4037872b01e9 0xcdc02180510212 0xcdc49d80630aee) (w 0x960048003004a 0x1492021c7a10221 0x223422585030b3a 0xb5438e80430f36)) (q (w 0x4f413e821712be 0x1e7c66e857700ea 0xdc0048639004a 0x3222004c0030aea) (w 0x16b44a581cf1a22 0xa14121817d0c4a 0x59c014817c804b 0x123c30781dd039e))) (q (q (w 0x140c58b81f1071a 0xa5c448844b12f2 0x118401281870f5e 0x1f5410b813d001e) (w 0x60c64b805300ea 0xdc00185750012 0x1ca2001c0a30036 0x26001871d0156)) (q (w 0x4176805b04f9 0x60400487b70006 0xc233805301b2 0x10cc3fd4025816a) (w 0x123427983e10a3e 0x6c06580d5026a 0x724083813f020a 0x2e3c3cc40298006))))))) (q (q (q (q (q (q (w 0x1e8415c8510806f 0x27e4290847309f2 0xb4425e893306de 0x940148009006e) (w 0x41405a8107027e 0x792004c0030392 0x243f987f9031e 0x72408280b50036)) (q (w 0x2dbc01440098006 0xbc3a583cc804b 0x4fc082802501d2 0x2dbc00181c9020e) (w 0x2b4427983b30eae 0x108440c40098012 0x2a9c1cf8bb9079a 0x8940c140258766))) (q (q (w 0x5c00e80af0ff2 0x2407580f101e6 0x26001801b0002 0xc05b8c0b0f3d) (w 0x1ac03280170eae 0x9ac38940298012 0x1d5c01487f30306 0x1c40358065002e)) (q (w 0xc00d800900b2 0x1aac0fd8a6a8013 0x2dbc16f87d70f92 0x6c43ec84071352) (w 0x2ac19b83830356 0x1f6c0d688f30d32 0x400481870f36 0x95467040098006)))) (q (q (q (w 0x1fbc000876d0006 0x26ec03d40298006 0x3ac0788017003a 0x40e481031632) (w 0x240ac801b0006 0xc1388710805f 0x2d6c28180150242 0x5640e4810700be)) (q (w 0xa416e80f316ee 0xec000805d02de 0x35400187ef002e 0x2401780b50196) (w 0x9c402f8712802b 0x6c00181c9020e 0x5c079800902b2 0x5401780cb01aa))) (q (q (w 0x5fc5e18102802b 0xcf44aa8225187a 0x285400180010a8a 0xc02e81c9067a) (w 0x27640e740298012 0x155200ac0150052 0x1edc42984f3107a 0x40c4c480b5024a)) (q (w 0xda407580ed0f3e 0xa141a483a50566 0x1e9c3d080010392 0x2234001801b002a) (w 0x2600480150a26 0x155432082e50219 0xe94159829301da 0xc00082850692))))) (q (q (q (q (w 0x6c3d387a10053 0x2600a80090e3a 0x1f643f987ed01b9 0x10842518635002b) (w 0x41da848d07a2 0xc2bd85750036 0x5b2017c06501e6 0x15ec2be845b077a)) (q (w 0xba01bc0f30006 0x41401b879302b2 0xbe0798065020e 0xde001857b02b5) (w 0x1f5a00ac0010029 0xe840de87e501ba 0x400a83b3079e 0x15ec2be85750036))) (q (q (w 0x298a021c0090006 0xc2ba810b052e 0x41407880170086 0x2400181c9005e) (w 0x5c3ab801480a3 0xc2bd801b00d6 0xdc63481b680b7 0x1ac00b87570f9a)) (q (w 0xc2bd801b0056 0x724028802f00b6 0x5a028c0090006 0xb202ec06b0eae) (w 0x6c02d80150086 0xc0e4802f0af6 0x42c01640158012 0x2e415d8728805b)))) (q (q (q (w 0xde001857b006e 0xdc016c05d0059 0x15d400d80150a26 0x2400181c9005e) (w 0x1e9a00ac051016a 0x15f43ce801b0b8a 0x57c3cd857b0f3e 0x2600a80030012)) (q (w 0xc428e8b0d062d 0x6c43d8712802b 0x214c4088c6a805f 0xbc20f87b70d32) (w 0x46c0ab83ef016a 0x22840048355002a 0x14c00184f314a6 0x108440c843300c2))) (q (q (w 0x6c032858907a2 0x561da80f3091a 0xc0c38c0b0fb1 0x1db200ac0150063) (w 0x2014067832b11f6 0x179440c8a7103d2 0xea41e681890bd2 0xfbc05a80d915a6)) (q (w 0x2c004800102ae 0x294c1f080650076 0xed4079848d09e6 0xde00a801b0006) (w 0xe3419180290e4d 0x21201dc00312b6 0x2d400188110052 0xd5459186050076)))))) (q (q (q (q (q (w 0x5452980310012 0x13cc00d8003035e 0xee1da80f3091a 0x128c28e8823062d) (w 0x62409f84330bca 0xea43d98c57079a 0x6bc01b803b15a6 0x4400180310012)) (q (w 0xf8427980650016 0x6c1da80f3091a 0x2a940de4011802a 0x4600a80030022) (w 0xa434c80370e51 0x13cc52980110fe6 0xc1da80f3091a 0x302c00140118036))) (q (q (w 0x5ec46888dc802b 0x543fc81e50366 0x76200ac0030036 0x7cc080820d00b2) (w 0x155400b88dd0196 0x3ac0768157115e 0x1a6416587290082 0x107c40880290692)) (q (w 0x543f987ed09fa 0xd5400080310022 0x46001801b0012 0x10ac0c48a5d0751) (w 0xd7c09284a307c2 0xecc31a800b01e6 0x5241c184a28017 0x5c01283b30c6a)))) (q (q (q (w 0x6c005805d0eae 0x13cc51640158022 0x113c66f802f08c2 0x543f08aab0866) (w 0x1d5c005805d002e 0x65a008c01b0022 0x154c27988510682 0x440b1801b0096)) (q (w 0x6c0f486390012 0x24008821b0006 0x1fe403387f2802b 0xc00d81e9002a) (w 0x5600480110436 0x154c3a2857903bd 0x5422587570012 0x38c3e640118022))) (q (q (w 0x6c3f9816d0692 0xc008857b0afa 0x150c3eb40158012 0x113c1d0870b037a) (w 0x1742bc83cf0866 0x1d5c1d9800b002e 0x15f42ba801b002a 0xb2001c0030022)) (q (w 0x92c55d80158e8a 0x58c2a9844b0a0e 0x6c00885750006 0x13cc04f40038012) (w 0xee436180168013 0x7aa008c6350822 0x39419085b50c42 0xc3439940258006))))) (q (q (q (q (w 0x50446d40298006 0xb631c8ccf0662 0x9ca017c09d177d 0x33400b40318006) (w 0xc3401a82690092 0xa0429d85b101fe 0x95c08e85ad1246 0x5944bd40358006)) (q (w 0x15402782a900c2 0x95c08e814300ea 0xaa201bc003034e 0xda01dc01700d2) (w 0x106018851306aa 0x2619b80091009 0x1d5c40b800b002d 0x10e00185890a66))) (q (q (w 0x1263ea80090f99 0x2dd2025c57b15b9 0x14dc6728049004e 0x1e4289804300a6) (w 0xfda013c0030082 0x1263ea87cd066e 0xcdc0d98be7013d 0x2cc58b8490809f)) (q (w 0x185c30c819f07aa 0x25433382ab0c1e 0x12b402380d70642 0xc2d680530846) (w 0xb74190875a808f 0xc2c485ad022a 0x17bc1da825080a3 0x85c2278beb0112)))) (q (q (q (w 0x94c13080590e26 0x6740cf804b03aa 0x6cc023805102f2 0x12403b81710af6) (w 0x10c2c485ad00a6 0x9c00080030a26 0x9e02980070082 0x144c0018005006d)) (q (w 0x33aa01bc00310ae 0x14c3cc80c9005e 0xbe00186390a26 0x10600180050305) (w 0x1adc132814f043d 0x5e40e9873b111e 0x6cc5df802f042a 0x1e7c0648ceb0af6))) (q (q (w 0x1402187990f42 0x162400385130a6e 0x1e4001863900a6 0xb52017c0030082) (w 0xaac1ea817912ca 0x25406b8c890c2e 0x12f42cd871d0cce 0x16b42c48423095a)) (q (w 0xc02980050f32 0x16410b82d4808f 0x454644817903aa 0x1624211859b0e3a) (w 0xc02987990b5a 0x15ec0d980470f02 0x144c00280430f3e 0xbc0018053000e)))))))) (q (q (q (q (q (q (w 0x9e01380370082 0x1d8c0d3800900f1 0x14c002879903a2 0x534383402f8006) (w 0x14fc036825304ce 0x68c01d80790072 0x47412b8273006a 0x143cc85570846)) (q (w 0x9c3e4802f0e46 0x266201bc00300a6 0x66c03c4041866e 0xdc1d185bf0082) (w 0x1f240e8802f0e46 0x14c0028799004e 0x25c3e6402f8006 0x9c02987c9005e))) (q (q (w 0xc1398034805f 0xde00182a4806b 0xa8a020c0030555 0xc06640478006) (w 0x14600180da8093 0xa4202dc00301cd 0xc1bc405d8006 0x186001841280bf)) (q (w 0xa3a031c0030845 0xc19040678006 0x1ae001885680d3 0x5aa037c00301fd) (w 0xc18140778006 0x1fe001862e80f7 0x1cda042c0030d19 0xc0b440898006)))) (q (q (q (w 0x1600180048117 0x216a04ac0031005 0xc2dc409b8006 0x27e0018646813b) (w 0x1e2051c003063d 0xc06940798006 0x2be001880a8157 0x37a059c00301ad)) (q (w 0xc18540b58006 0x2ee00182008173 0x4a061c0030239 0xc0ca40138006) (w 0x32e00181a2818f 0x9ea066c003034d 0xc02640cf8006 0x34e001813a809b))) (q (q (w 0x31206ac0030289 0xc04340c58006 0xe0018118810f 0x3f201ac03500f1) (w 0x91402e80490146 0x66c14b80290147 0x28c14b40d78f62 0x8b2051c7b10336)) (q (w 0x15ec1a480d997ce 0x1f8201ac0350366 0x9c01480d30146 0x2b2014c03500f2) (w 0x211c0618725098a 0x4e4033803705ba 0xec01c806d00aa 0x18c01880cd0196))))) (q (q (q (q (w 0x95c0618557004e 0x61a01ac029005e 0x9c002879b009e 0x9c43894037806a) (w 0x219c0788049014a 0x21b4292403b809e 0x140c181591896 0xf442df8cda80cf)) (q (w 0x75412980590bde 0xb7402081790096 0x13145df86590b46 0x60c31c80670e3a) (w 0x140d9857b0076 0x124c024805d0896 0x2c42c4829701e2 0x21b4116403b80c6))) (q (q (w 0xec01b40418af6 0xa60178029006a 0x14c3ec80070085 0x1e2013c029004e) (w 0x32c14b403581ae 0xde03180c30062 0x12405289550e19 0x27144c6403b81e2)) (q (w 0x25c14b803b0e52 0xd401b83370c9e 0x76c0178029004e 0x1e7a017c0270052) (w 0x14014802f012e 0x24c1464027804e 0xbe0d980d88053 0x23a01ac3351965)))) (q (q (q (w 0x5940e180a903ea 0xde1f7806500ae 0x7e416981a50155 0x9c04580850942) (w 0xeec21680368077 0x10f401d801701e6 0x3404380b50112 0x7b2006c08b099e)) (q (w 0x204403c403785ee 0x22a021c08b09ca 0x10e02180731526 0x14e045813d01a1) (w 0x3443ec83b9163d 0x13cc2d2872501ee 0x2efc4eb8a1f1212 0x12b419b8639100a))) (q (q (w 0x15e01387d70116 0xa43ec801d0021 0x4f419b87db009e 0xbc41708a0d0d56) (w 0x83c3928801006a 0x22c02b80791702 0x10c3cd87db08b6 0x3743e440118002)) (q (w 0x400887cf0f32 0x4c09a8ad28023 0x9c03a8031019e 0x28f2014c1b5003b) (w 0x4140248051026a 0xd601381b500ea 0xadc06381ab0101 0x1d401a80eb1126)))))) (q (q (w 0x10e19b84670062 0x8e011804f0fb1 0xb60168137014d 0x10c4aa80230e11) (w 0x8e00880b7066e 0x1b2021c4b9095d 0x32448540498132 0x3c400b80c7012a)) (w 0x2fc082813f01e6 0x1ac059879b00ea 0x5188ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14966743195),(2,193),(3,2089172),(4,572025879065534505),(5,139653480710279),(6,76473044601822629099438121),(7,14631420108),(8,123158188253268),(9,134153036562579),(10,15571149025),(11,9798992004),(12,139103322218702),(13,255),(14,1099005866655842344),(15,563003284164976669),(17,123158188253249),(18,139102516445341),(19,229),(20,134154647207976),(21,1843413),(22,314474552673940253816364826665),(23,572014334193418281),(24,1515560),(25,139649050722388),(26,116560581804072),(27,8560118009300832632872),(28,9195020328),(29,959352492402966569),(30,122105418783579340856934432),(32,69827377815593),(33,3837377684225969987616),(34,118479379370171226600882222),(35,103366442385556),(36,38552155655030749938156324025797771304),(37,56628070391844),(38,15100780584),(39,69825901109289),(40,67706930155278504441675816),(41,14295474216),(42,70126183936239890450153512),(45,14295408773),(47,2072821),(48,2007253),(52,16980091037),(55,16980091054),(57,105563586043937),(58,1122344),(59,120960574849181),(60,2064508),(61,37480611392548597035008028),(62,779210707002597512),(63,12349341829),(65,139103322087612),(68,1745029),(70,4612122914324849500201),(72,15503990991),(77,139647976980564),(78,117110606332082),(79,117110606332051),(80,15503851716),(82,86321730322577),(87,139102516609181),(89,1286293),(90,1745045),(92,1098981124422738068),(93,139100570402973),(94,15503892520),(96,139103322226908),(98,15435874368),(99,11074052136),(103,103366442131496),(106,15301640256),(112,2535563675180659097788122118242369),(144,1139534414541717664),(147,12483698833),(150,14295867549),(158,1695784),(184,15436071014),(186,15503990824),(195,15033417824),(198,1032299),(218,1908776),(219,1139537164662259740),(222,15301853284),(231,10470015004),(232,14228111444),(235,56628070391816),(240,9335097460119399555137),(248,13960265768),(269,16980385985),(302,15638257704),(308,11879702568),(312,4362412049),(357,8523595798),(365,123709689528480),(388,35738289020960),(470,179225630400518),(491,60480052568102),(497,110621361574201334557949990),(530,130857387212950),(552,463926289976598566),(559,12396648917279309037584),(618,103914653884478),(632,436900846606229533),(645,10133938235),(696,60480052568105),(712,563017030409134125),(734,1135037413527748780),(797,1026944424730042468),(799,572010484694515741),(841,3350793),(851,1769972931565568044),(857,436884902009708561),(869,3318087),(871,14942340130748496445506),(872,3318097),(962,1098998719897116820),(1024,4362567709),(1133,69827377741889),(1142,137997232881726),(1151,9298230997419579539660),(1167,563000536661000252),(1194,35738288988177),(1217,15101190304),(1238,16980385949),(1257,15101296847),(1259,8389140509),(1275,53332421550148),(1279,468430992873930793),(1280,8523726945),(1295,68725651284027),(1312,3837386693622905561120),(1316,3837386691975785865248),(1335,1026940575633997924),(1349,15101296785),(1360,56631627472937),(1385,8560316187477793636484),(1435,123709823385745),(1466,6510092336),(1467,15101190279),(1471,10133946418),(1494,14905446628854698606621),(1519,69825297104934),(1527,2878011867357325082628),(1538,3837377684775725506565),(1554,12684107805),(1570,1062963875161702575),(1601,1076487319165960318),(1602,79792683055667943508590596),(1631,887268507200053349),(1640,35737282355232),(1667,16980386011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3ac06281ab0849 0xb2c5ef802f0b7e 0x1e742be83491402 0x13f4028879b004e) (w 0x14601180110f36 0x1c743cd80730c7d 0x46008802300a2 0x5c02d80c7008d)) (q (w 0x4600280108047 0x8a023c0c7002d 0x7845374023813e 0x86c3ce813d036a) (w 0x13c01380111a0e 0x9c008821b0f3a 0x14b426a808280a3 0x341c00c8a6f0c76))) (q (q (w 0x1443f180270122 0x4410d879d066e 0x14601387e9004e 0xed402a80f1008d) (w 0x7c40da8075006a 0xd6018802b0896 0x4402885570012 0x52023c02701aa)) (q (w 0x11c3f180158b06 0x4aa023c0270022 0x2cc0ac80c10006 0xc426f80690176) (w 0x3c5bb80168007 0x17c04180cf0026 0x2cda009cd070062 0x51c4c186f90032)))) (q (q (q (w 0xb74400835d027e 0xcdc001c0030026 0x341c16d40518022 0x146028807880ab) (w 0x58416e812100a9 0x1560db870d1002 0x2a2c0418c250df1 0x1540488019001e)) (q (w 0x13c4d68d0712aa 0x1e402883370022 0x440ba8034809f 0x2401688da806b) (w 0x11c02786390b22 0x10fc6224009806a 0xb603780190cba 0x19c42d986370cbd))) (q (q (w 0x3044e984f3001e 0x4c0378269005a 0x4e0088d0700be 0x16cc27988ed0cbd) (w 0x24400c800f0182 0x4c2be802f0f3e 0x1e402f8d070692 0x1e7a009c011000a)) (q (w 0x4c0088041002a 0x11c0048005006a 0x2401381bc8013 0x241f183d68023) (w 0x6ac0da80368027 0x94c35386eb0026 0xbc404f8b751482 0x73c40082dd05c2))))) (q (q (q (q (w 0x52c004818d0aee 0x4c01581868027 0x240088031015e 0x2dfc082401380f2) (w 0xe405a809d0506 0xa200cc0310046 0x61c0a5835d05ba 0xcd403c805f0006)) (q (w 0x112001c0090026 0xb7400c40138012 0x6619a814b06ba 0x400c80e103a1) (w 0x442bb818d0006 0x275c0e740118012 0x61c004804d0033 0xe00480030022))) (q (q (w 0x2924008c6a70025 0x4e2988a1f1482 0x12b43298cbf00ed 0xa62de85f08047) (w 0xc3f980bd03a1 0x1a4024402d8012 0x2b4c00e80c700fe 0x1d412e83b307a2)) (q (w 0x119c013805f02ea 0xc3f98355005a 0x6200ec0090062 0x247a00cc00900a6) (w 0x12ec067838d05ba 0xecc0c38ad3079e 0x7440ba807504ba 0x1ff400c8009004e)))) (q (q (q (w 0xc400187f3003a 0x1e9a001c01b0012 0x6c0048003000a 0x5c005800c8007) (w 0x1401280890076 0x8c009400b8006 0x15f43fc86b302a6 0x6cc228801f0e62)) (q (w 0x9c00180090fd6 0x49c03e8028801b 0x34389815500e2 0x1cc409685710b7e) (w 0x143d387eb003e 0x360018009004e 0x1fcc2c18c8311fd 0x1e14007843d001a))) (q (q (w 0x7c398812d0172 0x1843d3800b00f2 0x1f54019809b000a 0x2401380010fc2) (w 0x240e840018036 0xccc19680108017 0x2c0158000801b 0x2e66880028003)) (q (w 0x1b2c3498c850079 0x8401f83ad0d9a 0x11440eb89ff1542 0x6f40c681b30096) (w 0x3e01380090006 0x292008c4670001 0x2c389807b0a16 0x52c138835d0612)))))) (q (q (q (w 0x1fe40e780b3066a 0x5c2005c0030012 0x27dc007838d0142 0x105422f86cf04c2) (w 0x148402186d10866 0x12f42788151175a 0xc00080090afa 0x2c0468b74801f)) (q (w 0x1fac3e287f9001e 0x9c00080030012 0x240c380090f4e 0x3b40778bee8017) (w 0x3014228800d056e 0x14c455081b313fe 0x1f143fc80150fe6 0x400180090fd6))) (q (w 0x243f5857d004e 0x2c3d380270006 0x1400880070012 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h60 h64 h76 h91 h100 h107 h108 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1068 85),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨Z291,Z1229,(R Z2169 u108 108),Z3263⟩,⟨(R (R u76 Z613 76) u108 108),Z1524,(R u15 Z2402 15),Z3903⟩,⟨Z898,(R u37 (R u1 Z1677 1) 37),(R u100 Z2676 100),Z4036⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1109 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3495⟩,⟨Z700,Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3948⟩,⟨Z930,(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z4073⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R u100 Z2048 100),(R u57 Z3118 57)⟩,⟨Z478,(R u76 Z1437 76),Z2345,Z3635⟩,⟨(R u15 Z779 15),(R u27 Z1566 27),(R (R Z2563 u58 58) u178 178),Z3990⟩,⟨(R Z983 u91 91),(R u100 Z1848 100),Z2823,Z4099⟩⟩,⟨⟨(R u100 Z174 100),Z1199,(R u121 (R u107 Z2102 107) 121),(R Z3206 u128 128)⟩,⟨Z502,Z1503,Z2372,Z3742⟩,⟨(R u76 Z821 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4014⟩,⟨Z1027,(R u101 Z1891 101),(R u120 Z2892 120),Z4140⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1076,(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨(R Z298 u69 69),(R u57 Z1245 57),(R u107 Z2216 107),Z3322⟩,⟨(R (R u76 Z617 76) u108 108),Z1530,(R u107 Z2414 107),Z3909⟩,⟨Z902,(R u101 (R u65 Z1703 65) 101),(R u120 (R u100 Z2685 100) 120),Z4042⟩⟩,⟨⟨(R u1 Z45 1),Z1129,(R u101 Z1997 101),(R u121 Z2979 121)⟩,⟨(R u65 Z434 65),Z1338,(R u101 Z2322 101),Z3519⟩,⟨Z719,Z1551,(R Z2485 u128 128),Z3954⟩,⟨Z934,Z1763,(R Z2776 u56 56),Z4081⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),(R u120 Z2053 120),(R u121 Z3138 121)⟩,⟨(R Z483 u12 12),(R u21 Z1452 21),Z2356,Z3645⟩,⟨(R u15 Z786 15),(R u27 (R u15 Z1572 15) 27),Z2579,Z3996⟩,⟨Z989,(R u100 Z1860 100),(R Z2830 u56 56),Z4115⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1215 120),Z2135,(R Z3210 u128 128)⟩,⟨Z510,Z1510,Z2377,Z3817⟩,⟨(R u21 (R u1 Z836 1) 21),Z1637,Z2641,Z4019⟩,⟨Z1038,(R u101 Z1896 101),(R u120 Z2904 120),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),Z1958,(R u121 Z2936 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u121 Z1271 121),(R (R u107 Z2220 107) u108 108),Z3351⟩,⟨Z654,Z1537,(R Z2432 u79 79),Z3916⟩,⟨Z920,Z1732,Z2700,Z4048⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),Z2009,(R u121 Z3036 121)⟩,⟨(R u65 Z450 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2332,Z3525⟩,⟨(R u15 Z727 15),Z1557,(R u57 Z2490 57),Z3960⟩,⟨(R u27 Z944 27),(R u100 Z1797 100),(R u120 Z2792 120),Z4087⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R u120 Z2057 120),Z3166⟩,⟨Z492,(R u85 Z1475 85),Z2362,Z3663⟩,⟨Z793,(R (R Z1600 u79 79) u91 91),Z2591,Z4002⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u100 Z1869 100) u108 108),(R u120 Z2840 120),Z4119⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1220,(R (R Z2142 u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u107 (R u76 Z542 76) 107),Z1514,Z2381,Z3854⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),Z2645,Z4025⟩,⟨(R u21 Z1052 21),Z1905,(R (R u120 Z2909 120) u128 128),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨Z399,Z1305,(R u37 Z2278 37),Z3412⟩,⟨(R (R Z670 u69 69) u79 79),Z1541,(R (R Z2457 u44 44) u176 176),Z3943⟩,⟨Z925,(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37),Z4068⟩⟩,⟨⟨Z87,(R u21 Z1143 21),(R (R Z2034 u36 36) u56 56),(R u57 Z3106 57)⟩,⟨Z466,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2340,Z3602⟩,⟨(R u15 Z734 15),(R u15 Z1561 15),Z2548,Z3984⟩,⟨Z959,(R u107 Z1808 107),Z2796,Z4091⟩⟩,⟨⟨Z141,Z1190,(R Z2086 u43 43),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z498 76),(R u85 Z1490 85),Z2368,Z3689⟩,⟨(R u76 Z816 76),(R (R Z1627 u28 28) u160 160),Z2601,Z4006⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1882 37),Z2858,Z4134⟩⟩,⟨⟨Z284,Z1225,(R Z2165 u108 108),(R Z3259 u128 128)⟩,⟨(R u76 Z594 76),Z1518,Z2390,Z3896⟩,⟨Z883,(R Z1658 u128 128),Z2651,Z4029⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u57 Z2924 57),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1069 85),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z293,Z1235,(R u107 Z2207 107),Z3317⟩,⟨(R (R u76 Z614 76) u108 108),Z1525,(R u107 Z2409 107),Z3904⟩,⟨Z899,(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2679 100) 120),Z4037⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1111 85),(R u101 Z1987 101),(R u121 Z2945 121)⟩,⟨Z406,Z1335,(R u101 Z2313 101),Z3500⟩,⟨Z705,Z1546,(R (R Z2482 u108 108) u128 128),Z3950⟩,⟨Z931,Z1755,Z2753,Z4074⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R u120 (R u100 Z2049 100) 120),Z3129⟩,⟨Z479,(R (R Z1442 u91 91) u124 124),Z2346,Z3639⟩,⟨(R u15 Z780 15),(R u15 Z1569 15),(R (R Z2565 u58 58) u178 178),Z3991⟩,⟨(R Z984 u91 91),(R u100 Z1854 100),Z2824,Z4100⟩⟩,⟨⟨(R u76 Z175 76),(R Z1205 u56 56),(R u121 (R u107 Z2106 107) 121),(R Z3207 u128 128)⟩,⟨Z503,Z1504,Z2373,Z3756⟩,⟨(R u76 Z822 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4015⟩,⟨Z1031,(R u101 Z1892 101),(R u120 Z2895 120),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1077 21),(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨Z300,(R u57 (R u27 Z1248 27) 57),(R (R u107 Z2217 107) u108 108),Z3325⟩,⟨Z618,Z1532,Z2416,Z3910⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R u120 Z2686 120),Z4043⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2980 121)⟩,⟨(R u65 Z437 65),Z1339,Z2325,Z3521⟩,⟨Z720,Z1553,(R (R Z2486 u108 108) u128 128),Z3955⟩,⟨Z936,Z1765,(R Z2777 u56 56),Z4082⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z3143 121)⟩,⟨(R u76 Z486 76),(R u21 Z1456 21),Z2358,Z3649⟩,⟨(R u15 Z787 15),(R u15 Z1573 15),Z2588,Z3999⟩,⟨Z990,(R (R u100 Z1865 100) u108 108),(R u120 Z2837 120),Z4116⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u120 Z1217 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨Z512,Z1511,Z2378,Z3820⟩,⟨(R u21 (R u1 Z842 1) 21),Z1640,Z2642,Z4020⟩,⟨Z1039,(R u101 Z1898 101),(R (R u120 Z2906 120) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1282 u91 91),(R (R u107 Z2221 107) u108 108),Z3359⟩,⟨(R (R Z666 u69 69) u79 79),Z1538,Z2435,Z3917⟩,⟨Z921,(R Z1734 u36 36),(R u37 (R u21 Z2710 21) 37),Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),Z2011,(R u121 (R u107 Z3037 107) 121)⟩,⟨Z455,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2333,Z3545⟩,⟨(R u15 Z728 15),(R u27 Z1558 27),(R u121 Z2516 121),Z3981⟩,⟨(R u27 Z945 27),(R u107 (R u100 Z1799 100) 107),(R u120 Z2793 120),Z4088⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2064,Z3178⟩,⟨Z495,(R u85 Z1481 85),Z2365,Z3665⟩,⟨Z797,(R (R Z1605 u79 79) u91 91),Z2592,Z4003⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u100 Z1870 100) u108 108),(R u120 Z2841 120),Z4122⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1221 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u107 (R u76 Z547 76) 107),Z1515,Z2382,Z3866⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),Z2646,Z4026⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨Z401,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3418⟩,⟨Z671,Z1542,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3944⟩,⟨Z926,(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z4070⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R u100 Z2042 100),(R u57 Z3111 57)⟩,⟨Z469,Z1431,Z2341,Z3604⟩,⟨(R u15 Z743 15),Z1562,Z2557,Z3987⟩,⟨Z968,(R u107 Z1809 107),Z2797,Z4092⟩⟩,⟨⟨Z147,Z1193,(R u121 (R u107 Z2093 107) 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z499 76),(R u85 Z1493 85),Z2369,Z3690⟩,⟨Z817,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2606,Z4007⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R u120 Z2886 120),Z4135⟩⟩,⟨⟨Z286,(R u120 Z1226 120),(R Z2166 u108 108),(R Z3260 u128 128)⟩,⟨(R u76 Z596 76),Z1519,(R u15 Z2391 15),Z3899⟩,⟨Z894,Z1659,(R u60 Z2656 60),Z4032⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u57 Z2925 57),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1073 85),(R u101 Z1936 101),(R u121 Z2930 121)⟩,⟨(R Z296 u69 69),(R u57 (R u27 Z1239 27) 57),(R u107 Z2213 107),Z3318⟩,⟨(R (R u76 Z615 76) u108 108),Z1527,Z2411,Z3905⟩,⟨Z900,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z4039⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2977 121)⟩,⟨(R u1 Z408 1),Z1336,(R u101 Z2317 101),Z3505⟩,⟨Z715,Z1547,(R Z2483 u108 108),Z3952⟩,⟨Z932,Z1757,Z2770,Z4077⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R u100 Z2050 100),(R u121 Z3132 121)⟩,⟨(R Z480 u12 12),Z1447,Z2348,Z3641⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1570 15) 27),(R (R Z2566 u58 58) u178 178),Z3992⟩,⟨(R Z986 u91 91),(R u100 Z1856 100),Z2826,Z4101⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z1206 u56 56),(R u121 Z2109 121),(R Z3208 u128 128)⟩,⟨Z504,Z1506,Z2374,Z3810⟩,⟨(R Z827 u79 79),Z1634,(R (R Z2618 u59 59) u179 179),Z4016⟩,⟨Z1036,(R u101 Z1894 101),(R u120 Z2897 120),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R u101 Z1940 101),(R u121 Z2934 121)⟩,⟨(R Z323 u5 5),(R u57 (R u27 Z1251 27) 57),(R (R u107 Z2218 107) u108 108),Z3327⟩,⟨(R u15 Z621 15),Z1533,(R u107 Z2420 107),Z3911⟩,⟨Z904,Z1712,(R u100 Z2689 100),Z4044⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1131 21),(R u101 Z1999 101),(R u121 Z2981 121)⟩,⟨(R u65 Z443 65),Z1340,Z2329,Z3522⟩,⟨Z723,(R u27 Z1554 27),(R (R Z2487 u108 108) u128 128),Z3956⟩,⟨(R u27 Z941 27),(R (R Z1787 u36 36) u43 43),(R u120 Z2790 120),Z4085⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1169 85),(R u100 Z2055 100),(R u121 Z3144 121)⟩,⟨(R u76 Z488 76),(R u21 Z1462 21),Z2359,Z3651⟩,⟨Z791,Z1583,Z2589,Z4000⟩,⟨Z993,(R (R u100 Z1866 100) u108 108),(R u120 Z2838 120),Z4117⟩⟩,⟨⟨(R u100 Z183 100),(R u120 Z1218 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1512,Z2379,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),Z1646,Z2643,Z4021⟩,⟨Z1040,(R u101 Z1901 101),(R (R u120 Z2907 120) u128 128),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨Z363,Z1288,(R u107 Z2222 107),Z3378⟩,⟨(R (R Z668 u69 69) u79 79),Z1539,Z2444,Z3941⟩,⟨Z923,(R Z1735 u36 36),(R u37 (R u21 Z2716 21) 37),Z4065⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),Z2020,(R u121 (R u107 Z3039 107) 121)⟩,⟨Z459,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2335,Z3547⟩,⟨(R u15 Z730 15),(R u27 (R u15 Z1559 15) 27),Z2537,Z3982⟩,⟨(R u27 Z954 27),(R u107 (R u100 Z1800 100) 107),(R u120 Z2794 120),Z4089⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z496 76),(R u85 Z1482 85),Z2366,Z3668⟩,⟨(R u76 Z814 76),Z1606,Z2593,Z4004⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1874 37),(R u120 Z2842 120),Z4123⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u120 Z1223 120),Z2161,Z3257⟩,⟨(R u76 Z592 76),Z1516,Z2385,Z3868⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),Z2647,Z4027⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128),Z4158⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨Z402,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3488⟩,⟨(R Z693 u142 142),Z1543,(R (R Z2459 u64 64) u176 176),Z3946⟩,⟨Z927,(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z4071⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),(R u120 (R u100 Z2043 100) 120),(R u57 Z3112 57)⟩,⟨Z476,(R u76 Z1432 76),Z2342,Z3613⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1563 15),Z2560,Z3988⟩,⟨Z969,(R u107 Z1811 107),Z2804,Z4093⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1194,(R u121 Z2096 121),Z3204⟩,⟨(R u76 Z500 76),Z1500,Z2370,Z3694⟩,⟨Z818,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2607,Z4008⟩,⟨Z1018,(R u101 Z1889 101),(R u120 Z2888 120),Z4136⟩⟩,⟨⟨Z287,(R u120 Z1227 120),(R Z2167 u108 108),(R Z3261 u128 128)⟩,⟨(R u76 Z597 76),Z1520,(R u15 Z2392 15),Z3900⟩,⟨Z896,(R u37 (R u1 Z1666 1) 37),(R u60 Z2662 60),Z4033⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),(R u57 Z2926 57),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨(R Z297 u69 69),(R u57 Z1242 57),(R u107 Z2214 107),Z3321⟩,⟨(R (R u76 Z616 76) u108 108),Z1529,(R u107 Z2413 107),Z3907⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R u100 Z2683 100),Z4041⟩⟩,⟨⟨(R u1 Z44 1),Z1128,(R u101 Z1996 101),(R u121 Z2978 121)⟩,⟨(R u1 Z420 1),Z1337,(R u101 Z2320 101),Z3517⟩,⟨Z718,Z1550,(R (R Z2484 u108 108) u128 128),Z3953⟩,⟨Z933,Z1758,Z2771,Z4078⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),(R u120 Z2051 120),(R u121 Z3137 121)⟩,⟨(R Z481 u12 12),(R u21 Z1449 21),Z2351,Z3644⟩,⟨(R u15 Z785 15),(R u27 Z1571 27),(R (R Z2567 u58 58) u178 178),Z3995⟩,⟨(R Z988 u91 91),(R u100 Z1857 100),(R Z2829 u56 56),Z4102⟩⟩,⟨⟨(R u76 Z178 76),Z1213,Z2117,Z3209⟩,⟨Z505,Z1507,Z2375,Z3816⟩,⟨Z830,Z1635,(R (R Z2619 u59 59) u179 179),Z4017⟩,⟨Z1037,(R u101 Z1895 101),(R u120 Z2901 120),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨Z333,(R u121 Z1268 121),(R (R u107 Z2219 107) u108 108),Z3328⟩,⟨Z651,Z1536,(R u107 Z2425 107),Z3913⟩,⟨Z906,Z1729,(R u120 (R u100 Z2692 100) 120),Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1132 21),(R u101 Z2000 101),(R u121 Z2982 121)⟩,⟨(R u65 Z449 65),(R u27 Z1352 27),Z2330,Z3524⟩,⟨(R u15 Z725 15),(R u15 Z1556 15),Z2488,Z3959⟩,⟨Z943,(R u107 (R u100 Z1796 100) 107),(R u120 Z2791 120),Z4086⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R u120 (R u100 Z2056 100) 120),Z3158⟩,⟨(R u76 Z489 76),(R Z1470 u157 157),Z2361,Z3661⟩,⟨Z792,Z1588,Z2590,Z4001⟩,⟨Z1002,(R (R u100 Z1868 100) u108 108),(R u120 Z2839 120),Z4118⟩⟩,⟨⟨(R u76 Z184 76),Z1219,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1513,Z2380,Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,Z2644,Z4023⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨Z384,Z1293,Z2276,Z3384⟩,⟨(R Z669 u69 69),Z1540,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3942⟩,⟨Z924,(R u100 Z1749 100),(R u37 (R u21 Z2719 21) 37),Z4066⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2026,Z3105⟩,⟨Z465,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2339,Z3598⟩,⟨(R u15 Z731 15),(R u27 Z1560 27),Z2541,Z3983⟩,⟨(R u27 Z956 27),(R u100 Z1801 100),(R u120 Z2795 120),Z4090⟩⟩,⟨⟨Z139,Z1188,(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z497 76),(R u85 Z1487 85),Z2367,Z3670⟩,⟨(R u76 Z815 76),Z1620,Z2594,Z4005⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1878 37),Z2849,Z4133⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1224 120),(R Z2164 u108 108),(R Z3258 u128 128)⟩,⟨(R u76 Z593 76),Z1517,(R u15 Z2386 15),Z3870⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),(R u60 Z2649 60),Z4028⟩,⟨(R u85 Z1061 85),(R u37 Z1908 37),(R u57 Z2923 57),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3491⟩,⟨Z699,Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3947⟩,⟨Z929,(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z4072⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨Z477,(R u76 Z1434 76),Z2343,Z3632⟩,⟨Z777,(R u27 (R u15 Z1565 15) 27),(R (R Z2562 u58 58) u178 178),Z3989⟩,⟨Z972,(R u100 Z1845 100),Z2806,Z4094⟩⟩,⟨⟨(R u76 Z172 76),Z1196,(R u121 Z2100 121),(R Z3205 u128 128)⟩,⟨(R u76 Z501 76),Z1501,Z2371,Z3704⟩,⟨(R u76 Z820 76),(R (R Z1630 u64 64) u160 160),Z2613,Z4013⟩,⟨Z1019,(R u101 Z1890 101),(R u120 Z2889 120),Z4139⟩⟩,⟨⟨Z288,(R u120 Z1228 120),Z2168,(R Z3262 u128 128)⟩,⟨(R u76 Z602 76),Z1521,(R u15 Z2398 15),Z3901⟩,⟨Z897,(R u37 (R u1 Z1672 1) 37),(R u120 Z2674 120),Z4035⟩,⟨(R u85 Z1066 85),(R u101 Z1932 101),(R u57 Z2927 57),(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
