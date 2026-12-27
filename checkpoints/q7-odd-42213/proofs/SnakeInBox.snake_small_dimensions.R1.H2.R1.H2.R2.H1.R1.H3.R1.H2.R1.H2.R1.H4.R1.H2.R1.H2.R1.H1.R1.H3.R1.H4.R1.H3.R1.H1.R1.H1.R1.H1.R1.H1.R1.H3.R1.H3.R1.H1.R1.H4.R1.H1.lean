import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 819750800968704134) (lf 1695949) (lf 132506789404841)) (node (node (lf 11745239183) (lf 2031736) (lf 11745239183) (lf 11745239183)) (lf 16040583343) (lf 1728595) (lf 1007715)) (node (lf 14429642899) (lf 34088551858198) (lf 4501428942933745877018) (lf 141304224751841)) (node (lf 999903581619568790) (lf 139100905906333) (lf 53332690051105) (lf 3326271))) (node (node (node (lf 9463472261) (lf 1376296) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 14832738501) (lf 68726792429645)) (node (lf 1543675923) (lf 91882494582086001678942224) (lf 50583239802948) (lf 1728691)) (node (lf 12416458903) (lf 136901614297269) (lf 53332555767885) (lf 3326211)) (node (lf 15100813469) (lf 4094042145) (lf 9445746397716005191840) (lf 3178845))) (node (node (node (lf 4764917767) (lf 136351656640566) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 16040730831) (lf 62129856897103)) (node (lf 46732801122323) (lf 11289668611578937106450) (lf 47834326425623) (lf 1153058410315055288)) (node (lf 972878685320413320) (lf 12819341499) (lf 121510733455517) (lf 3326235)) (node (lf 125905692598437) (lf 125907840311429) (lf 55531914428452) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 138552827412566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 62128917192781) (lf 62129655382064)) (node (lf 14295474325) (lf 32988905898004) (lf 136903762043093) (lf 68727664902236)) (node (lf 51131384569869) (lf 4094074909) (lf 9298167940976408625308) (lf 3309863)) (node (lf 56628540153895) (lf 127007486173319) (lf 60480052543526) (lf 92368640737296)))) (node (node (node (node (lf 1106053) (lf 136349911810076) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 1679437) (lf 136904835899561)) (node (lf 13892968591) (lf 3288719401) (lf 6107619411) (lf 811059)) (node (lf 12282159239) (lf 135802505339063) (lf 14832853147) (lf 141304157634784)) (node (lf 1318945) (lf 1135011022429847708) (lf 53332622934048) (lf 3293509))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 14832738445) (lf 13429788191944442740780)) (node (lf 3422740499) (lf 97318390276241) (lf 119311307530437) (lf 16712130743)) (node (lf 14564139159) (lf 12416622761) (lf 53332555702301) (lf 3178773)) (node (lf 29140078370853) (lf 4026925088) (lf 1859683) (lf 3293533))) (node (node (node (lf 13355786375) (lf 123159530176596) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 13893165199) (lf 1648378493358686254)) (node (lf 46732801122309) (lf 12550856883) (lf 47834259308566) (lf 8389615707)) (node (lf 12550643867) (lf 16845889723) (lf 123709890928797) (lf 3293473)) (node (lf 99517413499013) (lf 125358017388676) (lf 130307766132933) (lf 3342701))) (node (node (node (lf 9731907717) (lf 131956428636256) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 7583965201) (lf 141303419363505)) (node (lf 99516339626117) (lf 103915996881045) (lf 16711885015) (lf 141304224768237)) (node (lf 121506572230797) (lf 8389107741) (lf 1576312652513886286) (lf 3244331)) (node (lf 10846928735012546469894) (lf 5436399685) (lf 127008828350631) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 22542538801160) (lf 6241755205) (lf 1117024664621465768)) (node (lf 114908697043081) (lf 3288703017) (lf 14698586323) (lf 2023651)) (node (lf 14429642899) (lf 7010591510958326464662) (lf 9224371956933029675162) (lf 3187075)) (node (lf 1297089471455658000) (lf 4228309039) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 13221666949) (lf 138550545711156) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 5436465223) (lf 139104396091597)) (node (lf 12013723795) (lf 797232803100295312) (lf 119311307415701) (lf 1117028512710705334)) (node (lf 14563942537) (lf 1116994424628740264) (lf 68725718556701) (lf 3326229)) (node (lf 55528088969221) (lf 6778691653) (lf 15436906723) (lf 3277151))) (node (node (node (lf 13355901063) (lf 136353669906516) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 8781650092566125265038) (lf 131407143362735)) (node (lf 10537312403) (lf 1482805) (lf 122609976533143) (lf 16980599003)) (node (lf 981886983818403986) (lf 1548349) (lf 139103053717709) (lf 3227941)) (node (lf 810742502202318980) (lf 6912925767) (lf 1062977070778040484) (lf 3342703))) (node (node (node (lf 86321394720901) (lf 131956697071716) (lf 86321394720901) (lf 86321394720901)) (lf 4058562945784431820814) (lf 123709085573265) (lf 141303419314353)) (node (lf 7822230220957683957892) (lf 846776247694688404) (lf 16711950553) (lf 141304224522429)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 123710025162959) (lf 3178801)) (node (lf 96218610196615) (lf 5369282628) (lf 8781695141208057757862) (lf 136349106503696)))) (node (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 14027432133) (lf 62129722662989)) (node (lf 7674638256168252850316) (lf 3288670225) (lf 981902380739747986) (lf 2056403)) (node (lf 14429905047) (lf 9076653869361651826838) (lf 53332555816989) (lf 3252619)) (node (lf 1319057) (lf 105015844192430) (lf 141302345474209) (lf 3342667))) (node (node (node (lf 1543577607) (lf 123157516910646) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 7449731143) (lf 1080994217999302828)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 972894631594852500) (lf 141303956185273)) (node (lf 972865490509791368) (lf 4228341811) (lf 123709890978005) (lf 3277079)) (node (lf 10773348923201055662084) (lf 55531042021381) (lf 55531981545509) (lf 3162467))) (node (node (node (lf 2751537159) (lf 125358687682646) (lf 2751537159) (lf 2751537159)) (lf 12684992653) (lf 62128917192783) (lf 62129856716849)) (node (lf 117108525670547) (lf 270245118056103956) (lf 9076770979996205891734) (lf 2072701)) (node (lf 33537319477269) (lf 33539064504349) (lf 9298167940976811344076) (lf 3162407)) (node (lf 30239724216359) (lf 56630687883271) (lf 1892455) (lf 3277179))) (node (node (node (lf 95118293049477) (lf 138553901154406) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 132505178579089) (lf 8892402629997261095088)) (node (lf 1252030384766599174) (lf 34638307680279) (lf 6241869907) (lf 1153060609606779068)) (node (lf 14966841505) (lf 139100906021021) (lf 14967038159) (lf 3277107)) (node (lf 127004935774343) (lf 647245) (lf 132506789404901) (lf 98966515908636))))) (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 1794253) (lf 136904835915945)) (node (node (lf 13892722831) (lf 2064508) (lf 13892722831) (lf 13892722831)) (lf 16040452239) (lf 5839167571) (lf 1007699)) (node (lf 1237127) (lf 30239925518358) (lf 14967087323) (lf 141304224686305)) (node (lf 999903581619568782) (lf 851282596235411612) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 15906480325) (lf 68726792429613)) (node (lf 3422724115) (lf 97318524493969) (lf 50583239802900) (lf 1126035161941164210)) (node (lf 14563942551) (lf 12416639145) (lf 68725987057749) (lf 3350935)) (node (lf 123705863938193) (lf 4161241136) (lf 9445746397716005126304) (lf 3195229))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 14027448463) (lf 62129856897071)) (node (lf 29139004465157) (lf 12282405043) (lf 52232641372183) (lf 1121531562716496056)) (node (lf 1270064574820999186) (lf 12685107355) (lf 139103053766813) (lf 3178785)) (node (lf 99517145063557) (lf 125908377182341) (lf 59380406452260) (lf 3195245))) (node (node (node (lf 9731907719) (lf 1753174) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 53331750395921) (lf 141303419363565)) (node (lf 12147925125) (lf 101716973740197) (lf 14564384981) (lf 68727664902204)) (node (lf 103914386186389) (lf 8389107765) (lf 1826911) (lf 3326247)) (node (lf 56627600613383) (lf 127008023044231) (lf 56631426072614) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 5436448837) (lf 136905372803241)) (node (lf 927837190414786694) (lf 62125695688745) (lf 5839151123) (lf 679987)) (node (lf 14429642887) (lf 101717107859607) (lf 16846151899) (lf 141304157569248)) (node (lf 2214830097) (lf 1135011022027194524) (lf 53332622835744) (lf 3342661))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 15906480269) (lf 139104396091621)) (node (lf 3025491222364862709779) (lf 132503030833321) (lf 121510330785989) (lf 16577781975)) (node (lf 12416458901) (lf 136901614280873) (lf 68725987057693) (lf 3227925)) (node (lf 55528357437477) (lf 1613893) (lf 6913040483) (lf 3342685))) (node (node (node (lf 11208351879) (lf 125358553464916) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 16040845519) (lf 132507192058063)) (node (lf 10182836931262867980292) (lf 12282388627) (lf 51682885550102) (lf 8389615675)) (node (lf 14698127515) (lf 12550824091) (lf 139103322218701) (lf 3326241)) (node (lf 125906229502117) (lf 1630279) (lf 128108474179749) (lf 3211631))) (node (node (node (lf 11342520453) (lf 138553498501216) (lf 11342520453) (lf 11342520453)) (lf 7449468967) (lf 62128917192721) (lf 141303419347153)) (node (lf 117108525670533) (lf 846777897163571364) (lf 136904298930389) (lf 141304224768221)) (node (lf 121508719763613) (lf 33538661785629) (lf 1576312102422495310) (lf 3260715)) (node (lf 10847144907794660253702) (lf 4765294601) (lf 131407143297191) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (lf 26391030841352) (lf 7315497029) (lf 1117024664621449384)) (node (lf 6493974569610265067656) (lf 62125695672361) (lf 14295916691) (lf 2023635)) (node (lf 118209782145171) (lf 9076653869361651925158) (lf 1810525) (lf 3195139)) (node (lf 1319069) (lf 1432179320012849198) (lf 141302345490593) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1474612) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 6376005711) (lf 139104396091565)) (node (lf 14161207443) (lf 1080961229026328744) (lf 121510330671253) (lf 2039929)) (node (lf 14564139169) (lf 4228358203) (lf 68725718491165) (lf 3162391)) (node (lf 29140078338053) (lf 5704818693) (lf 1876069) (lf 3293535))) (node (node (node (lf 13356032135) (lf 138552693194836) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 1712209) (lf 131957436039342)) (node (lf 12147925139) (lf 33538661834789) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 1286173) (lf 4094124085) (lf 121510330736797) (lf 3260709)) (node (lf 1026915284316102788) (lf 5839052807) (lf 1044961022799544484) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 138553766936676) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 132505178595473) (lf 141303419117745)) (node (lf 1237015) (lf 846777897163456660) (lf 1117015867454570708) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 15101321431) (lf 3244337)) (node (lf 127005338443943) (lf 4698177544) (lf 9076843046387410583718) (lf 138548129792016)))) (node (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 128105521160359) (lf 14832771277) (lf 62129722662957)) (node (lf 7674638256168252850312) (lf 7583703081) (lf 1744981) (lf 2056371)) (node (lf 118209782145159) (lf 9076653868811560468630) (lf 68725718605909) (lf 3260675)) (node (lf 1843361) (lf 4228358193) (lf 123709622460577) (lf 3178833))) (node (node (node (lf 2617319431) (lf 125356540198966) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 7449862223) (lf 1135039063399170220)) (node (lf 1220629) (lf 3557187603) (lf 990909030104334484) (lf 141303956054201)) (node (lf 972878685320429716) (lf 4228341787) (lf 139103322218715) (lf 3293463)) (node (lf 10773348927599370608644) (lf 11953940565911115702276) (lf 59930162274341) (lf 3228003))) (node (node (node (lf 1140924421) (lf 126458199326806) (lf 1140924421) (lf 1140924421)) (lf 15906349229) (lf 53331750412305) (lf 62129789829200)) (node (lf 117110136283283) (lf 32988906012708) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 51129505521685) (lf 68723570860085) (lf 9298167940976811344028) (lf 3211559)) (node (lf 25841275035655) (lf 12027736550504854511622) (lf 56631493189671) (lf 3309947))) (node (node (node (lf 918828891648401540) (lf 1884262) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419407) (lf 132506252353681) (lf 9445818464107209818288)) (node (lf 1252047976952643590) (lf 30239992635415) (lf 8255152219) (lf 1139548160517701820)) (node (lf 10403111055) (lf 103915996946589) (lf 1008928926708973774) (lf 3326269)) (node (lf 127005875364007) (lf 745549) (lf 136904835916005) (lf 100066027552796))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 1035927981531652230) (lf 1794255) (lf 136905372803301)) (node (lf 11745222791) (lf 8781505959783715618958) (lf 6107603027) (lf 1007667)) (node (lf 1499287) (lf 34088551759894) (lf 14832853203) (lf 141303956250849)) (node (lf 999903581619536014) (lf 1135011022429913260) (lf 53332555735073) (lf 3178821))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 13758931085) (lf 13429734148748914294828)) (node (lf 5570207763) (lf 132503030849705) (lf 46734747664404) (lf 16712130791)) (node (lf 12416376969) (lf 136901614297257) (lf 53332555767837) (lf 3178761)) (node (lf 15100813457) (lf 4161241120) (lf 9445746397715736690848) (lf 3244381))) (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 14966972615) (lf 1648379043718676558)) (node (lf 46731190509573) (lf 12550840499) (lf 51682885648454) (lf 1153058409375531192)) (node (lf 1270064576834273307) (lf 16845873339) (lf 123709890928845) (lf 3211553)) (node (lf 125906229469349) (lf 125358554316997) (lf 128108474425509) (lf 3244397))) (node (node (node (lf 92918464454791) (lf 125359358771296) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 7584096337) (lf 132507192107217)) (node (lf 14295408773) (lf 103915996995749) (lf 136904298930391) (lf 68727664771132)) (node (lf 121506572230805) (lf 4094009373) (lf 53332690034775) (lf 3162411)) (node (lf 56628540203047) (lf 117661570228358) (lf 60480052314150) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 1277980) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 6241787981) (lf 1080992019110461608)) (node (lf 2951695242168969052168) (lf 3288719377) (lf 12470404365078758055954) (lf 67076786634802)) (node (lf 14429905047) (lf 105015642841255) (lf 14967070875) (lf 141303889133792)) (node (lf 6509830173) (lf 1564735) (lf 53332488618016) (lf 3211591))) (node (node (node (lf 13221601413) (lf 131953475846196) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 8707854109071898083468) (lf 132507057823949)) (node (lf 10134659219) (lf 132503030833297) (lf 117112149942421) (lf 16577781943)) (node (lf 14563942549) (lf 16711622837) (lf 68725718556749) (lf 3277077)) (node (lf 29139809902597) (lf 5704884293) (lf 194620404039779) (lf 3211615))) (node (node (node (lf 13355835527) (lf 126458065109076) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 14966972559) (lf 132507192058031)) (node (lf 10182981046450943836164) (lf 12550824083) (lf 119311441649815) (lf 8255135803)) (node (lf 12550627475) (lf 16845856923) (lf 123709890863261) (lf 3178789)) (node (lf 125905692565637) (lf 5839118407) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 11342585993) (lf 1835104) (lf 11342585993) (lf 11342585993)) (lf 4228243471) (lf 101553901350691461298487312) (lf 141303419347121)) (node (lf 117110136348821) (lf 846777897163571348) (lf 15101272277) (lf 141304224653533)) (node (lf 121506572181645) (lf 68723570810925) (lf 123710025195735) (lf 3309867)) (node (lf 10847144912193109417990) (lf 5436399625) (lf 9076870068535266394310) (lf 126453501706256)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 26391030824968) (lf 7315628109) (lf 1941613)) (node (lf 7674566190327676371080) (lf 3288702993) (lf 14698602707) (lf 2023603)) (node (lf 12282159239) (lf 9076653869361651925142) (lf 53332555817045) (lf 3219847)) (node (lf 10805813393) (lf 12819325111) (lf 123709890961617) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 7449747535) (lf 139104127590605)) (node (lf 12013756563) (lf 1466419) (lf 990910679573217476) (lf 141303956300009)) (node (lf 14564139145) (lf 4094124083) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 55528894341157) (lf 6778560517) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 1736788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 6510223439) (lf 131407076245678)) (node (lf 14295408787) (lf 29140480991253) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 33537051025429) (lf 4094124061) (lf 139103053717661) (lf 3309861)) (node (lf 1026919682362613892) (lf 6912794631) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 1867876) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 132506252353741) (lf 9445818464107210014928)) (node (lf 47832446984211) (lf 1499191) (lf 1794139) (lf 1153060609606910172)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 15101321423) (lf 3326257)) (node (lf 100616656707719) (lf 5369282568) (lf 9076870068535266164902) (lf 1179664)))) (node (node (node (node (lf 4630814725) (lf 136350717116456) (lf 4630814725) (lf 4630814725)) (lf 128104447402121) (lf 15906513101) (lf 68727060930637)) (node (lf 7674638256168252833928) (lf 62125695639569) (lf 51132995624981) (lf 1859795)) (node (lf 12416376981) (lf 101717107974313) (lf 51133398294557) (lf 3293443)) (node (lf 15100813457) (lf 4228358177) (lf 9445746397716005191888) (lf 3293521))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 14027448519) (lf 1135037413527748780)) (node (lf 29139004465171) (lf 3959873587) (lf 990910679573102740) (lf 1153058410315186392)) (node (lf 972878684649324680) (lf 8254906427) (lf 123709890977949) (lf 3162395)) (node (lf 99517413531813) (lf 125908377247941) (lf 59380406698052) (lf 3309923))) (node (node (node (lf 2751537157) (lf 131955757547606) (lf 2751537157) (lf 2751537157)) (lf 15906218125) (lf 6510223437) (lf 62129789829168)) (node (lf 10537312389) (lf 32988906012692) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 51131384602653) (lf 68723570860061) (lf 9298167940976811278492) (lf 3227943)) (node (lf 56628003282983) (lf 127008023109831) (lf 61029808136231) (lf 3342715))) (node (node (node (lf 918828892453707908) (lf 138554572243056) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 1080987069898670284) (lf 9445818464106941382832)) (node (lf 1237139) (lf 34638307581975) (lf 6376087635) (lf 1153060608667254972)) (node (lf 855771900466610318) (lf 139100905971885) (lf 1843297) (lf 3277119)) (node (lf 127005338427527) (lf 745551) (lf 128108608659625) (lf 116558702215196))))) (node (node (node (node (node (lf 141838207991812) (lf 131951865233436) (lf 141838207991812) (lf 141838207991812)) (lf 1384489) (lf 14631420108) (lf 132506789388457)) (node (lf 13892706439) (lf 1450033) (lf 5704933395) (lf 811091)) (node (lf 1761431) (lf 105015777091751) (lf 16846135515) (lf 141304157634800)) (node (lf 999903581216882830) (lf 1135011022429913244) (lf 53332622934096) (lf 3227973))) (node (node (node (lf 13221568645) (lf 123157382692916) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 15906611405) (lf 13429788193594314162220)) (node (lf 1812127763) (lf 132503030849681) (lf 50583239688212) (lf 16712130775)) (node (lf 14563860617) (lf 16711622839) (lf 68725987057741) (lf 3211529)) (node (lf 1351717) (lf 4161142816) (lf 9445746396616225063072) (lf 3277149))) (node (node (node (lf 11208302727) (lf 117661971955796) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 16040714439) (lf 1648379043718479918)) (node (lf 46732801187861) (lf 12148170899) (lf 51682885648406) (lf 2056315)) (node (lf 10537361555) (lf 12819325083) (lf 139103322218709) (lf 3244321)) (node (lf 125905424130181) (lf 116561924366468) (lf 125909316706469) (lf 3309933))) (node (node (node (lf 11342520455) (lf 126458870415456) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 6510223377) (lf 141303419363537)) (node (lf 14295670933) (lf 103916265447589) (lf 15101272279) (lf 68726725247036)) (node (lf 103914386186381) (lf 8389107757) (lf 53332690001999) (lf 3195179)) (node (lf 56628540137479) (lf 126457663250566) (lf 128108608413863) (lf 117657408552976)))) (node (node (node (node (lf 9798992004) (lf 98967321215016) (lf 9798992004) (lf 9798992004)) (lf 26391030841380) (lf 7315529805) (lf 1117020816129425576)) (node (lf 114910844559503) (lf 7583703087) (lf 14430150867) (lf 2056439)) (node (lf 12282159251) (lf 100617327796375) (lf 14698569883) (lf 3162371)) (node (lf 6509830161) (lf 4228341815) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 11074183301) (lf 136351522422836) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 1695823) (lf 132507057823917)) (node (lf 12013707411) (lf 132503030800529) (lf 121510599237829) (lf 16577650871)) (node (lf 12416458889) (lf 16711622825) (lf 51132995575837) (lf 3293461)) (node (lf 55528894308389) (lf 6778626117) (lf 15504023779) (lf 3244383))) (node (node (node (lf 11208417415) (lf 131955623329876) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 16040714383) (lf 132507191861423)) (node (lf 10182981059645553156114) (lf 837769598330101906) (lf 122609976631495) (lf 1702428837122097210)) (node (lf 14698373275) (lf 9224227824150620029082) (lf 139103322218653) (lf 3195173)) (node (lf 125906229436549) (lf 6912860231) (lf 1062977070778040516) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 126459138850916) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449600047) (lf 132506252353743) (lf 141303419314385)) (node (lf 117110136283269) (lf 828761849185206420) (lf 16711885013) (lf 141304224653501)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 15101321435) (lf 3326251)) (node (lf 100617059377319) (lf 5436383241) (lf 9076870068535266394278) (lf 131951059927056)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 7315496973) (lf 68727060930661)) (node (lf 7674638247921714299016) (lf 7583703085) (lf 14430134419) (lf 2056419)) (node (lf 14429642887) (lf 9076626847213796245654) (lf 68725987057755) (lf 3227907)) (node (lf 15100813469) (lf 12819292335) (lf 123709890961569) (lf 3293515))) (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 6375989319) (lf 139104127590573)) (node (lf 14161240211) (lf 3691421747) (lf 990910679573217428) (lf 141303956299961)) (node (lf 828750302433935496) (lf 8254890043) (lf 105181121517887267174711324) (lf 3227927)) (node (lf 55528894275589) (lf 55531042086981) (lf 59930162520101) (lf 3342687))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 7583965263) (lf 1974385)) (node (lf 99516339626131) (lf 33538661720085) (lf 9076798002144061571222) (lf 138555311210682)) (node (lf 51131384569883) (lf 8389107771) (lf 139103053652125) (lf 3326245)) (node (lf 1368103) (lf 56630687948871) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 131956831289446) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 123709085556881) (lf 9445818464107210014896)) (node (lf 47832446984199) (lf 34638307680295) (lf 6376104027) (lf 1153060609606910140)) (node (lf 10805764239) (lf 139100906021045) (lf 14967070935) (lf 3227955)) (node (lf 127005875314855) (lf 5369266184) (lf 9076870067985174806694) (lf 92369446043676)))) (node (node (node (node (lf 2508919334607006007301) (lf 138549740404776) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716168319113) (lf 14027432077) (lf 68727060930605)) (node (lf 1204243) (lf 7583703057) (lf 51132995510293) (lf 1859763)) (node (lf 10805764233) (lf 12416639157) (lf 68725718605853) (lf 3318163)) (node (lf 10805813393) (lf 4228259873) (lf 8302034753247350751392) (lf 3277139))) (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 14966989007) (lf 1957999)) (node (lf 46731190509587) (lf 3691405331) (lf 1761367) (lf 1153058410315186360)) (node (lf 972878685320429704) (lf 4501284810151336230938) (lf 139103053766869) (lf 3195163)) (node (lf 95119098552453) (lf 117111747289221) (lf 59380406698020) (lf 3342691))) (node (node (node (lf 2751602697) (lf 136353804124246) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 7583965261) (lf 62129789599792)) (node (lf 12147990677) (lf 29140413874196) (lf 123709622509781) (lf 68726792364093)) (node (lf 51131384569877) (lf 4094074925) (lf 9298154428528259072156) (lf 3260711)) (node (lf 30239321546759) (lf 118211393151111) (lf 60480052543558) (lf 85771570872336))) (node (node (node (lf 9731956871) (lf 1966192) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (lf 12282159251) (lf 34088551858214) (lf 8255168603) (lf 141304224751857)) (node (lf 999887088542466190) (lf 139100905971869) (lf 53332690051153) (lf 3309887)) (node (lf 127005875298439) (lf 181425459019852) (lf 136905372803303) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1312442c3d10989 0xc62443c3d70ace 0xc52188c3110d2a 0x70c17943198586) (w 0x120c263488981d2 0x94c12a816e9117 0x1b8434184a0911b 0x185c1d885c2911f)) (q (w 0x224e212807a9123 0x22562f186890605 0x17ba44bc3d10995 0xf2244cc6950d3e) (w 0x12d425b862b0062 0x226e24886d10dea 0x101a44ec6850601 0x22862ba889f8ade))) (q (q (w 0x12da451c68b098d 0xc02452c6f50d32 0xb2c1cc48a7856e 0x120c25142cd859a) (w 0x34c071800e9153 0x22b6081800e9157 0x1a4c26d48af81fa 0x1f343af44d589aa)) (q (w 0x1d7e34786f489b7 0x177a458c19b027d 0x39c25b48b38b56 0x22de24184c4916b) (w 0x207245cc7d70f21 0x4e240ec329065a 0x1a1c2e048bb8336 0x22fe2b984d6917b)))) (q (q (q (w 0x2074407832f105d 0x1cfe3eb873e903b 0x1ff2417c73501f1 0xbb2460c7f901ce) (w 0x1cd407d48c38d2a 0x231e0c98136918b 0x9a6136826905fd 0x1bea464c19302fd)) (q (w 0xadc16f48cb8856 0x144c30a86fa919b 0x234615b82d8919f 0x218a469c2b90725) (w 0x39c41a48d58d4e 0x18ac37e48d79046 0x1c7e38f873a91b3 0x215239dc69b0ded))) (q (q (w 0x237641988db81ce 0x237e41680e7109d 0xffc3b687b50f2d 0x1aa436048e18466) (w 0x239616382ec91c7 0x1dbe11987230edd 0xc42473c48f096d 0x1a242e048e983ea)) (q (w 0x23b61bf86f891d7 0x1cda477c1930271 0x38441247378fa6 0x12da460c8c101be) (w 0xc8c41148f18aaa 0xc7c40848f3901e 0x1fea479c8f30652 0x8ea47ac7f70646))))) (q (q (q (q (w 0x18c437e48f78496 0x120c25248f98aae 0x23f61bf82ec91f7 0x1bf247fc6a10975) (w 0x68409c49018c2a 0x24162b984d49207 0xc5a483c32f1041 0x1be2484c6930d42)) (q (w 0xad418b490b8a26 0x1db63b68232921b 0x101a487c54f11d9 0x244e28189118842) (w 0x23f248ac6af062d 0x3fc00748fd8586 0x246642289178212 0x1b9a48dc1af05c1))) (q (q (w 0xadc16e491d8c2e 0x18f433c870a923f 0x248606a800e8c7b 0x244c25b492381ca) (w 0x1b5a489c9230972 0x135a492c2390a16 0x2092489c48f1226 0xcb44114825865a)) (q (w 0x1bac3514927864e 0x47408084b7059e 0x3a08ec48f1226 0x24a606e891381a2) (w 0x502495c1af05b5 0x108c31d492d81ba 0x24c6286857a925f 0x24ce0c2817d088a)))) (q (q (q (w 0xb7249ac36f05b5 0x22e43e549378d16 0xeac1f8493987fe 0x24f63e987169277) (w 0x18ea49fc0070ed2 0x25062e785d304ae 0x8ea4a1c6d70d45 0x1854330494586fa)) (q (w 0x25161bb8944928f 0x24f43c9494985da 0x20ba49ec3ff000e 0x1c5600387130e2a) (w 0x16fa417c2b705b5 0xb0c177494b8d02 0x52c2a18510929b 0x254631a85d0929f))) (q (q (w 0x8ea4a9c2b705fd 0x17024aac3790702 0xd1c1cc4957835e 0x1c824acc18502fe) (w 0xb1c05c47218e46 0x944336892e8e47 0x7142e8822b0ba6 0x1a1c2de466d8656)) (q (w 0x8ea4aec4a112b7 0xbbc176839504a6 0x1a8a4afc2c30632 0x35c47249618592) (w 0x258e444800f11cb 0x8ea4b2c1af041d 0x31c25149678592 0xd8c16e49698a4a)))))) (q (q (q (q (q (w 0x20ec30b883e92d7 0x25be232858c92db 0x8024b8c44507c9 0xea210cc2730432) (w 0xa6c109497386c6 0x25de23283f492eb 0x135a4bcc61f0dc5 0xec4253497b8aee)) (q (w 0x25fe1d884a092fb 0x1a4c0c4530b19 0x60238bc7190e2e 0xcc0e847198292) (w 0x26161d8883a9307 0xc524c3c4130dc1 0x262e0fd898992ce 0x1a8a4c6c2c305d5))) (q (q (w 0x8ec4c582c90692 0xb1c007434983f6 0x26460f9823a931f 0x263249fc93f0465) (w 0x108c1e349938396 0x17442e98027132b 0x25324cbc1c50cda 0x119c2c649998642)) (q (w 0x69c1d585d29337 0x267e23283f0933b 0x16f23b4c7690465 0x1e4c1ff49a18d02) (w 0xdec1ba823a8f27 0xbb40e1898e9347 0x1a0c37249a585e6 0xfc24d4c4a1134f)))) (q (q (q (w 0x1bfc43f49ab8762 0x1a6c17849ad9106 0x26c60a58510935f 0x25924d9c4651355) (w 0xbc17649b58536 0x26e612982ec936f 0xb3a4ddc52512dd 0xc844c640b5816a)) (q (w 0x26fe31b85d0937b 0x1a4e0c5210941 0x258a387c7110e1e 0x149425147118656) (w 0x270e292858892c7 0x12824e2c5630b11 0xadc18149c78756 0x2ec28984b69393))) (q (q (w 0x8ec37489609397 0x273e232885c939b 0x7cc19589451349 0x804161894893a3) (w 0x274e1e185d29293 0xb1c00781cf0c79 0x18f635f82ed05e6 0x1c460f989a30e21)) (q (w 0x8424eac3630dc5 0x3cc49949d7835e 0x276617f8303071a 0x1b924edc0750131) (w 0x277e16e89dd8d0a 0x273a39ec7d50e79 0xad418a49cf87ba 0x278e156809893c3))))) (q (q (q (q (w 0x1b5a4f2c3c30979 0x279e34c8349046e 0x3644f4c1470171 0x27b61b486e693d7) (w 0x1b0c4f7c32d1065 0x179c35284ef13e3 0x26c03b847c93e7 0x26a4fac19f0126)) (q (w 0x15c02f87f50332 0x26b441089f792ee 0xf2c4e8894904e6 0x13a41f28449087a) (w 0x22ac2f386a50d86 0x67c04d494980a6 0x15c02f83890fe6 0x8e413989770c7a))) (q (q (w 0x15f4100881f046a 0x6344dd49d19156 0x2744388880b13f3 0x179c02983cb0d4a) (w 0x1c464d688530bd6 0xc6435180ff0931 0x94c11d8341068a 0xb0c0fd899905da)) (q (w 0x20cc45589490e22 0x1004202843d0892 0x27bc36184e907ca 0x17a42f380530d4a) (w 0x27bc35f471193e6 0x1c462f386a50e22 0x22a24a4c0b70931 0x27ce06389d18a4a)))) (q (q (q (w 0x21842ac81731016 0x1b4c1a2834d10a6 0x13a436148618afa 0xc9c2f386a513f7) (w 0x27fe02c897693fb 0x2182500c105026d 0x126435183490246 0x744164800b005e)) (q (w 0x173c2e9862f0476 0x21cc1f883ab1282 0xb442f483cb1356 0x1a9436181fb0e22) (w 0x280e0fb83270bce 0xb4502c0690129 0x280c23289ac940f 0x14c1f284050802))) (q (q (w 0x12644e64a0393fa 0xcc00585d1137e 0x1a8a1e2c3c5078e 0xb2400589cd8932) (w 0x1ba431b823b03a2 0x200a374c5cf0ba6 0x201a504c85913e6 0x25da505c9f31366)) (q (w 0x21743f38a0d80be 0x28460c98a0a941f 0x28444388a0d0fd5 0xd41258097141e) (w 0x283a508c12d0262 0x1e40398a091416 0x48c41083491422 0x1bfc3618449087a))))))) (q (q (q (q (q (q (w 0x280c20083c50dd2 0xb440fd83cb064e 0xf94202800b0932 0x17a438881f713fa) (w 0x48e02986a50bce 0x282c1a4ca0f1029 0x8ec03c80731412 0x4dc18786a310c2)) (q (w 0x1ce19380210052 0x1a8c186830f1265 0x255449481750dd6 0x282c504430f80a6) (w 0x28141a4830f0dd7 0x2c24c812300e6 0x1bfc224843d0afa 0x280c20083c50dd2))) (q (q (w 0x14c1f284050796 0xb440fb81fb13fa 0x1a942f385e90e22 0x273c4d5885880e7) (w 0x51c46441238796 0x245c00781230dd6 0x1bfc1e286e900e6 0x10040fd82d11406)) (q (w 0xf942248445080a 0x7dc2f489fd00a6 0x179c35283cb0e22 0xa6c4b2884a80e7) (w 0x1bfc1e2884f0dd2 0x101403988531026 0x75c4fe83e50802 0x7dc0fd82d100a6)))) (q (q (q (w 0x1a942f385e90e22 0xc9c2f386a50d7e 0x48e27786c280e7 0x179c352832700e6) (w 0xc3e4c185ce80e7 0x174a1a4c63512a2 0xb3c00581d1078e 0xd2420386d10d46)) (q (w 0xf1424a8406878b 0x26cc43a43498692 0xd241e589ad078b 0x8d411c86bd023a) (w 0x1b0c19780530402 0x47442a82d109d2 0x14c10082390d7a 0xb4427486c3065e))) (q (q (w 0x17a42f386a507ba 0x26a08ec0730e22 0x1bfc33e46e980da 0x211415b89d88dd7) (w 0x25a40c9880c90c3 0x48c42a88610906 0x179c35281d7065e 0x218c03987110afa)) (q (w 0x208413989f68e23 0xf2c4d687110402 0xf94224843d00e6 0x28343fa471180a6) (w 0x2084375809b10fe 0xcbc10c8133026a 0x112438886bf0d7a 0x1a9408e83e5087a))))) (q (q (q (q (w 0x17ac2f380530796 0x52c0b9407380e6 0x1ce0398882823b 0xea2099c14702f9) (w 0xcbc36242198536 0xdbc06382dc8dd7 0x218602b83f48e23 0x1fd44a8c06d1041)) (q (w 0xc344e649b38282 0x64c4648933028e 0x1b5c4a486a2861b 0x24cc0bf8347016a) (w 0x14ac0c685889293 0x273e1978122939b 0x250a4ecc48f09ad 0xd2c3514943859e))) (q (q (w 0x13444b8434b869a 0x134614c83a8869b 0x25c61b181990fea 0x24cc4fbc0f30991) (w 0x1a8a4fec3cb10c6 0x61405a84cf124a 0x2d611c810702fa 0x12044a1840507c9)) (q (w 0x2d449989fd01fa 0xb442be85e900a6 0x133e13c827b0472 0x2084267818912e1) (w 0x1a94193832f0402 0x133e03986d900a6 0x3cc40681931291 0x1b641e584c90e22)))) (q (q (q (w 0x2154431848305a2 0x15f4492c845056e 0xc344b4880c9287 0x15f42f4810513ce) (w 0x215443184830db2 0x101422284491286 0x48c36184e907ca 0x179c02986a5099e)) (q (w 0x1eb2186c0730bd2 0x133e2b583ff1172 0xe1245cc0711409 0x15c4bb49438686) (w 0x25c613d808a9293 0xea24f3c6830989 0xcb436149fd853e 0x1a9427489f09407))) (q (q (w 0x27ba4f8c30d0bce 0xc344194a09861a 0x282e1298388861b 0x2152506c52b12dd) (w 0x1a942f38a090246 0x724139863c941f 0xb1c161800f0402 0x18f64d282f305da)) (q (w 0x19e44d2c6150dcd 0x9cc1a886d90e16 0x10f431e8a0f0a46 0x22ac4f883e50802) (w 0x15f436c8a09061a 0x1a9402985e70bd6 0xabc3744a1180e6 0x262c05984988dd3)))))) (q (q (q (q (q (w 0x8ec1a283410d46 0x1a94161899904a6 0x6643fa40b38bd2 0x28564bf88749427) (w 0x148c4318a178906 0x28440598201132e 0x101421e863d141e 0xc3445583e50802)) (q (w 0x1a944f88a090246 0x17ac2f485e700a6 0x2ce03986d90afa 0xc361c382370715) (w 0x1a94100832f0d7d 0xe1e05985e700a6 0x1afa1c5c1050629 0x179c35285eb864e))) (q (q (w 0x13bc35e463d8166 0xcb44928832932f 0xf9420284450d7e 0x9ec4cb86bd09d2) (w 0x1cc059863d070e 0x179c02986a50afa 0x13c435e40738bd2 0x1a9435e40b390da)) (q (w 0x179c35280b2870f 0x174443a40b380e6 0xea40c480b48c7b 0xd8c168840107ca) (w 0xa6c19387011106 0x13c4361832f1042 0x174205ac70510fe 0x249631d89411306)))) (q (q (q (w 0x9e44da8875016a 0x804410823504f6 0x75c3618327065e 0x1c1443f870100a6) (w 0x179c35284f105a2 0x2cc039886d0bd2 0x2d62788a028167 0x167a2f4c3ab0979)) (q (w 0x2d441949f1887a 0x179c35280b31413 0x1982059c07310da 0x123c25c4a0f88d2) (w 0x2866298897e9423 0x1b921c5c3270715 0x1a242df4a1b8a62 0x14c44544a1d85be))) (q (q (w 0x1b0a510c0c7143f 0x1a1c2ef4a2389c2 0xbaa513c4c9144b 0x94437b869b0496) (w 0x28ae040809a9453 0x1b02516c5310945 0x1c1435f4a2f89d6 0x17ca518c6a50bfe)) (q (w 0x28ce35285fb0b5e 0x26f251ac57109a5 0x134a4dbc2c3136e 0x3a51bc4950ada) (w 0x164426c4a398226 0xeac2ea459189ba 0x28f62d585e09477 0x28fe0288053062d))))) (q (q (q (q (w 0x5d2520c4470ca5 0x1a1c2f14a4384aa 0x291e2d785ee948b 0x242418a82790405) (w 0x7842f24a498d42 0x2936023813e9497 0x38c0a0802505dd 0x294630a86f6949f)) (q (w 0x169a529c5730b49 0x185c3714a558a9a 0x29661e585f694af 0x179e26c85e7062d) (w 0x296e09f80230275 0x1b0a52ec0e5096d 0x282a52fc6a50bf6 0x282e17782ed0682))) (q (q (w 0xfda530c0df05e5 0xa12531c05f08d2 0x29442e142858102 0xbcc17681a70d36) (w 0x29961e585f294a3 0x1322533c1fb0625 0x5240b94a69948a 0x1f404c806e94d7)) (q (w 0x29b631586f680df 0x29be426848310b5 0x23da538c3d10991 0x1242f948f784ea) (w 0x29d607384b894e7 0xbba53bc69f05d5 0x123c53a4a798d3e 0x1c86390800694f7)))) (q (q (q (w 0xc5a53ec05f07ed 0xa743fa4a7f83fe 0xf442f24a8190fe 0x2a1604081849507) (w 0xc5a543c1cf05dd 0x2a26161831904f2 0x2a2e34786d30476 0xbba546c6ad0631)) (q (w 0x16640a049b99372 0xc4413d8184951f 0xac0ba4a91872e 0x2a562d585e29527) (w 0x92c1594a9787a2 0x257e544895e9533 0x12da54dc6c70d45 0x31c5164a9d8a8e))) (q (q (w 0x2a862d785ec953f 0x4ea551c0270971 0x1a5c2ea4aa5820a 0x21ca554c6f5154f) (w 0x9540e94aab8762 0xb44494aad8056 0x25c602589709127 0x29ea511c6a71445)) (q (w 0xc844db4a7b89c6 0xe2e354838a936f 0x28a245cc19f1171 0x1ab44c54a2986fa) (w 0x29263498a489317 0x1a469c2b711a5 0x1c4c003471d8e3a 0x1e38d80068e27)))))))) (q (q (q (q (q (q (q (w 0x8ca38dc7650465 0x1dac11947658ece 0x1d9e3bb82c08467 0xffa160c7790581) (w 0x1e441ff476b8f1e 0x1de63ca83fe8eef 0xffa3c7c79707fd 0x1e7c24643ff8f32)) (q (w 0x1e463dd85ac891b 0x16b23cac7bf0b59 0x1ee42d647978f7a 0x1e663ec86ce8b5b) (w 0x1b3a3cfc7dd0d9d 0x1f5439946cf8fb6 0x1d663ea87588e67 0x1daa38dc7d50e35))) (q (q (w 0x1f542d6476b8faa 0x1d3e3eb874e8b5b 0x1f0a3d1c7d70f45 0x1f5c38947b98fae) (w 0x1d963eb87648e27 0x1caa3bbc7d70eed 0x1f4c3a8472b8fa6 0x1d763e9875c8ea3)) (q (w 0x1d9a3c3c7d30f0d 0x1f4c3c847678fa6 0x1d4e3e687528f23 0x8ca003c7cd000d) (w 0x1f343bc42338f9a 0x1cbe3da872e8ef3 0x1e223a4c7b50e91 0x1ed43ce47898f6a)))) (q (q (q (w 0x1ea63da87a88f3b 0x1c723d9c7b50f65 0x1ed43c7471d8f6a 0x1e063c187808f1f) (w 0x1d023abc7830ead 0x1e0c3b147418f06 0x1cc63c187308ec7 0x1d2a3bdc7830ef5)) (q (w 0x1e0c3ba474b8f06 0x1e0e4c583108eeb 0x19b23dac4031135 0x6bc50e466d8c12) (w 0x1b9c30a85d48f77 0x12e4289869d0f7b 0x6bc2e147bf897a 0x6bc47582da8f87))) (q (q (w 0xd841b1880a8f9b 0xaec15c893e8fa7 0xb8416e81ad0fab 0x26e401281d28faf) (w 0xd841d447d985de 0x7dc35685f28fb7 0x18e412d86f88fbb 0x262e21186991137)) (q (w 0x151c45284b7097a 0x71416382ee943b 0x2ac606384a4955f 0x283a559c0e5001d) (w 0x1c5a55ac29f0c2e 0x131c265848b07a6 0x2ae61d88874956f 0xb0c55dc1c305dd))))) (q (q (q (q (w 0x226e44d86f4957b 0x22d455fc493001d 0x2b0e2aa86fc9583 0x24aa562c3ab0975) (w 0x24a563ca570d0a 0xbaa564c27504fe 0x2ab40ba4acb805e 0x121449e4acd85e6)) (q (w 0x11941fb4acf890e 0xbcc0d385c095a3 0x129c25080bb0d0e 0x2b5612b863895a7) (w 0x2b5e35384e10d81 0x2b660ee81e3127d 0xbb4017825703a5 0x1bf437c869b05d6))) (q (q (w 0x2b7602b809c95b7 0x2b7e22c846107fd 0x1bea053c0a70285 0x78451e4ae18d36) (w 0x1634467866095c7 0x2b9617e8212919f 0x1b442bb8495129d 0x125c08880b8929f)) (q (w 0x35e06b8147058e 0x18a2573c51507fd 0xc02574c78f0f8e 0x2ec2524aeb857e) (w 0x2bbe28a84a095db 0x1a32578c5131201 0x1a2c18045b98b72 0x2bd602b821495e7)))) (q (q (q (w 0x1b4c37c4af7834e 0x2bee212807c95f3 0x108c57ec0330791 0x2c060f085e295ff) (w 0x1554581c0ed096d 0x8542dd8660960b 0x2c260ef8302960f 0x1632585c6150cb5)) (q (w 0x185c2de4b0d88c2 0x2c4601683c8961f 0x3b40ba84bb084a 0x2c5615e868c9627) (w 0xd7458bc6cb0dc9 0x44408b800e86bb 0x28e608d8a389633 0x2c6e3b587c10c4d))) (q (q (w 0x6c2e14b1d8486 0x1e6e3b5879a963f 0xa12590c2430c4d 0xa1632681fb072e) (w 0xce619c87670ed1 0xc123b3c6890bc5 0x1b9a591c26304c2 0xedc4ae4b258482)) (q (w 0xd5c58b4b278c42 0x2cae02085e29653 0x99613282611479 0x177a51ec5ab0b7d) (w 0x2caa596c4370876 0x16ac2de4b2b807e 0x2c7e0d88b1e965f 0x2cc620884150b85)))))) (q (q (q (q (q (w 0x2cce178869b0df1 0x2c8459ac76f0f91 0x2ce620a85bc966f 0x1bd259dc5ab1655) (w 0x9043714b3d8c2a 0x16dc34642418c46 0x268437145b78db6 0x2d06019800e967f)) (q (w 0xffa5a1c0190421 0x90c5924b458826 0x2d1e0ff831a964b 0x170a5a4c1190635) (w 0x103c4ae4b4b834e 0x11cc04c4b4d8816 0x15543f94b4f8106 0x103c4474b518fbe))) (q (q (w 0x1f1c3124b538816 0x1b243724b558f1e 0xa24148876c96af 0x19340fd85ee96b3) (w 0x2d761c983a496b7 0x135a5afc77d0725 0x14025b0c6af1472 0x1214250415582aa)) (q (w 0x2d8e36986fa8a03 0x16ac57184390bc5 0x5dc04b4ae383c2 0x10841e44177813a) (w 0x36c5b2c4b70972 0x65404a4b678016 0x101404184730aba 0x2da636986f68abb)))) (q (q (q (w 0x12825b5c3ab07e5 0x6ac2e14b6d917a 0x2dc60ed821296df 0x244625b89110971) (w 0x12da577c48515dd 0x19825b9c48f09c2 0x10f423e4b758c2e 0x118e231858c96ef)) (q (w 0x26a25bcc4670b15 0x25725bdcad306a2 0xea24aec5230c2e 0x9f41004b7d86ce) (w 0x12e25bfc5f30bda 0x2b2c1764b8181b6 0x2e0e0f0820e9597 0x3a5c2c5070dad))) (q (q (w 0x92c0494b87892e 0x2e2e03b81749713 0x2e3615380810131 0xbc2533c39714cd) (w 0x10dc2c54b8f8966 0xe9a5c8c45507e2 0x18842de426584ca 0x108c1e44b93875e)) (q (w 0x2e5e596858a972b 0x2e661c881e505fd 0x177a5cdc1e70605 0x2e5c21ac4350862) (w 0x2e761e583f0972f 0x2625cfc7cb0c8d 0xea25d0c09b0042 0x2cc2f74ba3852a))))) (q (q (q (q (w 0xd36028834c8167 0x2e9635384e90d81 0x156e2b084030ab5 0x26404d802100f9) (w 0x270e0c689c28ac3 0xbb25d3c07d0139 0x9fc0454ba981be 0x1b025d5c18102fe)) (q (w 0x5b403e4bad8e02 0x26c12780290852 0x1c0c37a4029812a 0x93e2b184c482db) (w 0x10a627886a91759 0x1bd25d7c5470979 0x172444d4bb18c56 0x2dee1d88b7a9767))) (q (q (w 0xfca53fc6ad14fd 0x1241f34bb58762 0x139c08388be976f 0x29ce0238a72917f) (w 0x4f25dcc62d0bad 0x24725ddc317008e 0x43426b4bbd86c6 0x2f06232858a977f)) (q (w 0x3a5e1c0690281 0xf343c94bc580c6 0x2f2637f86c0978f 0x2f2e086890909b1) (w 0x2f3626b844507cd 0x1a9c24b8bcf89b2 0x664081813e97a3 0xf3c2ef4bd380c6)))) (q (q (q (w 0x42c09f43cf8c82 0x2f5e1a889a497ab 0x2f6601985cb03a5 0x2f6e09d80450281) (w 0x174a5eec1070275 0x26e40e94bdf94f2 0x1bea5f1c2ef17c3 0x22c0c24be58c6e)) (q (w 0x291652288848117 0x2f9e31781cb0ba1 0x1afa5f4c6a50d7d 0x17ba5f5c6a50bfe) (w 0xe2a5f6c5ed00e6 0x16bc2e84bef872e 0x115439883fe97e3 0x2fd630286be97e7))) (q (q (w 0x4da5fbc4831109 0x173a5fcc0dd00d2 0x12ea5fdc5fb0b5e 0x123c26c4bfd9682) (w 0x2fd637f8bf497ff 0x2fb2600c1d70621 0x300e35285fb0b5e 0x301635285fb0d7d)) (q (w 0x1d7e315875f17e9 0x2f62603c3ab0969 0xec42e04c099372 0x239a606c5ab1817) (w 0xdec4c94c0f89be 0x304608d8bfe9327 0x1292609c24d0125 0x15942c4495b92b6))))))) (q (q (q (q (q (q (w 0x149c4b74c158a2e 0xd9c59283a8982f 0x13dc27e84a29833 0x30762d786a29837) (w 0x135a563c363158d 0x96c1c44c1f820e 0x308e035892c9843 0xbcc17682c71681)) (q (w 0x25ba612c4bb1683 0x66c2d04c27831a 0x30ae27688b49853 0x30b619481c505e5) (w 0x24a617c3371629 0x15c44f84c31854e 0x30ce1b082dc93e3 0x30de15b8c35818e))) (q (q (w 0x136261cc46707ed 0x95c0e84c3b8d56 0x30fe2e684ba987b 0x4e2620c5550df5) (w 0x310e06e81750042 0x311626b844509b1 0x311e35384e109ad 0x2dca624c32d05d9)) (q (w 0x1b409b4c4b8aa2 0x13ac54e4c4d8332 0x12dc21084b8989f 0x314e326867898a3) (w 0xe9a62ac3630749 0x144c6144c578532 0x1a942ff86bc98b3 0x31762fd838698b7)))) (q (q (q (w 0x135a62fc5450979 0x1352269c4d300a2 0x134a630c11707be 0x318e353848f09c2) (w 0x17b40fe844b0ca5 0x18ac2e84c658be6 0x31a617385d098cf 0x2ebc34985c90d79)) (q (w 0x2ec3df4c6b914a 0x31b616d82dd034e 0x12f435086f105d9 0xadc6194c6f94ea) (w 0x31ce1ef84dc98e3 0x138c63ac0e111e1 0x142425b4c77891e 0x1a642694c798a1e))) (q (q (w 0x66c2d34c7b8d1e 0xb1c24b80b898fb 0x12da63fc10101a6 0x62c1d44c818926) (w 0x2da63158b689907 0x18ea642c57118c1 0x3cc09c4c8784ba 0x322e2d785d29913)) (q (w 0x12d4646c6990de9 0x25e2647c419083a 0x11a432f497986ce 0xcb43604c91853e) (w 0x325612d863a9927 0x1b0a64bc49509a5 0xa6c32f4c998c06 0x32761b186e69937))))) (q (q (q (q (w 0x60264fc36305b5 0xcbc3614ca1871a 0x328e353860309d2 0x272652c0e116e5) (w 0x2362653c47900ee 0x2ec48f4ca986fe 0x32b60d385d69957 0xe92657c18d0fb5)) (q (w 0x32ce1c68cb1831a 0x128265ac1070271 0x3cc1814cb78a46 0x39c27188e69973) (w 0x25ee24a897a91cf 0xc6a65dc3270d85 0x125426b4cbd871a 0x174c61e85ce997f))) (q (q (w 0x2eee0848bba987b 0x1f6a660c1a10275 0x63c1d44cc38316 0x331e38188d8998b) (w 0x191a664c6af0635 0x13bc3604ccb84d6 0x16f42898b3c999b 0x333e16a868c967b)) (q (w 0xf9a668c6ff0d7d 0xa6410a4cd380a6 0x335e1b187cc99ab 0xc5a66cc5470969) (w 0x39c1774cdb83ee 0x337e0cd813a99bb 0x338601380310279 0x1abc02380491795)))) (q (q (q (w 0x1aa419381229797 0x276635789d899c7 0x3342672c5630b3d 0x34c1774ce78bfe) (w 0x62409f4ce9838a 0x33b60d0813699d7 0x742677c75d03d9 0x1e743b04cf184aa)) (q (w 0xc741764cf388da 0xc740e2894c99eb 0x135c1f18b8699ef 0x3a5c3c6ab09aa) (w 0x28449f4cf981ba 0xbfc5cc8303071e 0x71416282ea99f7 0x1934152867699fb))) (q (q (w 0x8a267fc6fd12aa 0x1322680c1f3054a 0x13dc1ff4d038906 0x1ab44b04d05882a) (w 0x341e27586bc92c3 0x34262e782531305 0x236437a86970ba2 0x7a2685c6ff0c56)) (q (w 0x34362ef85e304d6 0x2d8a687c5af0fb9 0x1c82688c23b12aa 0x26a2689c0c10192) (w 0x36c3914d158a46 0x2f9411d47238926 0x2f961cb8395128a 0x8ea68bc34702a1)))))) (q (q (q (q (q (w 0x1bd412d8d198682 0x841114d1b8df2 0x1f5416e40218056 0x23be08188ee8fab) (w 0x1b9268ecd1702fd 0x13cc09d4d1f86da 0x348e1f485869a43 0xadc15d801d0e29)) (q (w 0x349624f82dd05c2 0x349e08684e709a9 0x6e2687c5fd1a1d 0x1c743a880f71612) (w 0x1e7a694c76d0ed2 0x91c3734d2b89fe 0x1322696c36d05b6 0x34be07b83030086))) (q (q (w 0x29d2698c48314e1 0x3bc55d4d3389de 0x34d608c83169577 0x2af618e80e31579) (w 0x2dea533c6ad14cd 0xda41d24d378a62 0x291e0fd8a469a73 0x34ee23d81a50135)) (q (w 0x239a69ec7011749 0x1a841774d3f8a8e 0x18541a886fa9a83 0x35161968ba49a87) (w 0x27ea6a3c4650cbd 0x16fa4fdc32d0d4e 0xcb46664d498c2e 0x48c34a8cdc9a97)))) (q (q (q (w 0x119c295858c9a9b 0x354629188a89a9f 0x31326a9c6250dc5 0x15c1084d558652) (w 0x24e649c86469aaf 0x17bc6acc44707c9 0x42403381369ab7 0x1a942ff81229abb)) (q (w 0x1aa419286c29abf 0x24061a889009ac3 0x358e215825d0c71 0x17aa586c5211619) (w 0xc9c21445eb8d52 0x35962a786f88853 0x17a26b3c6990975 0x1aa465d45e98176))) (q (q (w 0x35a61518a2a9977 0x10fc2d34d6b80da 0x35be20685369adb 0x1982523c6ad148d) (w 0x5026b8c415081a 0xd445784d7380d6 0x35d601983c695e3 0x311a643c42b190d)) (q (w 0x1a945f64c47891e 0x323e20d8c8e97db 0x30426bbc6a51839 0x1bfc3af4c118d5e) (w 0x34063008d008ebf 0x3532674c32919d1 0xc8c6ae4d4d865a 0x1ed629f87b49abb))))) (q (q (q (q (w 0x2f42593c52d164d 0x1ab42f34bd1801a 0x1576200855c8bcf 0x17d267fc60119fd) (w 0x33a22f8c5f10d22 0x124c5b345f5858e 0x2d362068b4c96cf 0x2d4a674c6051a15)) (q (w 0x6bc4664b538a5a 0x344c57384a09a17 0x117422a8059159e 0x2b9e06483f107e6) (w 0x35e628a852107fd 0x32a24abc5ab12ad 0x1a6461f4ca98a9e 0x30fe37c86fd1666))) (q (q (w 0x35ee076837f0aaa 0x1bf434c8aff0975 0x3b41bf88ed1666 0x2bc43e148ed8aaa) (w 0x5d2578c7cd12fe 0x358e37e8aff9ac6 0x25fa6bec1b705bd 0xc9435f4d7f8906)) (q (w 0x7841814d818d52 0x2ab40cb81749b07 0x33463058cd09b0b 0x1bf22d8c5b10d45) (w 0xc844714d878846 0x29d46048cdc9b13 0x39c36086930d2a 0x35d2604c4ef065a)))) (q (q (q (w 0x36362e88d8b8842 0x363e315875f0b9e 0x36462528d131af1 0x182c6c04d9392fe) (w 0xcc2e583c89b2b 0x36661e885de9b2f 0x12045624d9b8b56 0x1bf26cec4c507e2)) (q (w 0x128a6cfc63306fa 0xec0f44da18d0e 0x2ea61948ba89b47 0x3696006800901e1) (w 0x369e3bb87ad0ad1 0x1a1c1d786190b79 0x61c0c981508b7b 0xafc1814187830a))) (q (q (w 0x261c250461981ea 0x9ac32449878a5a 0x1c3c39480ca9b53 0x36b61948d209b57) (w 0xf3445b843307e9 0x36c611f81ba9b5f 0x2f0a6d9c74d0375 0x34c09d4bc381c6)) (q (w 0x2f8466e4db58202 0x252c52b4be181ce 0x35b42d0494b8c2e 0x36de29185869adb) (w 0x36e607a80f71b55 0x168a6ddc54f0df5 0x197a6dec4750a9a 0x2ba26dfc26104d6))))))))) (q (q (q (q (q (q (q (q (w 0x370632d865f0486 0x33d2246c4fd0919 0xd9c37244fd8586 0x370e3858ccc99eb) (w 0x5cc13f82591a31 0x9fe0c088c902e2 0xc0417f803f01f5 0x36c5578b669a33)) (q (w 0x11402484d4955f 0x15cc0888b869b8b 0x6740bf4dc78016 0x11dc23884069b93) (w 0x373634e84ba9b97 0x373e2c5840d0b11 0x374635386ff0d79 0x217a6e9c6091ac1))) (q (q (w 0x211a42fc4ef09c6 0x13bc427484789d2 0x365637f8d949bab 0x7aa6ebc0f3098d) (w 0x1e9a6ecc71d0ec2 0x37766b78ddb8ef2 0x211e359885f108d 0x17ba6efc899062d)) (q (w 0x37862d781f70bfa 0xc5a6f1c6550cf1 0x3444347869b03de 0x92c33c4d118df6) (w 0x1c743aa4de584ae 0x1d740f44de78372 0x1a9443d41e98ed2 0x37ae218893c9bd3)))) (q (q (q (w 0xe941d4838f16b1 0x11541e683f09bdb 0x1abc08984d69bdf 0x10846c34df1892e) (w 0x37ce0d782de9b0f 0x37d611480250449 0x5d26fbc69b0de9 0x17c26fcc25d04b6)) (q (w 0xc7c54449919322 0x2dc28781509513 0x42c6e281389bf7 0x276608689d89bfb) (w 0x37fe5c383e709a9 0xb6c16e80191bcd 0xf4c68987949bcf 0x8e41c14e0187a2))) (q (q (w 0x8cc5af4383846a 0x380e0da82da96bf 0x36aa702c31d1319 0x15943c94e078142) (w 0x7bc4b34e098ace 0xc943548311062a 0x14c406389de92cf 0x38c18f8a869c17)) (q (w 0x109c20e859e9c1b 0x383e1d6893c884f 0x224266dc6ad19b5 0x75c52c4e11835e) (w 0x37863568de094b3 0x852709c04907c9 0x14c2f64e15835e 0x2b40a04e178bde))))) (q (q (q (q (w 0x7844a94e19827e 0x387630f88e09c37 0x50270fc1e10425 0xf441f84e2181ca) (w 0x389601883c69c47 0x4da187c30f0ba1 0x3d42634e2781ba 0x38ae289858c9c53)) (q (w 0x22fa716c0d50275 0x13c5264e2f891e 0x38c6086813e949b 0x38ce161831f17c1) (w 0x26aa71ac7150991 0x13941f24e378796 0x151c2478a5c9c73 0x38f648484d69c77))) (q (q (w 0xc4271fc6811b31 0x2382720c323020a 0x3cc5384e438722 0x391e1b183a29c8b) (w 0x39261a9835f0edd 0x2b6615c82bb15b1 0x22fa725c36305c1 0x255a726c48f0d5e)) (q (w 0x1c4c4624e4f8762 0x29161e88a44918b 0x29a61ec80f714d1 0x2912728c5630b0d) (w 0x1d443b44e5383c2 0x1b2428d86e09cab 0x7843b382fe9caf 0x13645db81388ecf)))) (q (q (q (w 0x39660608714976f 0x238272dc76f0fa1 0x39c1764e5d8c86 0x39860d382e09cbf) (w 0x398e44286871b31 0x1282732c4650b0d 0xec44ae4e678906 0x39a6345888492bb)) (q (w 0x35fa735c1e1152d 0x296c5c34e6d8a26 0xf9a737c19b020e 0xa6c1d14e71809a) (w 0x39d61d884a49ce7 0x74273bc1a70ba9 0x145c2c34e79805e 0x2dee2918b7a9cf7))) (q (q (w 0xbfa73ec2b905b5 0x137c2cf4e7f857a 0x2cec38e4e818ae6 0x140628d85009d07) (w 0x1c745ac4e858762 0x6ac14882149d0f 0x1e6e3cd846c9d13 0x124c165810f13d5)) (q (w 0x6c41dc85c093d7 0x78c1ec8a949d17 0xfdc208858c952b 0x2ce42c64e8d88ba) (w 0x1c5a747c45d075e 0x1982748c76903be 0x13dc3704e938536 0xd6c3714e958d92)))))) (q (q (q (q (q (w 0x1441f24e978d96 0x16ac1d88b0e9d33 0x197c121865a9d37 0x50e0a1833e9d3b) (w 0x51274fc5210b19 0x1d943ad41458676 0x5438b433b83d6 0x1864107821301ee)) (q (w 0x261e24189869d43 0x1f5a751c0270281 0x4e2752c2e10352 0x3ac4f24ea780c6) (w 0x3aae03188ee9d53 0x1f32756c23f05b5 0xa643ed4eaf8762 0x3ace0f086189d63))) (q (q (w 0x33275ac05f07e9 0x389a75bc7690e56 0x6342c64e2780d6 0x3aee291897e9d73) (w 0x118a75ec56511c1 0x3dc38b44638a4e 0x3b061c787689d7f 0x29a2279c4f3027d)) (q (w 0x9bc2f04ec383ce 0x82416d4ec584ce 0xadc1d189530413 0x346400387389d8f) (w 0x2dae02b8b6a9d93 0x129a765c2cb13d1 0xec445e4ecd8766 0xda465848bd92fe)))) (q (q (q (w 0x3b460c78c569d9f 0x25a661a868b12d1 0x25f434382d70b81 0x32438b4ed392fe) (w 0x10ec219865e9dab 0x3b660208e069daf 0x3b6e241888b098a 0x3b7600981b10429)) (q (w 0x5661d381590745 0x132250dc3691435 0x3dc3904edf886e 0x84c01c8d029dc3) (w 0x243a771c1e307b2 0x2ce4250490f8e06 0x13ec3464b39876e 0x1de43d385349dcb))) (q (q (w 0x1e9e1fe85348ef3 0x2d5a773c4831ce9 0x2d342c64b578a36 0x1c8474283fe969b) (w 0xffc1db84a09dd3 0x24f2775c7211af2 0x7b2776c1e10c32 0x3bbe108821504c2)) (q (w 0x14d2778c0430421 0x1c0c6544ef38f42 0x32a643a886d10fe 0x1f046a9c6cb1aa5) (w 0x3bd628d876b11c2 0x7b277bc6cb0dc5 0x36c40dd8213045a 0x3bd47794ef99dde))))) (q (q (q (q (w 0xd5c6a94ef38ed6 0x3bd620984a09aa7 0x3bee46c837f1019 0x3be277ec6cf0d19) (w 0x1c4c38e875b0eaa 0x220c654880c9dff 0x8446d882129e03 0x3c161b082e09e07)) (q (w 0x6d41704f07835e 0xc7c5464f0986be 0x2a244a28ada951b 0x211443d831f0d5a) (w 0x3c2e381887e95b7 0x34c0074adb95b6 0x1d343ae8ef89e1b 0x23f2787c76b0f26))) (q (q (w 0x3c0a47ec0df063e 0x3be2788c68d05f6 0x16b43ca874d0ec6 0x1a3427d8f0e9e27) (w 0x3c3e77f80a91e26 0x1e543aa84fb1e21 0x3d4390871d07fe 0xf341f583d11e1e)) (q (w 0x3c3e02084110906 0x3c3a788c71f01f1 0x120c262888b0766 0x23841ab8ef29e1f) (w 0x354c3b24ef38a36 0x3bbc3ad87b98f72 0xa4414d8ef307ae 0x7410a821104c2)))) (q (q (q (w 0x24f26a9c411002e 0x129278ac3b3079a 0x3b9c24184a31e1e 0x33be67787689e1f) (w 0x23f640688fd1089 0x2d2a78bc3370d19 0x3c6637e8b330c2a 0x31428e852f1279)) (q (w 0x2d0e0098b428a3b 0x3c6e00980190429 0xfda788cf1116b1 0x14b428d83cd0f36) (w 0xa6c47e8f1d9106 0x3b6c0098f1b0532 0x3c7e24184c5093e 0x28478f80c50e29))) (q (q (w 0x222c24184c50082 0xdfc3818f189e3f 0x21b4406887f1952 0xa6414d8f1d1953) (w 0x2ec76d80131e36 0x120c262849f0a26 0x57c0ad8dec9e33 0x10405080c50e3a)) (q (w 0x3c644458483098a 0x220a78ecf0f1e3e 0x1d6c7774f1f91fa 0xbfc0a88ca09e43) (w 0xbc415a82c5058e 0xb82650c20f034e 0x3962791c1a906be 0xec477f4e598192))))))) (q (q (q (q (q (q (w 0x10438a4eff8036 0xfac1e88eee9e4b 0x39660208e589e4f 0x1c52794c07f00a9) (w 0x852795c041035a 0xae479280171e22 0x12940208f2b05be 0x3c464458483098a)) (q (w 0x18ac1f4866110fd 0xeac43a85d50c2a 0x120c27d868d0b52 0xd8c0d781a71106) (w 0xf343b54f258512 0x3cae20885350f42 0x1a343b483d10f21 0xd8c79584fb1e4a))) (q (q (w 0x6bc2418c3506a6 0x1e3c3cb4f258352 0x1a34796c3cd07a2 0x3cbe2088f2b0dba) (w 0xf34796878f1df9 0xb7c79282dc9e63 0x128c2528f110576 0x3c467878483098a)) (q (w 0x3c96296851b0f25 0x20ca73ec35b1cf9 0xfac77f4f1d9e3a 0xfe43d34eff87a2) (w 0x131472c8f108f4f 0x33ca799c88b0906 0x3bbc14c829b081a 0x4c00c8f1b07ee)))) (q (q (q (w 0x3bfc250851d1db6 0x33ce24183cd07a2 0x33ca79ac0a10e29 0x13140208f110142) (w 0x33ce799888b0906 0xf441ff876303d9 0x1e5c7724f11879a 0x12940d784111e2a)) (q (w 0x120c15b88cd0946 0x82c1fb4f3387a2 0x14d41c7840d12a6 0x380434684fb0f3e) (w 0x1eac15b8483035e 0x7643b44f37893e 0x9a41384f39841e 0x34a45ac839103b2))) (q (q (w 0x1a341d68f150d9a 0x3ccc79b8e010942 0x120c1e683d10c8a 0x30d439087d10e3a) (w 0x9a60d481af056e 0x1752138c1e119f5 0x153c40646458de6 0x3240d688cc8de7)) (q (w 0x3cec38e8f329e77 0xe8c1f58ae49e7b 0xb5c79b829b0942 0x3cec390848304d2) (w 0x3d407b8f3d018e 0xd4c5ac8f3884d3 0x2b9615b82db06be 0x3c943738ef507fd))))) (q (q (q (q (w 0x2b9416b826916ae 0x1c7438b87210906 0x3d407b8f3d1e76 0x82c4a94269879a) (w 0xcf41c887689deb 0x1e5c14c868d0746 0x6a46f682710322 0x1d1c15b8ae506c6)) (q (w 0x3ce620986e69e6f 0x8541f5851d0941 0x3cfe28e897e9e7b 0x3d0617f833d0d19) (w 0xfac78182fd0745 0x6ec122851d0942 0x3cf638e87551e7a 0x1a345ac86cd1e29))) (q (q (w 0xfac1d68f0305f6 0x3cf43aa8f1d0942 0xf3438e83d10f2e 0x13141348f0f1db6) (w 0x33cc44580f501ee 0x1b240aa46cd8906 0x556298848316ae 0x3c7624183cd1e7d)) (q (w 0x3c3c07a80f71db6 0x222c24184c504d2 0x1b82366c6cd19e6 0x3c644194f3d8d0a) (w 0x1b3400d80c50942 0x222c26282691e1e 0x3cc2134c48319e6 0x145469282d306a6)))) (q (q (q (w 0xfa41d682150b0e 0x120c262804107d6 0xb4c6c884a085a7 0x13141e6888b0082) (w 0xe8469242d38906 0x364402083e90b16 0x1b361e680410906 0x1b34679cd230941)) (q (w 0x3c5c16e46cd8906 0x3cb478a82bb1e62 0x344c2528d238906 0x120c28a85211af2) (w 0x1b341694d91879a 0xb4e241888b098a 0x1314169852319e5 0x37b2169c2690906))) (q (q (w 0x1e3c2c2868d066e 0xf341fb8f311e5a 0x13144198f1f05f6 0x3b6c00980190422) (w 0x148428a84831116 0x127c13485250a46 0x3b6a19bc2d31e1e 0x12842c4801b031a)) (q (w 0x6c76c45858906 0x120c44584a1098a 0x3c3c19b85848d9b 0x1c52169c26905a6) (w 0x10438e871715ca 0x3044458483098a 0x120c0d78e750192 0xe842c5433785a6)))))) (q (q (q (q (q (w 0x7b417e80a7067e 0x10c43e0873d0eb2 0x10458e8b21166e 0x16ac14d824304c2) (w 0x2c7c10886890d02 0x4c00c8edd1d16 0x145429085251db6 0xcdc78782d304d2)) (q (w 0x29e24184c51116 0x3c3c053858504d1 0x5546f540a7866e 0x128436685870772) (w 0x1040538523164e 0x120c44580a1098a 0xcdc78782d304d2 0x55615c8b58814f))) (q (q (w 0x2aa20f6c3d31a45 0x1c0c134c3511cc2 0x2362169c62b198e 0x39da134c62b04d2) (w 0xaec37d82df0d2e 0x144c69280f906a2 0xe41fa43378756 0xcde2618337067f)) (q (w 0x1cdc19b81ed0991 0xb4c436857f1c12 0x220c43a887f0c56 0x306c28984110756) (w 0x161624184a3094a 0x1b361d683d31e29 0x35e468983d315cd 0x1b4420347378942)))) (q (q (q (w 0x168c0b6846f0e7b 0x153c38181a11b7a 0x17942fc887a82db 0xa240d386470bae) (w 0xfc01c82130422 0x1e3c26487170f9e 0x120c1d686cd1c12 0xeac2b2856710fe)) (q (w 0x21b42b3873710ea 0x21fc406862b02da 0x324060888310ea 0x158c2418585018e) (w 0x1ea43d34585814e 0x2c6c1b087c70ace 0x3c8c1708b310c4e 0x120c25187bb1836))) (q (q (w 0xf47784627835e 0x1d661d88af08e6f 0x2bc23d4c0390421 0x2b9e2d987031572) (w 0x1cdc264803f0f51 0x159c2b28eeb0e6f 0x220c43f8ae710da 0x6bc31380c90182)) (q (w 0x161605384830b0a 0x19843d6857f0ad1 0x3c8c2088ae90eee 0x3b5c25184a51836) (w 0x104c33046278536 0x1de2573c40b0f53 0xac6784af19ae2 0x5d434b85d51637))))) (q (q (q (q (w 0x38046674b1d8df6 0x1fd402f83f5042a 0x25541cb81850102 0x120c3308615163a) (w 0x31c40680bb05a2 0x132401f8714963b 0x2c741f783e90426 0xeac06080c90906)) (q (w 0x21d40cd8845020a 0x1bcc4364b1d90da 0xa6c2b184ff163a 0x2b9c3bb46f3818e) (w 0x3b5c37985690f5a 0x13dc57846f38536 0x1bcc4414ae79dae 0xa6c2418ae70942))) (q (q (w 0x1ea41ff46f3818e 0x104c57447a995be 0xb5c1d485830cc2 0x1ea468987370352) (w 0x120c313829b1dae 0xb5c39b47a98aca 0x35e42c08d130752 0xa6c76b87a90942)) (q (w 0x189c37984830c4e 0x16162c280a70906 0xdae0d4836b05c1 0xee468282bb0e41) (w 0x128c25287bb05be 0x10dc71a4627835e 0x189c1dc82bb0de7 0x6bc24184a505be)))) (q (q (q (w 0x13dc70485348773 0x1eac1d884a11662 0x3240608d130e2e 0x6bc39b83b9018e) (w 0x161605384830b0a 0x1e8426480f50e1d 0x14d620885351e56 0x1e5a055c0f50155)) (q (w 0x764346843b0bca 0x34a43cc8f3307fe 0x2ac003871d0e42 0x34bc79d835902ae) (w 0x104415b82dd1836 0x6a424184a3094a 0x3d42644157919a 0x382438b81ed06b3))) (q (q (w 0x306c20881570a6a 0x34bc79d84a3094a 0xfd20abc483056e 0x10dc219838f1dea) (w 0x13fc3db85690f3e 0x6a413887950d1a 0x1c5c38e8d1315ca 0xadc69781570182)) (q (w 0x1e7a0f6cf3b0906 0x17943ca868d067a 0x29a29ac2b712a6 0x12820f6c58503da) (w 0x159c6bc8627875a 0x30438b8e091a26 0xadc6978f3b02ae 0x161405381ed0906)))))))) (q (q (q (q (q (q (q (w 0x1c7438b8ae482af 0x55c0d788cd0182 0x161415b8f3b1a5e 0x3b5c31241578906) (w 0xa243e081ed87fe 0x3c8c3eb870f0e42 0xb7415d82e1035a 0x1645ac8b708b0b)) (q (w 0x1c6a3ccc78f11c2 0x189410987c10512 0x132464d8039007e 0x1e6421b84330876) (w 0xae437185850f33 0xd8c79182dd0d0a 0x179410583f48b0b 0x14b42c2479f8f2a))) (q (q (w 0x161624184a31836 0x1d6c38a8f270991 0x120c16a87370e26 0x3c923d4c0c10192) (w 0x120c39b87170de6 0x1284379c0c10192 0x161424182d50f52 0x1b9c20981ec8f53)) (q (w 0x2ca45ac8b571a5a 0x1a320f6c7c906c6 0x1c740f64adf89fe 0x1ea406080c91a26) (w 0x1e62572c585093e 0x2ca45ab86e70826 0x6a416b87998906 0x120c24f8ae50e6e)))) (q (q (q (w 0x2b9605381570b0a 0x1ce421b80f90991 0x120c689800707fe 0xfca003c0c10192) (w 0x369a578c3d300b2 0x2c7629684f70a46 0x1d243be819116b9 0x1f1259bc76d0466)) (q (w 0x1a343e2c6250f22 0xa2459b86cb1dee 0xfc10985e50532 0x10ec2648c9b0072) (w 0x120c58e84370866 0x1b8a58ec52d0a46 0x1a3e2c68d0f8a 0x1bcc0d482d7163a))) (q (q (w 0x2b9425084f70a5a 0x2a7c05385850f52 0x25fa2c2c48302ae 0x6bc39b83b90de6) (w 0x55c05384830b0a 0x10ec390879e8773 0x13246d380f50866 0x14b436e8f2f0d1a)) (q (w 0x233460d82dd0a46 0x3cec54f84a3094a 0x161624182b71a5e 0x1c7454f85231e6d) (w 0x34bc2c280c10e2e 0x1bce79d8483056e 0x1c7437981ed0941 0x29c2c280c11a26))))) (q (q (q (q (w 0xadc6978f3b02ae 0x254a0f6c3b90906 0x1db40ec896504c6 0x3041ad836d0e3a) (w 0x7b40d788cd05b6 0xee415b8f3b1a5e 0x3be20abc48302ae 0x7b62648a7107d6)) (q (w 0x3a1dcc4db1ddd 0x10446d344db8212 0x211418f8a8a8b0b 0x1bce43f8d9f1762) (w 0x326c3798f0b10d9 0x20cc44180f310ea 0x10dc219843b0992 0x306c0ab85130b0a))) (q (q (w 0x120c25184a5014e 0x10cc19f84c88b0b 0xfc264479f886e 0xf4c3d4c0591e06) (w 0x43cf878f0eaa 0x149447e8832953f 0x220c24184a315cb 0x2b9a2c2c1570b0a)) (q (w 0x1c0c3794ae78a5e 0x2114436887f020a 0x56c1d446f390ea 0x1bcc14d88fd02be) (w 0x7b2379c5131066 0x7b605087550ec2 0x120c38a8eff0991 0x69c39b8b1d8036)))) (q (q (q (w 0x120c422831f129a 0x20cc78080bf0176 0x253457b813696bb 0x21b418f819b020a) (w 0x20cc5ae829b108a 0x220c24186f30942 0x7b458e46f38176 0x6c1d68a9f0f1e)) (q (w 0x1a5c2e741ed8906 0x147605f851c95ef 0x1bce2c281570de5 0x2d762b2856703d9) (w 0x2d74250852511f9 0x1bcc44188330906 0x16160ab80a70b0a 0x18ac379c5f90b9d))) (q (q (w 0x21ec43f85af16bb 0xa6c76b4b7190ea 0x10dc21d8a4b16e2 0x2baa667cda7198f) (w 0xeac6674aeb81ea 0x7400b8210999f 0x333a678c6190e42 0x128c25284111836)) (q (w 0x36aa667c8830906 0x341614d8f1b02b2 0x77c264803d1e05 0x348e3a7871301ee) (w 0x20ca6b8c63703a1 0x185473b4dbd82ae 0x37ae14d8661042a 0x16bc6f58b5d10fd)))))) (q (q (q (q (q (w 0x29c41f5887b10ea 0xeac24184c307d2 0x1a3417c8d0496bb 0xbe6050879516e2) (w 0x61465080811289 0x9c43fa838d0522 0x3c0c344805f05fe 0xbe405d81e10bc6)) (q (w 0x54c3a6886d0336 0x3dc6dc87210e1e 0x2d7426480f30142 0x158c24184f509fe) (w 0x6c1d58157014e 0x9c41d68da684e3 0x333c1d58cc7014e 0x9c66de80a70b0a))) (q (q (w 0x13dc14d8ae71b4d 0x369c2978f0085f3 0x2b9e27b843705f2 0x1eb469180c51951) (w 0x144c05d856905f2 0x2b9c26480a109ee 0xbe666784830942 0xbe45aec43307e1)) (q (w 0x120c13884a115ce 0x36f405381570b0a 0x57c0ad83a484e3 0x9c6138888285f3) (w 0x9c2379c5af0de5 0x3d02138c2070db2 0x2d0c0654ae7857a 0x102c2c64b718c32)))) (q (q (q (w 0x36ac390818d07fe 0xeb454f4ca18036 0x159c0ab84831942 0x9c410380a70aca) (w 0xeb47984cc7893e 0x2bac2648ccf871e 0x120c66380f50146 0x9c42b286d90b0a)) (q (w 0x1a32663c207014e 0x2d6436783a705ee 0x37b45b88c2f985e 0x35e43c787310f2e) (w 0x128429285810a42 0x159c0ab8483198e 0x1b642c282710aca 0x33c2663c207014e))) (q (q (w 0x2a7c3cb8ded185e 0x16042908d790f1e 0x120c66384a3094a 0x159c36c858502ae) (w 0x9c410380a70aca 0x16341f78f02985f 0x14940c6874d0942 0xfbe5a18dab0e1e)) (q (w 0x12942908cf107fd 0x186453483ef0946 0x159c2b28c2f03c2 0x120c36c858504e2) (w 0x9c61038157014e 0xfbe39687530375 0x6ea534ca011089 0xcd41604c2f848e))))) (q (q (q (q (w 0x1d343a985ad0d1a 0x13fc74a8b57185e 0x1400d858503da 0x29c0ab879f0e6e) (w 0x3c4a160c483040e 0x28c264868d07d6 0x55c2418b1d0142 0x7b427f801b040e)) (q (w 0xb041038157014e 0xcd479a8ede866b 0x120c00d80a70582 0x1d4c21b87a88583) (w 0x32c394872d0ed6 0x3a19ac0050002 0x2c522c2c13b01fa 0x28406545ad8d96))) (q (q (w 0x6c1ff873114e2 0x3b8c3a98db08f53 0x32c6d5872d0e6e 0x1cb610381570906) (w 0x8423a9c287041d 0x55c0f64b159802 0x81c05385650ace 0x1e620f6c483196e)) (q (w 0x6341b48ca11832 0x15942b38157017e 0x32dc1038523014e 0x3acc39647998906) (w 0xc140ef8ca09803 0x30bc37341df95d6 0x2d641f58367042a 0x38243c788e10ea2)))) (q (q (q (w 0xfae59485650ace 0x104c2c6839d0dcd 0x77c1c883eb0816 0x7b43cc8db90992) (w 0x15942918cb70036 0x55c05384830ace 0x2a7c58e41df840e 0x12845ab86e70826)) (q (w 0x120c05f853106d2 0x7b61038157014e 0x1439b83ef0195 0x1cb40508a7087d7) (w 0x128400d81ed0582 0x10dc6d342c18906 0x120c70383ef8992 0x29c27b81df02ae))) (q (q (w 0x1cd2396c52d040e 0x13243ccc0f90f72 0xa4414d8ef3086e 0x1cb40018f1b0512) (w 0xb0427b852d066a 0x81c0ab80a70906 0x83a0f6c1ed03be 0x2d64617815905fa)) (q (w 0x1c3c38e84c90e9a 0x1a142b48d2f086e 0x2d5c37286e70f5a 0x14c41ae83691a46) (w 0x29c24180bf018a 0x7b40ef820702ae 0x1e4456f856882b3 0x76411987690f62))))))) (q (q (q (q (q (q (w 0xfac6d580a30c32 0xb066dc84c9086e 0x2d5c37384131b4d 0x2ca40ef82c106ce) (w 0x36e426484371802 0x5640ab84a10036 0x81c053848303da 0x120c6dc83ee8583)) (q (w 0x5640f681df02ae 0x14b410380a709ee 0x1e4434643358582 0xfae1ab86dd0ed2) (w 0x1b2c0c8874916b1 0xbf41f587c5074a 0x10dc26482fb85f6 0xa6414d81e11de6))) (q (q (w 0x3c6c5a182890522 0x564160852d066a 0x7b40ef80a70906 0x77e0c883a682b3) (w 0x6ec107805f04ce 0x1e5414487570e96 0x1a341b38f1307d6 0x8340ef41ed8dba)) (q (w 0x1df41c983f500be 0x7743b682330e92 0x1c5405481ed0bca 0x10dc219843b0992) (w 0xd9c1ab8a9f1b4e 0xa2414c8b3683bf 0x1d2402f819083db 0x83c10981bb0eaa)))) (q (q (q (w 0x6ec1338cee8377 0x1b2c0f683a30752 0x6441d441bb8f8a 0x1d2c1fa805f041a) (w 0x1a0437186250f92 0x6ee0dd85df0bca 0x1dfc3a48eb50321 0xa441d183a90726)) (q (w 0x2a40dd822f045a 0x10ec2648c9b0e2a 0x2a7c6d384370866 0x29c60d815703be) (w 0x128c2968a1f1aa2 0x2a6103848302b2 0xa24148829b0f31 0x5c6a982150992))) (q (q (w 0x287c6a88003003a 0x128c29684a5153e 0x29c0ab81591836 0x2a60548483040e) (w 0xd9c0ddc3910ed9 0x6445ac8ded074e 0x1d143cb805f0b5a 0x287c691871d1b5e)) (q (w 0x10ec5258157153e 0x369c21b84c901ea 0x128c2968d511836 0x120c10380a702b2) (w 0xa6417d41df8152 0x85410882890522 0x326c0ef801d002e 0x10cc21d84c91496))))) (q (q (q (q (w 0x306c2528da7086e 0x128c2968a1f1aa2 0x29c0ac80a90906 0x1322054c2711106) (w 0x2a20acc2130072 0x16ac77741df9afe 0x400980191d16 0x120c75d41ed8196)) (q (w 0xfba116c0a9041b 0x76c0ac42718142 0x1dac38d8b59086e 0x32c6d587290e5e) (w 0x76e1d880a882b3 0x7b2138c4f704e1 0x1ce20f6c72b0eba 0x36ac07c80130772))) (q (q (w 0xce41d240f98e6e 0x2cfc14c85b70322 0xe411883570426 0x6ac6d58159007e) (w 0x132445980f90032 0x1d1c79284370876 0x76c252827103da 0x2a459381570906)) (q (w 0x29c0ef84f7045a 0x2a42418a19040e 0x120c07a83ee81f3 0x148c05480f9164e) (w 0x29a0f6c0a709ee 0x8b60548b271b4e 0x1d1439f81430ec9 0x132417e83a50322)))) (q (q (q (w 0xa2414c822d086e 0x1a246d58edd1686 0x148c0ab85c10e6e 0x14c410380a709ee) (w 0x120c0ed84a503da 0x2a431186db01f2 0x5620a1c1df0dbe 0x50c00c85b7057a)) (q (w 0x13dc59381570c46 0x7b42988207014e 0x120c0ed84a503be 0x56207cc0a901f2) (w 0x2cfc58f835706ce 0x7b40ed84a501f2 0x120c0ef84f70a62 0x2c9c1038157014e))) (q (q (w 0x3a2c77640f98152 0x16ac5718a951672 0x77a0a1c0a90906 0x3e40ab888315ca) (w 0x2c8458f4159840e 0x9241b941ed9dba 0x2bac105838f0b86 0x326c0f680cb07ee)) (q (w 0x76c2528b711b52 0x1dec3e387cf1bda 0x14846bc878f0e62 0x77c292857f0b02) (w 0x159c2b281590286 0x2a40ab80a70906 0x220a0a1c20701f2 0x3cc56d415981f2)))))) (q (q (q (q (q (w 0x10ec2648c9b1166 0x16cc10384370866 0x23f42978da683b7 0x56443681db09ee) (w 0x77c28980a90906 0x55c41980a70286 0x1f6450041db840e 0x1ec20f6c31f0586)) (q (w 0x15a41c8838f0466 0x12943448db90602 0xedc59c81b10356 0x55c24187791662) (w 0x76c0a180f90152 0x3e610380a709ee 0x37c64d8ab91951 0x3e440684330876))) (q (q (w 0x5640ef85130286 0x3e605380a90b66 0x10dc2198ab907e1 0x50c07c852f1b4e) (w 0x2a40ef84f70b66 0x81c0ab8833014e 0x2fc1ec8716814f 0x128c3c984c9018a)) (q (w 0x1322054c483164e 0xadc69740f98796 0x55e21b8b5c8287 0x2f7a0acc1431a25) (w 0x17420d5c1c50c0e 0x76e30381c10c5e 0x181c0e0862f0bad 0x29e41a887bc83bf)))) (q (q (q (w 0x1792116c1c505e6 0x38043cb81e50c86 0xfe41fd85688463 0x40c0e1800e84e3) (w 0xbb46d682f3058e 0x21c68e81848583 0x120c0ac42fb8206 0x1c5c07b8b2282b3)) (q (w 0xcd61c88aeb074e 0xce65948c190ed9 0x207c4088335866a 0xe4e5958d0c86e7) (w 0x18641c887a903d5 0x1d74065800515d6 0x15942b38e090e56 0xd21dcc18d0036))) (q (q (w 0x16ec0dc403580e2 0x382416d8d2d0ea2 0x1b9c37284130d0a 0xf6640f880f06c6) (w 0xce41d482630749 0x210a1f5c3630673 0x22721f7c823193a 0x16b64c386e7073a)) (q (w 0x38243c783b906e5 0xdce00d85650ace 0x6341ce8db91139 0x104c4c3858d0dce) (w 0x23cc40f83730816 0x6c1688329063e 0xcd21b9c4830942 0x8b441d43b98772))))) (q (q (q (q (w 0x104c2d645b79086 0xb6a2d6c4830942 0x1e3c1dc46db8d0a 0x6c2b285671c12) (w 0xedc11688748773 0x2ec16883730772 0x208424184a10756 0x2d1464e422d9106)) (q (w 0x2114116883302b2 0x128445480a71106 0x8b62b385650906 0x2fc0548b3b1941) (w 0x336c0c9887b101a 0x33dc08288751b5a 0xb0c18f88831042 0x1acc25f849b05a2))) (q (q (w 0x22a405d857d014e 0x159c2b284830942 0x63c3fa40a9845a 0x20cc08283eb189a) (w 0xf6411680bb1106 0x1284454801b0152 0x32721b9c0a70906 0x220c419878f0826)) (q (w 0x2a41ec832306e6 0x22a4250801b045a 0x29c24185670aca 0x8b61d885b68153) (w 0xce40c580611b5d 0xda4387871d0e4a 0x204219ccdb901ee 0x22a405d80a7045a)))) (q (q (q (w 0x8b624184a10756 0xce21b9c0571b5d 0x29c21b84c90142 0x128400d82d10673) (w 0xc121dbc8a90906 0x1ca4021871b0722 0x1e521dcc0cb1b56 0xe442da85db0ede)) (q (w 0x28c57586190d1a 0xda46dc84c90772 0x13fc74a8b5719ea 0x8b41db83b99b4e) (w 0x6c16880a91652 0x8b645484830942 0xe2453881531b71 0x17f4162825b10f2))) (q (q (w 0x29e42e982ef0baa 0x210c55581c5185a 0xb44053822d103e 0x128400d83ab0176) (w 0xcd2116c8a90906 0x15a42d687af0f66 0x6c37383691b72 0x128420983fb07f2)) (q (w 0x120c313425b8906 0x6c19c422d845a 0xee445484830942 0x2a405388f3066b) (w 0x120c250801b05a2 0xeb4594822d1152 0x322a19cc4830942 0xca440f43b78bfa)))))))))) (q (q (q (w 0x8b619c822d014e 0x175c2ef85fd1079 0x369c41d84370876 0x1a0416d81a70b76) (w 0x18543728b570d0a 0x204441183ef06c6 0x12841d580a9014e 0x379a19cc483045a)) (q (w 0xd8c69682db0b76 0x3040a182b7193a 0xcd424184a10946 0x6c05480a70672) (w 0x2ca424184a30942 0xfbc64e825a866b 0x128c05483350826 0x96e241822d0942))) (q (w 0xb6c6f3823f0745 0x1a340f28796866b 0xd4c1af86cf0ed2 0x16cc29a82fd066a) (w 0x10dc21d84c91556 0x1c5c05384831b4e 0x1edc15b82710e3a 0x673))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924138447939215366),(16,6789194545579405975685),(20,66800826099900788803485832),(26,59243416400319521383055493),(55,283148828162243309353282970450178610348164),(57,1121523314164293729),(69,549707644132965457773498335366),(83,5839167529),(84,76166791184688872549965909),(85,26297162090371741957390355),(89,75264709141079201391853767),(90,1121531562716569781),(107,118209647976595),(124,109407246106646),(142,8117553784115428565140),(145,1121531562716471480),(153,7010483410271739207822),(161,391858251249393671),(162,1270064577169817627),(170,1819483389938769961),(171,6375989316),(172,15089828512194930057237),(182,9335137998564702797981),(187,7674638251220450508936),(195,67103426624814250410000526),(213,72846230123373860933148820),(221,1819488887966720044),(237,1085493419445690537),(239,1085493417432424617),(244,17531416839961858464342022),(246,8412539555860442251412),(260,2213848007116476194855),(262,563005485268787285),(268,62126433837088),(278,623976792602890466647354302549),(280,67128305947041396201627984669366935573),(281,220455974060076),(288,563017030409003053),(295,122601385640006),(301,623976790536855130391884521557),(306,463926291117498400),(308,633901773564567414845756317716),(312,192420978090061),(319,67103500276666613776957588),(322,8892371075659052998801),(352,41210611658986026853579849619435946132),(358,105015374364819),(361,626470506108656417141298733076),(380,51131451678741),(381,67103426701361150826791047),(390,138551150149788),(391,71335183677961894102401192),(392,855785096552431766),(396,9076653869361651949718),(410,247606748421128088847904817158),(411,208047409677571340529015819915944450618853777054294036),(412,305324866065441144246243012233864104177309563343650820),(413,30829748429675369062522886),(415,43985162919943),(420,23112737947774411899109361344386833404154432815272),(421,1108009767241474203),(422,14966907031),(428,391858252256043027),(430,68725651234845),(437,238715522013962260),(441,75322385670223),(449,103915929854108),(451,1153058409375654104),(453,136901949841586),(457,88859848212345678522023959),(475,1040457421158686884),(482,1026882843957698630),(487,62129319985231),(511,224306412503116),(531,8744770122914773704864),(532,139104932864183),(538,56631426162767),(561,563003284902903825),(582,14757823148216879308818),(615,427891448395448396),(616,32988100558865),(617,9076798002144061571207),(618,999917878962077846),(621,100615448576132),(633,614085967227608363418248200328),(638,846777347407683732),(640,68725584339012),(654,3431477246561202905094),(685,1135030266232471708),(686,623994625845600194305648066696),(688,515044718053547161499015979150),(706,7969822190144825901188),(712,74357239909522245437104278),(728,9224480048822248685746),(732,4501460462632102674469),(734,62129185644621),(755,4726373431238916359465472586301590),(756,990910679572062229),(757,140754200363191),(760,1071984270166769830),(762,125906229469331),(780,47832447107091),(798,1062977070576205924),(802,76473007717346079250292900),(822,636377351706831180215142916232),(870,3320805793169309999122),(877,67623992074276),(884,8892267485169968095374),(885,1153058409375531177),(889,1085497268072390852),(903,213856219611140),(904,562996686222671901),(905,216055242866692),(906,243207025469734916),(907,218254266122244),(908,8191210155471317213334),(909,213858904293420),(910,222652312633348),(911,3318039),(912,224851335888900),(913,959366236768223379),(917,3252501),(919,3318037),(920,3350805),(921,3186967),(923,391858250309730311),(925,1153060608666992819),(926,139105066926284),(928,3350811),(935,3219749),(936,3252517),(937,97309530832932),(939,3350821),(940,77380586962747861326274601),(942,3252519),(943,9335174030110769250488),(945,3350823),(946,216057927548972),(947,463909248687333417),(948,217707194990636),(949,213861052039244),(950,222105241501740),(951,224854020571180),(954,3350833),(955,216060075294796),(960,3350847),(961,8523251547150365327510),(963,3252549),(964,3318085),(967,222657145061452),(969,217709342736460),(970,224307217989731),(971,222108194734179),(973,33853465129440271045066768),(974,3318097),(975,427889798859579399),(977,3219805),(979,12839492374438441771036),(986,9445872508950864920789),(989,486444288650321940),(991,567041827846159126976353247292),(993,486444289657053225),(998,454900949786730537),(1001,138548934582325),(1002,18135842856281024290144260),(1003,18135842856281025699545094),(1004,68915560935102388437680265),(1005,29140279623709),(1006,8560329705973257527465),(1038,101712879058984),(1042,1121512867863625780),(1047,32989040255012),(1059,136903760986196),(1071,119311306784854),(1072,9194569798),(1090,56631157776466),(1091,463924093772251215),(1092,6936804533563372576901),(1093,51682885672982),(1094,6383316631413488566420),(1095,563009333223923780),(1096,563012082606972964),(1097,108313439240333),(1098,463909248217432086),(1099,56631157776406),(1100,1071984270166614182),(1101,77380587633869427754893516),(1103,123710025089228),(1104,15101321420),(1105,51682885394454),(1106,77380587570808037050065044),(1107,34088551882774),(1108,50583374045204),(1109,12147925126),(1110,10134634628),(1111,1237124),(1112,1013428675763421320),(1113,60480052568134),(1114,990910679573217461),(1115,51682885673030),(1116,936835043887792261),(1117,1013428673481703560),(1118,55531511914532),(1119,135255031472338),(1120,81919253839900),(1121,1112492474403037332),(1122,387322213545590788),(1123,828748653166493832),(1124,999885439275024526),(1125,9335178522163913654413),(1126,30240126828564),(1127,626473224678613065226743316512),(1128,270246217769058324),(1129,1432179319677280302),(1130,16712130646),(1131,819737051435286580),(1132,9445872508951536042172),(1133,12147925076),(1134,9999908916),(1135,1080945831702069300),(1136,3320765255823988736044),(1137,1153058408301527223),(1138,846777897163399315),(1139,120960709206197),(1140,7010591510957722353799),(1141,55529901023268),(1142,9445872501803636400285),(1143,972863841108033671),(1144,9335025395928627650708),(1145,101708449873960),(1146,833251696594714652),(1147,105015844151461),(1148,9445872508949925167261),(1149,47834460618772),(1150,139100368060444),(1151,990909029164671124),(1152,1153060607592603709),(1153,8302007697010540576904),(1154,1013428677844189334),(1155,16711622696),(1156,950360688727212182),(1157,1153060609606516829),(1158,9076626847212990808115),(1159,9335178533710127866013),(1160,8043753310768959438996),(1161,86321663099012),(1162,7932928714643804045462),(1163,12282159236),(1164,10134519862),(1165,454896551270359060),(1166,563012082607030332),(1167,32989040254996),(1168,117107988676740),(1169,14295408774),(1170,5111761501465225093726588064071848),(1171,136901613240372),(1172,10537312390),(1173,454896551270432809),(1174,7969822190145429897349),(1175,1135039063399112876),(1176,1008928926440472731),(1177,67707742001203571661652110),(1178,562979093835186205),(1179,45633759518740),(1180,4132570621552836050990),(1181,13221101638),(1182,3320765255821304053764),(1183,2140029502323630850052),(1184,76171182117838041390874820),(1185,1135011022027194523),(1186,139100905971886),(1187,130299711848496),(1188,75324130598982),(1189,563012082606768164),(1190,828762948898160788),(1191,139102919516317),(1192,9731907624),(1193,34088551882790),(1194,139100905914525),(1195,463926291520200745),(1196,8191174119527472611470),(1197,486444290798026772),(1198,563012082607071317),(1199,9076626847213997441172),(1200,9224412492627606724791),(1201,436895898602283028),(1202,454892702644117542),(1203,9187334333253415149718),(1204,53332018634781),(1205,68723033915412),(1206,8855464076159572877366),(1207,62128917282848),(1208,113260906021007),(1209,68723033899040),(1210,62125158744072),(1211,62128917102600),(1212,68727664943149),(1213,1108005919353659542),(1214,55531511914516),(1215,55531511914578),(1216,114905475416096),(1217,887308094182588581),(1218,1026920776303419446),(1220,74355948497810652302508182),(1221,633901773527709959895014596805),(1222,846777897297813668),(1223,99517815898244),(1224,71939646596761015184359593),(1225,8449437548707872874653),(1226,130306356584580),(1227,1153058410315186389),(1228,1121496924677243028),(1229,53332488224785),(1230,1044961022798503973),(1231,62128917102660),(1232,67627213692996),(1233,103915996954781),(1234,130300517253180),(1235,68725651431484),(1236,563000536661000252),(1237,55531042111558),(1238,141303955292272),(1239,1130506872711053460),(1240,9224371956933029675165),(1241,7969822190144825131024),(1242,508962286787174438),(1243,1121499673590669445),(1244,828761849185280148),(1245,508960089911328797),(1246,1121499673590669476),(1247,9335097462319832473764),(1248,436895898602676292),(1249,53332622876701),(1250,122602056810528),(1251,108308070047826),(1252,30240126844950),(1253,972894631594008597),(1254,68725987065885),(1255,1121531562716471465),(1256,436896998315237396),(1257,8560320698775009263749),(1258,68727664902197),(1259,454892702174330888),(1260,999917878962200759),(1261,62870636653085369849487502),(1262,68725651243059),(1263,563000534983155732),(1264,9076653869361651695667),(1265,72845455256526777146785932),(1266,8449599696438547349637),(1267,67626274054214),(1268,7748434238013413949587),(1269,117110270566547),(1270,68726725247005),(1271,16711622708),(1272,68010194893611054185111712),(1273,436896998315434013),(1274,594278926303732229409510375560),(1275,83018967040070),(1276,62128917225501),(1277,136904768676021),(1278,62126433763345),(1279,508960088904769543),(1280,828762947488743560),(1281,1121531562716496053),(1282,7674566190327676371077),(1283,7674732831760427630725),(1284,1121531562716569652),(1285,76169374120719644240347284),(1286,563012082338103325),(1287,62129655119889),(1288,972895731307806868),(1289,1318928),(1290,125350500278354),(1291,125350500294741),(1292,563005484463439901),(1293,68727664713757),(1294,633901773527669425848832401556),(1296,562997787881807901),(1297,1121523864994226360),(1298,60480052420678),(1299,495452589698629654),(1300,9445872477612233072813),(1301,7674638264415596716168),(1302,562996688168656916),(1303,9445854497301537136824),(1304,1121528813870391480),(1305,1121523316177813670),(1306,74357239914028594649227462),(1307,9076811514592278274246),(1308,118209782145156),(1309,1062975421308764229),(1310,59380540940324),(1311,9076694401758298259591),(1312,131957435981998),(1313,66497856833789775383339156),(1314,56631157776422),(1315,8781695141208258961583),(1316,69521019982603231002017926),(1318,972878685790273671),(1319,7969822201691711471749),(1320,633901771609009859605614600260),(1321,9445746394417134698656),(1322,77379554463061318959366301),(1323,563017031214735420),(1324,9076870067985173766183),(1325,972878685320429701),(1326,990910679573217413),(1327,1121523316177961144),(1328,846777897163456669),(1329,62126970707985),(1330,9076843046387410321479),(1331,1040432681274720431),(1332,828750302299619382),(1333,8117414171977224265876),(1334,9445872513900143747260),(1335,1035945576267300947),(1336,56630687973398),(1337,9076843046387410083975),(1338,972894631594852533),(1339,1022420481855627428),(1340,1022418282630906004),(1341,118211795779765),(1342,43985028849681),(1343,8523224525002509566087),(1344,131951059410985),(1345,60480052453414),(1346,8191210148874247389329),(1347,8449437547608159715461),(1348,1107986125795221654),(1349,76473819184913246393303190),(1350,1040435979809628310),(1351,77681785940487371027021960),(1352,8191183131675536392342),(1353,66497856797758229383905413),(1355,56631627538470),(1356,1080961229026295973),(1357,1108009767241400443),(1358,9335065929974743187604),(1360,9076870068535266418886),(1361,7969952822021810364549),(1362,972878686864015508),(1363,1130533264211607716),(1364,77380587570812985120686244),(1365,1135032458745126981),(1366,125355601207437),(1367,7969952807730374058131),(1368,382851052867067933),(1369,117107988775046),(1370,68727060865041),(1371,1787980734951243780),(1372,15301517381),(1373,7859141737249454235781),(1374,100617462030469),(1375,117112149426308),(1376,8117540287061850898564),(1377,9445872506201682968733),(1378,990909030103941189),(1379,563012082606710825),(1380,7047444454062500708488),(1381,846777897163571333),(1382,4624934140076169162931527503552660),(1383,3136320334185749331972),(1384,62128917086216),(1385,56826302738913760392159300),(1386,1080994217999302821),(1387,1153058408234655928),(1388,31131795439656287464644612),(1390,7674638256168252833801),(1392,1139540462862303411),(1395,441397847418920998),(1396,37480722248671019093557292),(1397,47832917008403),(1398,81919321194564),(1399,53332421550148),(1400,47833319546887),(1401,45633893752854),(1402,75319768064036),(1403,1130533264413204676),(1404,1153060607593251003),(1405,887303695062114436),(1406,125358017388709),(1407,594282856124500891624589729940),(1408,463924642386993193),(1409,8117540287063797440669),(1410,9335025395928627847325),(1411,34155881006742070077235208),(1412,247725470047715335),(1413,130299712094288),(1414,508960089911697440),(1415,563012082607079492),(1416,125358017388685),(1417,564567156693471044646867304605),(1418,57430765657755208846180360),(1419,68725651243067),(1420,14429642884),(1421,98967322140813),(1426,68725651152941),(1427,68726255427661),(1428,8389361723),(1429,56631425687559),(1430,56631426277455),(1431,59380540940356),(1433,77380587498732848476881044),(1434,200664764760108),(1438,77380587633793002971570244),(1439,563009333827764284),(1440,7268863942938726662278),(1443,74357461157846294518218887),(1444,9076766462650871070886),(1445,90716957876292),(1446,3726679202636424126496),(1447,8892262985418631422092),(1448,8154420226473410658320),(1449,68725181653069),(1450,33853944789827131569438764),(1451,68725584339004),(1452,222105241526313),(1453,74357830281905344559374511),(1455,283758665985802284),(1456,8191327264458147291268),(1457,1139540462862303419),(1458,8412688192243149996164),(1459,1026939476591943827),(1460,9445872508951535780027),(1461,13221568582),(1462,454914145604108324),(1463,486444289656987689),(1465,1121517267924459668),(1466,563012082606932016),(1467,1080987069898653895),(1468,53332622442513),(1469,6789217039383924580437),(1470,68722698330144),(1471,609136625549358428175966994566),(1472,7969952822025031950483),(1473,463901001410486308),(1474,138555311235258),(1475,8523395679932774531204),(1476,52292129844532700460974216),(1477,66498484090639526938181777),(1478,8892267488468502978700),(1479,66801010733996155004666020),(1480,53331616104480),(1481,68726255534157),(1482,130307430326404),(1483,463924644199129120),(1484,56628540227631),(1485,463901001544548359),(1486,13355319364),(1487,1765472634030112814),(1488,7674638256168252850309),(1489,32988368994321),(1490,140754200223928),(1491,4219246330294658346999938901147780),(1492,846776247694729373),(1493,67102983767830900373586054),(1494,9335174032859279851704),(1495,9335065929974743072916),(1496,9445872513900143747292),(1497,5192923331761425261500518847054021),(1498,55531042029576),(1499,4990042280206309504228330138943636),(1500,8892375604549394137252),(1501,74356907728502485467431047),(1502,563012082607030325),(1503,9076798002144061571255),(1504,62128917299232),(1505,7969822201690503389317),(1506,80274080735364),(1507,1783474936301060167),(1508,9335174032860353593528),(1509,7969961814929762754695),(1510,609136020532996765652402487430),(1511,74357424381469331744276614),(1512,9187514495383337353363),(1513,118759605018759),(1514,7969961814928219242631),(1515,130304812490844),(1516,1049447026616762533),(1517,972878685320413319),(1518,972895729361354900),(1520,68916630859771112412479620),(1521,68915560935102388437680260),(1522,76473782494107423842164917),(1523,8892375604550803300525),(1524,1153058409375654072),(1525,1153058409979633848),(1526,9187550532977523703905),(1527,136901480038575),(1528,1062977070912282788),(1529,1247550429136035916),(1530,9335174032860353700024),(1531,56631157776469),(1532,6789122481387224572037),(1533,1121526065091354820),(1534,66498779337626646268231814),(1535,9076770979996407218326),(1537,1121527164602982497),(1538,1153058409308528824),(1539,990910679573217349),(1540,9445854490153905987752),(1541,55531914567716),(1542,56631627522084),(1543,1013430876867567764),(1544,7969961830873688367239),(1545,57128128270896396512624776),(1546,563003285842878496),(1547,563012082338471968),(1548,68725651120160),(1549,52232909922324),(1550,9224480049372071608498),(1551,1108007568621101266),(1552,1135037410910355612),(1553,7969822195093433720965),(1554,544758000333941088814342766726),(1555,62128917282845),(1556,1153045214564942040),(1557,1013430876733325493),(1558,1031427680908943508),(1559,10773389486384832880644),(1560,72844237712862870622011528),(1561,29140413816852),(1562,46732801359901),(1563,46732935602205),(1564,53330877489160),(1565,8523368657784919343254),(1566,70126147164355531113824388),(1567,633901773121805020831254225044),(1568,9335178530960543547549),(1569,66498889919009148548333701),(1570,9076770979996205965462),(1571,1121518367436087446),(1572,1121499673456427156),(1573,9335174015816044224660),(1574,828755250236260497),(1575,9335174021313602404500),(1576,972894631594926228),(1577,72846488539946319787458735),(1578,68723637919776),(1579,34087612186641),(1580,1153045214564909149),(1581,1153058409979633880),(1582,1153058409308528856),(1583,8302007727800557535380),(1584,999917878962151559),(1585,1121518367436087431),(1586,609139043437913678975786860679),(1587,9335137996365948010660),(1588,71335183677961894706487477),(1589,42540427931310390674857142852433633428),(1590,567041827846159105529970335794),(1591,636377652720728900921095266452),(1592,30240126771220),(1593,74357129229057803783684231),(1594,1139529467276443805),(1595,139102651064477),(1596,986407079945396372),(1597,1130525566757953671),(1598,1153045214430691536),(1599,118209647952019),(1600,990910679572709523),(1601,32988570296337),(1602,1013428677844263047),(1603,138554573168781),(1604,972865490375475223),(1606,1153060608667254995),(1607,9445872495206566863053),(1608,7584202769),(1609,1153058410315055285),(1610,1135039063399170237),(1611,9076798003793396162695),(1612,9187586561223779877033),(1613,62129789599785),(1614,68726725247029),(1615,68723033915428),(1616,1967621539725149485275082934861830),(1617,136904701567145),(1618,1121517267924459677),(1619,72845344589573134576918664),(1621,81917643251765),(1622,1062977070777794597),(1623,53329871110173),(1624,53330475188253),(1625,105009870503965),(1626,972895727750643848),(1628,83016819294246),(1629,136904768684215),(1630,9076622340864584368191),(1631,9076798003793396162710),(1632,8302007711854417330324),(1633,29140279599121),(1634,53330340872209),(1636,7932955736241568268438),(1637,1648379043718479911),(1638,1153058410315030712),(1639,168796671168365080914430349829964852289586),(1640,9335174032860353331369),(1641,126457663250599),(1642,22542404427784),(1643,563005483322351657),(1644,9335065929974743187652),(1645,8523224525002509721750),(1646,959367887847833764),(1647,1013428675763421332),(1648,972885833756622981),(1649,136904768659639),(1650,8302025743848535490655),(1651,9335174032860353716408),(1652,76473745654667421699965096),(1653,972878684649226273),(1654,8301863581822464721032),(1657,3579091739247865643079),(1659,1031424932129874068),(1660,86321663197318),(1661,255032272667680624427061526532),(1662,8449455565305607004329),(1663,633901773564598946092073427101),(1664,8892371076208741654664),(1665,47834460635158),(1667,9445854497302006997205),(1668,584377824689863841435209760933),(1669,454893802491289620),(1671,1040457421293019305),(1672,42041622560114869863118230785761714326),(1673,1842018980395655174),(1674,563003285440069692),(1675,981889732597473426),(1676,10256777048639016419346),(1677,9445872513898734149806),(1678,549711270947254737214635131022),(1679,563017029805056045),(1680,614085967227608363418248200340),(1682,28110661563314022130049030),(1683,1013431976379072695),(1684,16617114660564635238629881849370001412),(1685,1837536825943253050),(1686,563000534513369133),(1687,391858251249369095),(1688,56630687997974),(1689,1121513419298078901),(1690,9076766459352336187558),(1691,6789217039383924482077),(1692,68723637747741),(1693,8892344050210917433480),(1694,1139547610023649464),(1695,1139534415213011125),(1696,950360688592978068),(1697,1139548159443050557),(1698,140754200223925),(1699,62129789739056),(1700,563012082607079460),(1701,1153058410315030709),(1702,1121523864859746468),(1703,563003281882980369),(1704,563003285574426644),(1706,815244451354149009),(1707,75319298277412),(1708,131406002446470),(1709,609136625549358436973200851078),(1710,824251651279978631),(1711,1121528813870293176),(1712,1121523865061089449),(1713,5192923328738667914020240177209492),(1714,9445872513899069669533),(1715,1130524467044843668),(1716,7674633757517434462344),(1717,936844941103202449),(1718,9445746396616225054880),(1719,105181121517887267174752284),(1720,76473302878739515617616004),(1721,7969822195093433647237),(1722,116561924366501),(1723,9224493560170953719986),(1724,1837521980522930254),(1725,9445872502353392214173),(1726,454892702778163205),(1727,55531511930965),(1728,1153058409375260841),(1729,463901001544704022),(1730,564568668108900889777277214868),(1731,1153060606586691772),(1732,1153058408301519029),(1733,121510263562405),(1734,71335183677961896854192325),(1735,626472924403049034315885871288),(1736,2515266408180546820536808038113286),(1737,250093207523088300872695193606),(1738,1139547611097129129),(1739,128106796458149),(1740,60480052543575),(1741,60480052568151),(1742,66498779058364432614293574),(1743,9445872508950931742893),(1744,54432000286740),(1745,10846928735012546469897),(1746,954862087519248519),(1747,432397797070323788),(1748,1648378493358686247),(1749,1918587496001439842308),(1751,47834460708872),(1753,14315123789751604518916),(1754,7969961814929628725395),(1755,563003286044188752),(1756,26296165952668867930267652),(1757,9335178530961348853917),(1759,62127776063527),(1760,307043285955912527111399260236),(1761,76171514222287810125799608),(1762,999917878961578119),(1763,1040455223477985427),(1764,8302034716959037333646),(1765,123709689569425),(1766,1022438075987951764),(1767,53332622811168),(1768,9335174030110970544343),(1769,1121522215793647785),(1770,1121528263174127700),(1771,83019436843090),(1772,30829305680793252013326340),(1773,191870819483724),(1774,307037240588872628475169177628),(1775,609138438975003848568770707606),(1776,1071983720276615337),(1777,596758434119235748101247860910),(1778,8892402627796626940069),(1779,247606143699950350403966746630),(1780,16712130662),(1782,1819487238497837088),(1783,53332153065540),(1784,999917878961954963),(1785,454892702778335252),(1786,8560118009301034123397),(1787,1153060608667254963),(1788,8744747577974843482260),(1789,116010960257179),(1790,8191327264454791561351),(1791,67103352950438941372235908),(1793,454896551270432813),(1794,846777347407683748),(1795,1918587497101152796676),(1796,1783478785128718412),(1797,562996686692458525),(1798,1031424932129947781),(1799,27203967239140392348729348),(1800,4612194980716322660393),(1801,117661570228361),(1802,454892702644117512),(1803,9076870068535266394247),(1804,972878685320405128),(1805,463904850171043881),(1806,309519165997544756920166334510),(1807,463901001410486280),(1808,7969952807728964501637),(1809,56630687957060),(1810,116561924366485),(1811,6789163015433608151173),(1812,423386199232012307),(1813,121502545084448),(1814,7969952807728964616339),(1815,135255031472341),(1816,7969961814929762943112),(1817,8412674664949647474820),(1819,109408185655376),(1820,9187491977934352736390),(1821,9335065929974877429893),(1822,609133602681357522099328303254),(1823,67627347927127),(1824,104465886945446),(1825,27203708975712865310138412),(1826,83020040822866),(1827,68723637919792),(1828,224854221955118),(1829,68723033800724),(1830,123709488275639),(1831,463926292661051433),(1832,122602056810576),(1833,463922444504588329),(1834,161082346160172),(1835,68726725238869),(1836,3136266277794537988117),(1837,201764276387884),(1838,279808000370424894123485380652),(1839,959370087072440498),(1841,60480052510807),(1842,62128917299292),(1843,50583374045252),(1844,56631157776435),(1845,463926292795285545),(1846,121502813577301),(1847,8523409194030259167416),(1848,126457663250575),(1849,62126568210473),(1850,55531042127892),(1852,810742502202318997),(1853,563003286044237904),(1854,68723436593188),(1855,34088820334630),(1856,8302025743299115614368),(1857,14942326625993236824068),(1858,68726255476821),(1859,2140043011473245519876),(1860,55528357437448),(1862,53331481591816),(1863,454917444944371744),(1864,143617668984422448746939432964),(1865,62129655382057),(1866,68726725271643),(1867,68726724976693),(1868,117661570228375),(1869,563012082741321813),(1870,62129789599789),(1871,436895898468458528),(1872,119989097577945141587787799),(1873,7969880750134926672005),(1874,2213848004916915896326),(1875,7969714098256210960519),(1876,8449599696438547423365),(1877,972863841108107399),(1878,270245118056210477),(1879,454910295635566633),(1880,238713322386726929),(1883,207991457721626926865541382148),(1884,53332488618013),(1885,563005485268770898),(1886,240189082819664412155060797484),(1887,14647106637931078631428),(1888,1783460090746355756),(1889,56630687752199),(1890,56631426015279),(1891,279256165937225769),(1892,25994192765705135744663556),(1893,7748456756011550802067),(1894,50583239294981),(1895,68725986803741),(1896,53330475032593),(1897,3726656680788855595061),(1898,14647097629632178044934),(1899,62128782958640),(1904,15089828495700107870212),(1906,441403896880578610),(1907,55531176370196),(1908,309515538334588153195650924548),(1917,77380587593330983257415708),(1918,122106083015010073623085106),(1922,29139474292756),(1923,454892702174257172),(1924,55528894341140),(1926,99515802632324),(1928,222855504012169952133688647686),(1933,26391030702085),(1934,250090185208489697762668068870),(1936,118478493701241618152095750),(1937,29140078370836),(1938,1783494178157273166),(1940,7305658333200229924999),(1946,243207025671061508),(1948,563000536124137532),(1949,382836208453361669),(1950,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0c1c885db03d5 0x191a1dcc4c30602 0xea42f28191141e 0xcd411f824705fa) (w 0xf6615b82db1bce 0xfae1a9835f0ed9 0x16cc3cb8b9907b2 0x1a341dc84c91556)) (q (w 0x1d8419c83fd09fe 0x1f4438b871d0e8e 0x3040ac8143056e 0x96c4218831018e) (w 0x128400d80a9014e 0x8b6241822d0946 0x285a12dc0a71041 0x22a405d825b19ee))) (q (q (w 0x1b6c3724339845a 0x1c3cf8da687df 0x32741b1841316ae 0x1c19c8832800f) (w 0x2a424188a90942 0x1e441822d05ea 0x2a6303862b0bad 0x13241dc838f1df9)) (q (w 0x36e400280a315d6 0xf4c264422d8196 0x2fc650833981ee 0x20fc61387fa87f7) (w 0x20ec61681ab06fe 0x2baa0d5c3290756 0x132436c80a3199e 0x128400d82d11b72)))) (q (q (q (w 0x132436684831152 0x128400d82d11b72 0x6ac1fd88a90906 0x2ec2508d7f04b6) (w 0x120c2b385651152 0x2182051c2d1000e 0x3cc2d1813708a6 0x21ec53883d10336)) (q (w 0x19142ea85fd0dde 0x7146168a790ba6 0x96c194886d10ea 0xeac05d85630906) (w 0x28c6bf84a30942 0x3902051c0070906 0x251441081ef072e 0x29c45480bb05da))) (q (q (w 0x1c051831f0586 0x1d403b86388147 0x3a0d5c1750df6 0x5240a3823b00f2) (w 0x8b203cc17502e6 0xffc395875d02b2 0x159c2418e090f1e 0x29c2116c3ad0aca)) (q (w 0xa7c030425b81ee 0xfee0538ed71b5e 0xff60c9819b1001 0xf641a9835f0ed1) (w 0xee43cb82310992 0xfec6d384ff0d1a 0x1c5c3e880c7014e 0xadc0ac87b704e2))))) (q (q (q (q (w 0x1d8438787430e4a 0x30424181430e3a 0x1c36c822c8463 0x211405384a10036) (w 0x28c2518833018e 0x18ac0b6422d8906 0x25fc43a823110fe 0x31c406822d10da)) (q (w 0x128400d88451066 0x1c2b184830946 0x6643ef416d8146 0x64c690422d8326) (w 0x8c6191857d020a 0x9fc0358147001d 0x153c6ae8105026e 0x2034118886d0342))) (q (q (w 0xc8c25180bb018e 0x28c0b688211066 0x120c25f849b000e 0x1e2b180a70d66) (w 0xeda051c3570749 0x10dc681416d838a 0x14b429184f71b4e 0xdcc6d34271800e)) (q (w 0x9c613880f3026e 0x5ec4aa82a30125 0x5ee038817102ea 0x369a1b9c0810125) (w 0x42447443b789ee 0xa94155823a8773 0x2bac0a280aa87b3 0xb7c252801d0e2e)))) (q (q (q (w 0x120c0a182b702b2 0x255403c40ab8e82 0x1d40a4823a80f3 0x5164aa817502e6) (w 0x10443db8d130949 0x56627b8da70ad2 0x1e9c3d580ab0f49 0x120c0a184f702b2)) (q (w 0x13fe3a681b88287 0x349229ac49f02ad 0x132429a84a5067e 0x14d66d384370866) (w 0xfdc1f8803d02b1 0x714702415982ae 0xe5c1ca823a8ad3 0x21d418889930b5b))) (q (q (w 0x21ec2f288b303ae 0x10ec26480f319b6 0xc7c6d382c3086e 0x208427b84831066) (w 0x2034291852d014e 0x16d642280070a62 0x14d22dbcd0f10f5 0x13dc24185b506c6)) (q (w 0x14d600385230a5a 0x13dc19480df04e1 0x68429680a71042 0x148c4368531101a) (w 0x127c0ac4271800e 0xd8c6d3891f0866 0x14b429a82711066 0x1c27b84830a46)))))) (q (q (q (q (q (w 0x3c03384f284e3 0x8c40c980dd01a2 0x15f42928105101a 0xc8c35984bf0936) (w 0x1c0538821108a 0x23f429783b70463 0x13ce1388883000e 0x15a472083971289)) (q (w 0x22cc2f2887503ae 0x336c43d84370876 0xb0c1918abd1232 0x13cc42280a71042) (w 0x562279c2711106 0x13dc6d3840d0822 0x13cc41982310906 0x2c2c43f4535800e))) (q (q (w 0xeac24f82d3066e 0x1e840ac87331572 0x8c443685130f4e 0x10dc264843b0866) (w 0x220c27988330a6a 0x566241800704e2 0x1a245958cdb10f5 0x2ac461a8d25056a)) (q (w 0x1324079815906c2 0x13cc4198535086e 0x1c24188450646 0x6aa0acc0a71042) (w 0xbb4179869b038a 0x37c160423186fe 0x2ac419832906fe 0x35e44068e090326)))) (q (q (q (w 0x15f42b385250a42 0x13dc35984bf0936 0x220c0538821000e 0x21b2055c15904e2) (w 0x1ea169c0ab0336 0x243c0d586fb0856 0x5d4179869b037a 0x37c4448ba9185a)) (q (w 0xeda19bc32906fe 0x21b419b880d0a5e 0x2ac16980070a26 0x29c41082711106) (w 0x2a41fd887e85a7 0x2ae438781c50e4a 0x36bc0ab83ab002e 0x10dc26480f501ee))) (q (q (w 0x29c410848305a6 0x2a60ac82711106 0x20cc15b8c350285 0x9c40ac80ab0152) (w 0xec46c84007800e 0x16240c48d208153 0x12fc24d88a90176 0x222c079857d0d66)) (q (w 0xf340548d928157 0x2a629184831b22 0x50e2418cf30989 0x13120acc14b1191) (w 0x9fa138c4831cb2 0xaec36642d3828e 0x2d5c24182dd094a 0xfee1af8e02876f))))) (q (q (q (q (w 0x1282215c2cb19b5 0x120c1e686cd1e4a 0x6840d287de89e7 0x32438b84f28a5f) (w 0xd8c5ab83b70182 0xe444a943b78082 0x254a279c6491b52 0x14d60f5876d071e)) (q (w 0x2032055c5230155 0x190c32f45698a4a 0xf442db8ab88b6b 0xb0c66d45db8796) (w 0xdd41ec867e8c4f 0x185413f81730b1e 0x114c2e181470c02 0x144c00c880d10fe))) (q (q (w 0x3ba478e8ab507ee 0x21d455c8b2712fe 0x1ac033800f0bea 0x1fd409d813700ae) (w 0xf3443d8d550336 0x284262804107a2 0x2ac445886d01e6 0x208419480070906)) (q (w 0x2ae2055c0bb014e 0x21ec25083ab02da 0x1314053882107a2 0xb022c7c0070906) (w 0x20341bf8193066e 0xf342c785130a3a 0x126c44580f7098a 0x1c3598483097e)))) (q (q (q (w 0x2ec05388210652 0x1702055c0ab1106 0x21ec2d5858f093e 0x21d448c81a70c4e) (w 0xb0c67b8abd05de 0xca405d80ab108a 0x21ea055c0a71042 0xeac1e88ab902da)) (q (w 0x1c24184a5098a 0x2ae05580a71042 0x131402080a90285 0x2ac419888b0906) (w 0x196c43f40a9800e 0x16bc2e786150c56 0xeac1f48ab90bfa 0xe4414783a68287))) (q (q (w 0x1a343cb83fb0a6a 0xfdc22f83ff09f6 0xadc648819100c2 0x2554535823a82db) (w 0x21d41fd853504be 0x1c0c67f86330c56 0x153c43d82b71042 0x6440b6887e8323)) (q (w 0xedc44181430942 0x21ec27980a910da 0x20840c983d1079a 0x31c40680bb014e) (w 0x1c9c68987d10e3a 0x324389875b0e8a 0x222c24184c50082 0x2ac41980c1000e))))))) (q (q (q (q (q (q (w 0x2ac419888b04e2 0x1a7c3ee4041800e 0x69c2e940a999b6 0x21142fe85af119a) (w 0xf442ed8ab910f6 0x131402084a50756 0x1c41080ab1066 0x7aa003c0a70906)) (q (w 0x10630c8aeb04ce 0x6f403d869b1195 0xbcc0ba82ed0462 0x40c09b40a79112) (w 0x3f416940ab80ce 0x5b630a85c28287 0xfc20c8c3b31c1d 0xe41f94231881a))) (q (q (w 0x3902138c3d30992 0x7e403c42c18b5a 0x91c16d407983e6 0x16b438c823a85a7) (w 0x2a630080a8866f 0x2ec4303862b15ed 0xb7412281b8876f 0x41466f424585be)) (q (w 0x13ce082895e881b 0x13ee3018d5b0be5 0x14760d084f10275 0x162a29ac6090d85) (w 0x6c568458f831e 0x251450545c38026 0x7d400745db85da 0x18e60c98d5c8c4f)))) (q (q (q (w 0x8a2322c7011ac9 0x8ec15586cd9c26 0x1f741408a41088e 0x1a7c18886031132) (w 0x1b3e35483170592 0x2fa236ec5230945 0x7044df46df8c06 0x1c9632685ee8e33)) (q (w 0x8aa395c18f1335 0x15d4203472d854a 0x1ce605d8ee68e67 0x25fa39fc0071101) (w 0xdfc53047418a4a 0x1d1628988a88e87 0x6123a3c6370475 0x26fc11d474984ea))) (q (q (w 0x9cc4a28cfd14ee 0x6423a5c2270456 0x2f6c4c7476181ea 0x68406f8c2305de) (w 0x40c458477989e2 0x1c14362477b80ce 0x20323bfc60b0efb 0x3a3c8c4831432)) (q (w 0x1dee06980e30ef6 0x1de63bc87911105 0x16123c8cab50fe9 0x1dec3cbc19b0156) (w 0x1cfc27887790386 0x1cb6305872c8ef3 0x1de42418ebb10d9 0x1dee033800e8ef3))))) (q (q (q (q (w 0x1e6630583d90456 0x2ea23cfc06b0ef5 0x1e964d1823b058a 0x17423bcc7791105) (w 0x1cb23d3c5d3125e 0x1e9a3ccc79900d6 0xb1c3cc88750c12 0xbbc4d1837506f6)) (q (w 0xdee06f82f314f2 0xdec3ccc1c510e9 0x30821bdc7790e7e 0x29e417785d1058a) (w 0x1e9e0e28609185a 0x26542e847a990ea 0x182405a86910ba6 0x20023d5c49b10ea))) (q (q (w 0x1eac36e8483145a 0x120c3d480bb01c6 0x1e6439f877906f6 0x268c179437b8ef2) (w 0x1a44336479981be 0x182427880b50d8a 0x19b44b1886a8cdb 0x1e6440587a70176)) (q (w 0x1e7c115822704e6 0x21cc30481c50bea 0x1cfc241877906f6 0x19b62788bac86f7) (w 0x21b4241856912fd 0x1a5433687430ef3 0x19b43bc47a785de 0x1bd420e8c7c8ef3)))) (q (q (q (w 0x1ce43d347a99136 0x19c114473990ea 0x1a7c2f784fb04ee 0xdfc3d28ba903e6) (w 0x69c606887a84ef 0x1e9639f837b0e72 0x1de430181bd04ed 0xdec39c87a5097e)) (q (w 0x30346f442778e7e 0x5023bcc73f034e 0x1de413b47a58336 0x21d439f837b0e72) (w 0x1ce60e2874a84ef 0x18242fa874b8f3e 0x9de1bd873f04ee 0x1b121bdc37f14a1))) (q (q (w 0x32623bcc60b0dfe 0xc44ca47a78d4a 0xbbc3d5c5d30ba2 0x8ea3d6c6910d2a) (w 0xbb417982c5037a 0x1ec630e8e1c8f5f 0x399a13bc2771065 0x2cf425047b38a46)) (q (w 0x1ef66df8dd88f73 0x1c13b82071039 0x1f161e3894084ef 0x2e723bfc4f10efd) (w 0x181c3a5480f88a6 0x37c1bd45f58bea 0x14ec2a5840686f7 0x129416a85c08a97)))))) (q (q (q (q (q (w 0xf6436642d58d1a 0x2a41648899088e 0x295a054c1f719b6 0xd8c30b83b11342) (w 0x1c141ecc27710fe 0x66c6b987968d9b 0x1474068879e8e97 0x1e5e0d084f1027e)) (q (w 0x220a367c1f70d9d 0x1b3643a873f0d9a 0x13ea40ec1d70605 0x13c46b044fb83ee) (w 0x13c452f48318c12 0x3cc698887b065e 0x22262d6896690c3 0x1c44406832f0f2d))) (q (q (w 0x21844188845056e 0x220c39f86cd04ee 0x1c461d88d148d9b 0x77c3cbc3ab1a29) (w 0x20c6366870883bf 0x21b41b1871110e9 0xd8c388486184ee 0x218636688609133)) (q (w 0x220a44eca3f001d 0xf444d5486190c2 0x37bc6bc48cb88ca 0xe3c72148e99a26) (w 0x243e366886c91fb 0x77e38581df1111 0x77a497c1931c4d 0x20c4430810506c6)))) (q (q (q (w 0x77e13b890f0d9a 0x1cb43348c030409 0x1ac0e3822b044e 0x1c2c08180fd001e) (w 0x812334c32f0c12 0x1b34334420584e6 0x243c0ef883110c2 0x313439587f483bf)) (q (w 0x148c1b189df0176 0x77c13b8669865e 0x77e4418831121e 0x1b360c88d790941) (w 0x1892396c6571359 0x11d41e34831966a 0x243e237840690c3 0x169a4b1c3970635))) (q (q (w 0x1aa427d496788ea 0xcbc3bf4115822a 0x36023bfc73f09f7 0xf6443a49878c12) (w 0xcbc27886c50c12 0xf663bf873f03be 0x18245558aed0e95 0xf6419784f10d8a)) (q (w 0xf6639f81df0906 0x1b7a3a5c14b02e1 0x182435f477f864a 0x21ec7228668931f) (w 0x21b439f82770906 0x1b7e19786de8cd3 0xf640ef873f0cd2 0x1d7470441df9106))))) (q (q (q (q (w 0x19a60f3893e87b3 0x88a4c9c18f16f1 0x1b416081c10552 0x344434b8718932b) (w 0x23a425047198df6 0x15942b384830322 0x9dc24183390182 0x1b3668986cc91d3)) (q (w 0x1292020c75d0081 0x3dc4d0c0f50322 0x1c3c3a682449433 0x292e72a81b8943f) (w 0x24fa3a7c74f0e4d 0x17da528c38f0722 0xe3c0dd4a6187ca 0x1cfc380886c8377))) (q (q (w 0x155c1e34a6b83be 0x24bc1c085d70e32 0x203430481c10c6e 0x21ec46589f310ea) (w 0x126c08286cf1112 0xc9436c89ad097e 0x77c39f8a6b108a 0x29ac474871984ee)) (q (w 0x29c402087209113 0xeb419c8e0907fe 0x159425282070766 0x120c53587190ace) (w 0x159c4448a191112 0x29ac24187190aca 0x1b3a444c88b0083 0x3740bd46cf864a)))) (q (q (q (w 0x1fd20bdc06d115e 0x22240798c4d0b1e 0x26b4232832f0082 0x29ac0ef86d90e7e) (w 0xec450f458f8176 0x3dc07a88fb0766 0x1c6415b858f1116 0x1060208277040e)) (q (w 0x238a2c7c4f10b49 0x1b1c3dc4719864a 0x120c1d885ab05aa 0x1b1e197866c85ab) (w 0x20f23bfc77f10f5 0x21d23bfc77f0dbe 0x21143bf82d5130e 0x1040ef873f04ee))) (q (q (w 0x1b1e363886c8eff 0x153c3dcc0c71019 0x182443a87a91cea 0x13c4197868f0d8a) (w 0x120c43686c709f6 0x10436f887a89f7 0xf1443f46c78e7e 0x22121e2ccd1131e)) (q (w 0x1b1c27d848311d2 0x77c39f80410efe 0x267416f46df84ee 0xb5443a8609094a) (w 0xf441e286910dbe 0x10427d82b7065e 0x9dc3bf81df0e7e 0x17b2020c6c70906)))))))) (q (q (q (q (q (q (q (w 0x10f42d141df81f2 0x113c4ac4277888a 0x28ca16ac6510896 0x9f414082831266) (w 0x119c53e43c58ca6 0xf1616a83c489f7 0x1f5a363cd5916fd 0x24043dd436b86d6)) (q (w 0x2ab44d746df85c2 0x1eee12a80988eff 0x22262e78d710ba5 0x8ea3a9c1d70ea5) (w 0x1a5c3698bed0c9a 0x192c203488b8c66 0x238e319823a9197 0x377a474c2a71455))) (q (q (w 0x92c33f48fb8d5a 0x16bc6c68bfa9203 0x24042e8492f8c0a 0x150c37d4901861e) (w 0x39d443a49338da2 0x393c43d49878906 0x26762ff898f90ea 0x1bfc445890b12fd)) (q (w 0x23e44658bec9117 0x1bdc40686970da2 0x1bfc24188751116 0x222e4c78987018e) (w 0x242e1a88eaf10e9 0x222e485899d1115 0x20ca4cec1d70be1 0x35b439e488b9116)))) (q (q (q (w 0x153c0d0864511f2 0x1bfc436880d09e2 0x19162418e75018e 0xec432283510f99) (w 0x209a322c8751116 0x13c41c3473d8852 0x39ac41548f98bfe 0x209c39e882311f2)) (q (w 0x1bfc44586451052 0x17446c38d748c8b 0x1bfc53686970b9e 0x30c239ec6050c56) (w 0x16a42f148298102 0x21140f089c70b9e 0x1814289862b0906 0x18142f5887b07a2))) (q (q (w 0x18ac674892f0dfe 0x16b40c245e38936 0x23e617a89269117 0x178e41085e30c89) (w 0x120c6f78af11b25 0x41409c46458762 0x178e2f18880925f 0x1b024d7c5f917e1)) (q (w 0x1e0a4e3c6a9064e 0x116c2c54a198b5a 0xc9c082813e88b7 0x28ae1938aa4943f) (w 0x326a3a3c6d30e8d 0x21ea535cc030c7e 0xe3470d4a9597ee 0x19163228874953f))))) (q (q (q (q (w 0x21fc54a846514d6 0x64c09483c4952b 0x17ec60185eb17d2 0x15f443a880d18ba) (w 0x27cc25f86450b66 0x29a40b288c88bd7 0x101c1018047010e 0x24cc34d8557062e)) (q (w 0xcdc31b86f70dfa 0x1aa419381051522 0x21e0c9856305ea 0x120c12d89a10991) (w 0x2a444aa416587a2 0x21141938105010e 0x21d40c98165010f 0x159c2b1880d10f6))) (q (q (w 0x120c73a89f30aca 0x120c12d86cc8c6f 0x64c04386cd8182 0x158c4c7880d10f6) (w 0x17ac31b85650ace 0x2382043ca9513e6 0x21c41045eb8572 0x18de2788c5c810f)) (q (w 0x21d244dc41d1135 0x18de2418e750c6e 0x68462e890b1ac5 0x31c40684f10a9e) (w 0x21c43686370176 0x1be43a386fc8c6f 0x3164454474792aa 0x21b45fb856309e2)))) (q (q (q (w 0x22a631b887b010e 0x6842a7824f0b41 0x22a4063880d09e2 0x120c43d886d07a2) (w 0x1bd2043c637010e 0x21c410424f9136 0x18de0fd8962810f 0x226e00483c71111)) (q (w 0x26b2454c19f026d 0x1c0443686d914d6 0x19841d68ae89217 0x2a4419b823d07e2) (w 0x64c4228327020a 0x158c2b3856502ca 0x242c43d83d117ee 0xa6c2418e7510ea))) (q (q (w 0x26b423289f3101a 0x596380886d0db2 0x29a2322cc030c89 0x64c42283271292) (w 0x2fdc32085650d9a 0x18fc322887b07a2 0x20340b280bb1a8e 0x26b4436829b13e6)) (q (w 0xe2a0b2c7010db2 0x19162d6823b0592 0x20cc4108165010d 0x18fc6a340878bc6) (w 0x190472e41659806 0x1b360d482da8bc7 0x18da485c91f1081 0x143c24c46378d5a)))))) (q (q (q (q (q (w 0x25841a780b7816e 0x164109450f8592 0x2141418a6092c7 0xb457d42838112) (w 0x276627189d89343 0x38ea4f9c2c31c19 0xc8c1dc4a6189be 0x29a63568b5a8773)) (q (w 0x17d2535c6af1c79 0x15cc73745f58652 0xbee00682fa952b 0x363a4cac3231329) (w 0x9ec1414aa58c0a 0x9fe0c9827e8507 0x2a2053c37f014d 0xf4c78840a98c02))) (q (q (w 0x5ee0ca817a9557 0x2e52558c37f11c9 0x12ec2e68c250012 0xbb434d86fb0d42) (w 0xdfc07682f30aaa 0x172452e83c8957b 0x1a4c25a84230d8a 0x1a3c2a386f509d6)) (q (w 0x23b22e4c701145e 0xdbc70548ed9af6 0x2a562738a9495b7 0x50a17dc40505f5) (w 0x1a94673414381a2 0x59614d816495bf 0x64c0e788ad0789 0xcb456f8ab10e86)))) (q (q (q (w 0x17ec05a886d1806 0x14942c643c58d4a 0x59443f4ae3831a 0xcb405a8adf10da) (w 0x208435289870bf6 0x1a4455240b5810e 0x27dc09b416597ea 0x2a9619680df033e)) (q (w 0x1fd455289d11019 0x21b44bb805700be 0xcb40b2887f07a2 0x274624d89870906) (w 0x35b42d08635113d 0x1a3c0cd87450dea 0x2744380866d09e2 0x21ec4108987065a))) (q (q (w 0x2b3205ac087016a 0x17449e466d9cda 0x1bf436988e28e8b 0x2d244fc9550df2) (w 0x111c74c40b58082 0x238e6f08d0f0152 0xcde2d68a85066d 0x192205ac0b51101)) (q (w 0x13cc043493d9cb6 0x1aa419380b50176 0x312415a8302930f 0xdec2b449d186fe) (w 0x59455c88751afe 0xdee196849b0dfe 0x20341bf81930cd9 0x19b624188750e82))))) (q (q (q (q (w 0xf444bb4a858176 0xf14703887b00ba 0x3dc16884bf02a6 0x2b8c4064977908a) (w 0xcb45428977154b 0x19b24bbc82108ca 0xf1443d466d865a 0x211425f89d103c2)) (q (w 0x11944bb866d154a 0x2ec410837b10fe 0x2d4043898710da 0x1a409c437b9102) (w 0xdfc6c28b32878b 0x1f643d2466d8a9e 0xcb42788bad0d2a 0x21c1bd80b50176))) (q (q (w 0x25de457813a8f4b 0x83a4c3c4f10336 0x21fc4e8c1e10536 0x1a545438986950b) (w 0x1e9419684f1175a 0x21c1bd80b50176 0x208c06387fa810f 0xdee3dc8832816b)) (q (w 0x2bfc0ba877f1b75 0x19b4381837f0a9e 0x1d263a489588cdb 0x316a043c0871101) (w 0x104043477f8dfe 0xa5c147876e810f 0x1ebe4a287ae8f4b 0x16824c3c419078d)))) (q (q (q (w 0x21a552c53b0ade 0x34244d74087800e 0x53c2884acd8b5e 0x2b8e19180a8829f) (w 0x2b964a28af90475 0x27a236fc1af0dbd 0x6dc3ea4aed8926 0x341a57bcf0905c2)) (q (w 0x3cc55b4af98e02 0x2bee238859e956f 0x2c7629f8551080d 0x2c7e06c849311e1) (w 0x2782017c02f0979 0x1c0c43649e1871a 0x1c407581749643 0x2cc60d6871c9647))) (q (q (w 0x15d4599c0830309 0x61421f809a966b 0x8fc3304b378106 0x9d411d4b39848e) (w 0x2bde1f58af684eb 0x2cee1aa83650ed9 0x6dc6be83b511d5 0x2cf620c83c891d7)) (q (w 0xea25a1c2b905b9 0x2d161af82e1047e 0x247a5adc4651d25 0x10c2654b5d86be) (w 0x1c5a5b8c0f70606 0x262c4524b7980ba 0x262e2aa88f1097a 0x359a5cac3bd080d))))))) (q (q (q (q (q (q (w 0x1c4c7904b9d8792 0x2f7e3c283ba9753 0x155436884911361 0x6bc0d48d289363) (w 0x13ac62e8a1c97d3 0x29942644bf18e02 0x3e634180f894cb 0x2fc6275877f17e1)) (q (w 0x2c8c0d580771739 0x2fa20d5c55502ea 0x281c1e44b9d856e 0x17dc10d85ec940f) (w 0x107464684ba8437 0x1224263441d8832 0x1c3c39480cc97d3 0x2fd400c82da97eb))) (q (q (w 0x30362458e289803 0xb6a610c1950289 0xf4c4ff4c238d16 0x3cd424584c6984b) (w 0xa6c6574c2d97ea 0x31660828cda9863 0x31f619182dd056a 0x12441f883ab19b1)) (q (w 0x7fc02a84070796 0x18c03f847708e2 0x3543f0800f122e 0x11c622984ed01ca) (w 0x9bc1b58037001d 0x11c414d8c9b0746 0x2ec2b1859f08a6 0x13b42a380e501aa)))) (q (q (q (w 0x11c60c5818906c2 0xf4c38a81ad1041 0xbd423888a3098a 0xb7415d868b05c2) (w 0x2d1a238c3610176 0xe941c6800f122e 0x1ab416e82b508e2 0xd8407280d50176)) (q (w 0x21fc05d836118fa 0x11c643680e1101a 0x167a23bc3230819 0x372c2038a05089a) (w 0x124425e83bf005a 0x3a9a38ac4ed096e 0x14bc38a800f122e 0x11dc3fb8a630fbe))) (q (q (w 0xeac25b8493100e 0x167a502c4ed097a 0x17dc2298b950896 0x29cc02483f70c26) (w 0x4240ff813900ae 0x13b425e83ab0d5a 0x24be013892e968f 0x11dc34e8b47157d)) (q (w 0x124450281a1125e 0x151c27684bd096e 0x3cc1858a64940b 0xc2e35681410272) (w 0x299614d829f0fc1 0x1f6c5328a811035 0xc2a40dc189034a 0x3c1e180270c26))))) (q (q (q (q (w 0x120425e881b168e 0x1a7424984770922 0x13b425b8a0509da 0x3fc215430b8a8e) (w 0xc2c436442b8646 0x252185c83308e2 0x31c441f447180fe 0x31c44224477900e)) (q (w 0x206e05d80e1101a 0x2816276806b1175 0x281400780671175 0x206c2768a9d0926) (w 0x1f8a40dc30b0662 0x2032502c7fb1986 0x2994502891f06c2 0x3c5e988b100ce))) (q (q (w 0x35407280e108ee 0x206c66f84ed0176 0x11de41984ed0616 0x206e06a80e51159) (w 0x504220821b0661 0x10640078027080e 0x13242b183cb0b3e 0x3cc2a3819b098e)) (q (w 0x1a742408693175e 0x206c54e84910926 0x1104203421b89da 0x40c10d481b8832) (w 0x2c2210dc4770616 0x86c436430b81ee 0x11de1b083fc8437 0x35b43da8475080d)))) (q (q (q (w 0x1c0c27685470b4e 0x86e10d87b58336 0x1b4c31986370475 0x1b4e37c86fd0d36) (w 0x1f34456c0bb1589 0x17a41704a058dbe 0x1c722f4c1af0f9a 0x86c4364a658186)) (q (w 0x1a641e48cd88437 0x17ec2d387a9191e 0x151c38080e50256 0x1a945f885c915f2) (w 0x4fa3d4c4ef0efe 0x13c09c4ac595ea 0xf8403d8a3300c6 0x3c2038df915fe))) (q (q (w 0x1a6401684251882 0x31d458f84bd18f2 0x3842aa817302ea 0x1dfc1a883611002) (w 0xcbc3d34af589de 0x86c3d4886c9613 0x2d1e04388550437 0x358a51dc6151475)) (q (w 0x24aa5f8c0e10aaa 0x30243624c79856e 0x18ac2fc8acc9813 0x1fd4239867a98fb) (w 0x22b645687c29917 0x2cdc0be89310309 0x2e3c2ea49318102 0x18cc126867a971f)))))) (q (q (q (q (q (w 0x32361b087fa8c67 0x1de264cc4af0b9d 0x2e523bcc4ef065e 0xede5d883b70da2) (w 0x12bc5ca86d11761 0x18ac6018bfb0c96 0x20742f94ca18efe 0x13bc1968c08903b)) (q (w 0x12ec1d587c29813 0x1be437e86990c2a 0x12ec05d82689953 0x175473c84ba84d3) (w 0x2ebc0198cdc996f 0x13b4161831f1c66 0xed42e04cc381ce 0x122444245c18362))) (q (q (w 0x1a8455d83c8998f 0x30ac0738329175e 0x5c255dc54709da 0x17da588c4bb1622) (w 0x333e32881fd07c2 0x31a2668c4ef138d 0x1d7c46c8ce90d2e 0x1d7e302862b1762)) (q (w 0x313a375c4ef0dd5 0x313e275854718d6 0x29c2634c2b51255 0x367c5724c6b8d16) (w 0x222420083c699cf 0x2d6439b871c9113 0x1a2c15c82bb0036 0x6bc49587cd05c2)))) (q (q (q (w 0x33be22e877699d3 0xd8440685551951 0x342c49580bb06a2 0x612654c2b71042) (w 0x101c2d6817d0a1a 0x11cc156808f08f2 0x17c3fa81050332 0x19dc33a8287042a)) (q (w 0x366c51e863f0c2a 0x23e4108845035e 0x6341b08ce90fb5 0x1764307808e8a1b) (w 0xd44634408f8d66 0x227c08286d30c6e 0x2114286880d0aaa 0x32a4047882110f6))) (q (q (w 0x7a047c87510da 0x19d60d883b500ba 0x19de11a82a70ac1 0x2b946f6825f1675) (w 0x144c28c878f1b3e 0x162c2c48dcf08aa 0x2cec6f646d3831a 0x1174294858c913f)) (q (w 0xe4414483a698d3 0x31a43c7889f913e 0x63436985670aca 0x20cc4768821101a) (w 0x366c142887a8da7 0x2b9412f82a70c8e 0x1ddc3fa8d9f0f96 0x115423385130a32))))) (q (q (q (q (w 0x31a432b858b0b12 0xa143fa4ae5831a 0x366c143829910f6 0x97c59d86470752) (w 0x6640f642858cae 0x119c3fa81ed81ce 0xa1467385130b1a 0x15943bb878f0f96)) (q (w 0x6346348ae50ace 0x23b4410880d108a 0x23e04786d31066 0x21b2142c05f19a9) (w 0x2cec1d4408f811e 0x23e04788748da7 0x30b2572c5551019 0x2d643694ca99e36))) (q (q (w 0x26412c85608da7 0x9661a1817c8133 0x2914442820b1845 0x20c143809a8ac3) (w 0x15842c183a90332 0xfcc3fa845300ae 0x21ec1e884fb07e2 0xeac5ca88210ac3)) (q (w 0x1a641688c7d04d2 0x23641a88bb10da2 0x2aa417484ba84d3 0xa1c14c8c8a85d3) (w 0xba45ca864f0752 0x20cc6738efb031a 0x1b4434c862b1042 0x9a446c83511762)))) (q (q (q (w 0x1fd40cc809884d3 0x114c33d8407089e 0xea42c682870532 0x2084572818d06a2) (w 0x154429f85550c56 0x175204cc2690a26 0x15841d581990f76 0x20c325864f0476)) (q (w 0xa6422987f50cf6 0xd841d4858d050e 0x20844068407031a 0x2645368b690d2e) (w 0x154429f85550c56 0x251204cc2690a26 0x260433d42e98c9e 0xba42b0c3a9050e))) (q (q (w 0x144c3158833080e 0x2641a885510a7e 0x63440642e984d2 0x238246cc5550f77) (w 0x16242c6856508ba 0x193c2b0836506aa 0x10bc0e5823b04be 0x20342038833171e)) (q (w 0x29b45b486970d36 0x144c31588d905d2 0x9a42a8853f0aaa 0x8ea047c08f0132) (w 0x23c4364099854e 0x20845028832811f 0x22b436f426990ea 0x208414d887e85d3))))))))) (q (q (q (q (q (q (q (q (w 0x15861a883558752 0x18545ad464f811e 0x9a2456c87f0dbf 0xd4445686f50d32) (w 0x22b6476880c84d3 0x193c0c6882104d2 0x1eec2b04269811e 0x9a604782690aaa)) (q (w 0x1e3c41986d31159 0x21d4230826f05d2 0x185434c8e930cba 0xba614d86fd0df2) (w 0x6ec3fa81ed1089 0x30c4419846b0f1e 0x7b62b3856508c2 0x2ba4470826f0cb9))) (q (q (w 0x20341b281ec88d7 0xba428985550b1a 0xccc5e085670aca 0x21fc14d83a9074e) (w 0x2fc440641ed9042 0x7b40c4818d05d3 0x158636f86fc83db 0x7b6047826903d9)) (q (w 0xb6a134cc0d17e9 0x303415b8b711662 0x23c43f465d8376 0x1b4e15b86cc811f) (w 0x32a4752465d8cba 0x20343a3825f184a 0x1974572829b010e 0x1976419829b0746)))) (q (q (q (w 0x40c65b83c3001d 0x2040c386970d32 0xde40a189b10dea 0x1fd42aa83810e8e) (w 0x160c3308615101a 0x6340c4865d0ac6 0xa6c1d1838d031e 0x7b40c688ad06a2)) (q (w 0xde6047864f1042 0x159c2b2846108d5 0x30fc28985890b1a 0x30c41b2883311ba) (w 0xccc2d980870db2 0x15542b043338536 0xcce1998461901a 0xe9a235c26f16bd))) (q (q (w 0xcce14d82190666 0x2084199818d08c1 0x23e047837903da 0x21b20f6c0e70975) (w 0xc7c279408f811e 0xa5c0dd433381ce 0x233a1bcc3a9074a 0xde41a88b3b051e)) (q (w 0x1a45e244618f1e 0x193e6ed85368ac3 0x5760ae815b05c1 0x2b4232ec063026d) (w 0x310236fc05d076a 0x3b8237cc55515fe 0x228c5b84747981a 0x1d1e60687210e8e))))) (q (q (q (q (w 0x228e32083d71165 0x22b66cd8ccb152d 0x1d1c0af81610ce9 0x57e0c685891bda) (w 0x1ab40088ab712bd 0x57c4228e33063e 0x22b443d850d1066 0x1e3c3c983ff0f96)) (q (w 0x162428c8dcf0eee 0x143446e8455031a 0x2084043818d0b16 0x57c32b870c82bf) (w 0x57e2be808f0d66 0x281c0318abf0975 0x20403b80710136 0x3840a282a7171a))) (q (q (w 0x58640687f50aaa 0x6240c7867588a6 0x1b6432785890b0e 0x101a459c15f010e) (w 0x236623c88cf88e6 0x63c476c7f502c2 0x5824c0c58b0312 0x203423387f5033e)) (q (w 0x22cc27a898108a6 0xdfc41948b382be 0x105449987c3140b 0xebc33585871302) (w 0x624406816108ba 0x20844598dcf031e 0x19ae2be808f02be 0x100c248814b1621)))) (q (q (q (w 0x15542c589810312 0x1154459c80d01c2 0x1acc386815f0cd6 0xbba0afc57d011e) (w 0x2c004869317fa 0x38cc199831f0586 0x14a43c7889f108a 0xcca294c18d0a26)) (q (w 0x22b4422887b0d5a 0x1ddc3c787cb113e 0x11742868833031a 0x237441985290b1a) (w 0x15942b380870cae 0x2084286818d02be 0x15f404786b30e1a 0x3a34327899a8a1b))) (q (q (w 0x26c4476818f00be 0x21c36c880d0326 0x1c342b285670ac6 0x23c359815f0a1a) (w 0x19da0afc8210afa 0xa9c629450d8102 0x19ae24584c88a53 0x2dba33bc4550b15)) (q (w 0xa441d448ad8c36 0x57c43a436586ca 0x175c2d7861082bf 0xeac30a81a70baa) (w 0x17c53e8661042a 0x301c1f9429d853a 0x260644283d10902 0x1a1c2ef81dd0c8d)))))) (q (q (q (q (q (w 0x177e44283d1148a 0xf4434383930995 0x1b444654393910a 0xef45668de50df6) (w 0x26bc2e783331306 0x21ec2fc85af0d5a 0x208444f85df108a 0x1c34315878f0f9e)) (q (w 0x2f0428c845308aa 0x23c35985890b16 0x177e634815f0afa 0x191c15c82090bc9) (w 0xd843ed828916b2 0x191c2f242098f9e 0x2514188825f03ae 0xc7c34782ed17ca))) (q (q (w 0x237441983330586 0x1f3c04383d10412 0x55416d4209820a 0x69c41983610fb6) (w 0x21ec35689af0666 0x1e3c44f88450412 0x1c3441086570c56 0x1acc2ef85670aca)) (q (w 0x31a40af857d011e 0xe9c1448b3a82ab 0x4140c2838d074a 0x20c0cc889f108a) (w 0x208420387f50f1e 0x119c22a85630aca 0x14fc2a8858d0b12 0x55663481550a26)))) (q (q (q (w 0x8262b285190b11 0x38461085f90a51 0x18ac40687f510f6 0x377424488850667) (w 0x21c36c846708aa 0x1acc386815502be 0x144c6e7857d011e 0x14a62c584530b12)) (q (w 0x2045d08bc50135 0x119c3fa8c21054e 0xcca2efc19308a6 0xfc43fa83d108e6) (w 0x3a34208840700be 0x177c2c6864f0812 0x26c42aa80e10286 0x1594410880d0326))) (q (q (w 0x1c3429485630ace 0x23c35980870db2 0x5560aa815f0afa 0x5c24580590e1d) (w 0x37bc3d084c507ea 0x14a63278537079a 0x291c0eb83031089 0x199c3378c210be2)) (q (w 0x130419987f510f6 0x3841e883cb0d16 0x24c413c85f08983 0x19cc333866f1842) (w 0x38419987f510f6 0x203426084c701e6 0xfdc1e583d100ae 0x161c294841107e2))))) (q (q (q (q (w 0x62404384bf0db2 0x20840aa818f031a 0x9e62be808f02be 0x130622983d10665) (w 0xeac5788b7907e5 0x1314240848b0976 0x1e4c40680e10982 0x63413c845508ba)) (q (w 0x57c4108155031e 0xccc46c87f484f3 0x13d424488850667 0x63c0c6815f04f2) (w 0x5540c68ae502aa 0x15f404786b30e1a 0x373433785ce84f3 0xfc402b83ab0136))) (q (q (w 0xf4404082a707ea 0x155407083331842 0x18ac40687f51362 0x9e42c1870d0ac6) (w 0x5540c4818d031e 0x15f404786b302be 0x57e18f895e82ab 0x1a1c24489391b31)) (q (w 0x796522888503ca 0xffa13cc0c311d5 0x162c22a8dcf0e8e 0x31c2260c5890a32) (w 0x130626085298186 0x58229bcc01123d 0xca43d74673845a 0x130441988dd0da3)))) (q (q (q (w 0x1b40cc8d6902c2 0x55404384670fea 0x1ba20b0c58b08a6 0x19d445947a18106) (w 0x19d60c4818d031e 0x35ac0a2416182c2 0x1e8c6b7414581c2 0x22141c984890eb6)) (q (w 0x2a41c9887a8f47 0x1e4c19181050eba 0x81c25f8209108a 0x162c22a8dcf02aa) (w 0x119c22981610ce6 0x1b42054c6750b16 0x30820b0c82d11be 0x584260880701c2))) (q (q (w 0x1fbc03681991ad2 0x5540438bc108ce 0x144c2c584530152 0x375c09b44c18b12) (w 0x193c070819f0912 0x9746fb4673900e 0xaa466d809d0e1a 0x7dc16081050332)) (q (w 0x1e4c3ae839310ee 0xc8c03686730412 0x1154233883f0fde 0x1acc04386d91782) (w 0x2a40aa82070afa 0x144c2c584531b9e 0x313212ec4c10b12 0x6643f142c1820a))))))) (q (q (q (q (q (q (w 0x3c081827e8983 0x10fc03881670286 0x20415189f50126 0x1b461081ab1ad2) (w 0x63c2aa80e10fde 0x6ae0c4857d100e 0xba213fc5c317e9 0x1acc48f83510e1a)) (q (w 0x1f2174c1890afa 0x24c04d841f0042 0x20415181f300da 0x1ebc3ef8805046a) (w 0xba44198329014e 0x36741e883d304fe 0x144c6068189010e 0x6340d584650b0e))) (q (q (w 0x9740c781550152 0x2ec17488c08043 0x2a4043818d0042 0xc8c422402184ba) (w 0xb043ef42e982aa 0x5ec62642c18ff6 0x10ac713800e883f 0x107c3f187ed020a)) (q (w 0x144c0c482c10156 0xba40c784650b0e 0x144c0aa8d9d07a2 0x2032174c4650b0e) (w 0x6ac174842b81c2 0x2a40aa8021031a 0x20c32a402184ba 0x66403686e91ad2)))) (q (q (q (w 0x14a441940a98cf2 0x6ae2fa83ff0e8e 0x1d1c6b4852902c1 0x1fbc1ff806d0332) (w 0x115423385190356 0x16246e78bc108a6 0x840aa80870b16 0x7941994161831a)) (q (w 0x21c36c8ddd09ea 0x845e08dcf02c2 0x144c2c5846708aa 0x5143f741ab8b12) (w 0x144c11681ab100e 0x16245e0845308ce 0x5160b081550b16 0xf44333899110f5))) (q (q (w 0x11cc6ce83b70796 0x8d411c8d6908a6 0x1fd4070806d1842 0x63c5728607101a) (w 0x58401081550357 0x1bf20f2c1450312 0x198430a825d8e1a 0x247c28983510742)) (q (w 0x21fc232827f0b0e 0x1acc04382b716e2 0x5840f28c0d0afa 0xca4053427f828a) (w 0x201c4168555014f 0xca42fe873885d3 0x1f7c3fc880500da 0xedc0538832876f))))) (q (q (q (q (w 0x161c2898d9d07a2 0x9fc46082e908ca 0x5140c481e5031e 0x840aa808702c2) (w 0x208c471882a814f 0x3ab20a2c20711e6 0xe9413182a111a6 0xe4c0a283610fb6)) (q (w 0xffc3c087630eea 0x373c22a84670a32 0x81c25f858b0b12 0x5540c686570bea) (w 0x21fa0a2c0a70042 0x5160a2818d1782 0x5864228ae310f5 0x193c24484c701e6))) (q (q (w 0x16246e784550f46 0x21c25f86d90b16 0x107c3f641e5840e 0x7940c481aa84ff) (w 0x514053802102aa 0xc8c03686728357 0x1154233883f0fde 0x162c2c48dcf1782)) (q (w 0xba62db884483cb 0xe4e2aa80e1083d 0x20fc40387ef0646 0x39406a8626876f) (w 0x23d43ef82c1132a 0x24c220fc2070ff6 0x5ec2f882a30502 0x17f403c806d1842)))) (q (q (q (w 0x1e6070883d0fc6 0x1e41918d0f04fd 0x3846ce83cb07a2 0x11942c38513083e) (w 0x7940c4818f076e 0x1b6405381450356 0x5542be8087097e 0xabc05440218042)) (q (w 0x29e07a8ebe80f3 0xd843c781bb0749 0x267418140a998d2 0xf2c26186011196) (w 0xebc2d583f110f6 0x163432784091d1e 0x26c42ef85650ace 0x203407081930286))) (q (q (w 0x1b6443a83fb0152 0x159c2b18155010e 0x51601082b70aca 0x2d4458e822d0f41) (w 0x8fc470417b8db2 0xe9416d8391071e 0x119c0bd87db06c2 0x144c2c6845308ba)) (q (w 0x15942b38155028a 0xcea0a2c2b70042 0x229c1818391071e 0xfc413884c302f7) (w 0x3a3c1d786870b56 0x159c1fd80a90c9e 0x11942c682b70aca 0x1b640a2887f10ea)))))) (q (q (q (q (q (w 0x840aa8207010e 0x1ddc1358b9e828b 0x1fd20d5cd9b152e 0x21ec14a8d0100da) (w 0xea41d28d9b0376 0x1e3c3e58b3b0c8e 0x203412f8c690eee 0x21d41948abd0f5e)) (q (w 0x21c32b883311ba 0x842b2856702aa 0x2cec1bc41e5828a 0x1182138cc690f1e) (w 0x9c213fc46518d2 0x2af43d7880d04be 0x20cc46e887f0652 0x554043814503ca))) (q (q (w 0x51601085650ace 0x1f6c1b08ead0151 0x232c2f840a9856e 0xf44181887b03ae) (w 0x10441f883cb0986 0x159c2c6864f0812 0x50c2ef41e58aca 0x64c4d881e50aaa)) (q (w 0x181c054880d01c2 0x158c0aa80870db2 0x51401085650ace 0x5c1dd40a9856e) (w 0xc0a0f2c3f507e2 0x79426183d11b52 0x1ddc3c387cb1b82 0x11942b285671c12)))) (q (q (q (w 0x1f2c1c7876484e3 0x130c1e88649114e 0x19841f8828f052e 0x9c420a84110cb6) (w 0x11942c682b70ace 0x21c36c80a910fe 0x2a60a285b30042 0x9fa138c5f51065)) (q (w 0x1d0c177880d0d36 0x237443f81c50652 0x51405482711066 0x15942b38155010e) (w 0xf646d140a98042 0x16ac32183f51d1e 0x11941e88d9b152e 0x6ac2d58e8e828b))) (q (q (w 0x9c625f865702c2 0x390411a869b1a35 0x144c0fb8a1919b6 0x11940a2858d10f6) (w 0x414138887f0e1a 0x1acc42288750646 0x159c0aa82070afa 0x51605480210aca)) (q (w 0x9c60f287871c11 0x9fe2c683f10822 0x114c23380790fe9 0x238c0b083d104fe) (w 0x16cc04386070c56 0x12fc42281050646 0xf2c1e882e880f3 0x9fc232887e82c3))))) (q (q (q (q (w 0x5842d9808700f2 0x840aa80a9028a 0x1c5c053866a80f3 0xfc41da83af1c12) (w 0xd62054c3d11d86 0x3b0c5fa81458916 0x514389416187a2 0x20720a2c0610e4e)) (q (w 0x91213fc3cb0986 0x5c0b080610e9e 0xf4476183f107ea 0x5c0a24161856e) (w 0xf4476183f107ea 0x1a3c34b85f6828b 0x11f45bb824f0882 0x35a40f9870d083a))) (q (q (w 0x26c40368c2111da 0x20343fa855501c2 0x2a443d818d031e 0x5542be86b310ea) (w 0x1e42c181890ac6 0x11042f840a98042 0x1c3420e847d16ee 0xccc2fe8d6903e6)) (q (w 0x26c443d806d1842 0x5843fa855501c2 0x16cc0c6818f101a 0x15f435980870152) (w 0x6242b18155040e 0x8601080790b06 0x20cc1948abd0f75 0x8603c81550042)))) (q (q (q (w 0x63c40683930fe9 0x5544228323031a 0x14da010c02100f2 0x1fc0074079856e) (w 0x5566e685ce8153 0x1ed40108b21011d 0x584386808e82c3 0x2ec6f9408f8d66)) (q (w 0xeac30d8baf15b2 0x6bc4ab85c1147a 0x20cc27689b50b56 0x584410887f10ea) (w 0x330c4224245811e 0x208412288751cd6 0x33944424245811e 0x1fd43438453034a))) (q (q (w 0x93e6488d991936 0xeac2e7869d19b1 0xa3e74983f10c2a 0x12242458b2b0e89) (w 0x221444b89810d0e 0x1fd40d2859f0ac6 0xa3c229845f08d2 0x151c276824f0c82)) (q (w 0x914410887f07a2 0x23c35981610c22 0x38425b408f90f6 0x916023831a82c3) (w 0x21b2127caf314e1 0x19640a2428f8042 0x16f46d342a3853e 0xbf444b8a710912)))))))) (q (q (q (q (q (q (w 0x1c740538b9a85d3 0xcce1c781bb0ed2 0x21fc45182e9152d 0xd8415183a285d3) (w 0xa8e43f880d1b36 0x1e434c83510df1 0xa8c0a980e111e2 0x8404382e915d6)) (q (w 0x13b4103819b1d86 0x2dac09e42a38f6a 0x93c1948baf01e6 0x21c41988dd07a2) (w 0xa8c01082e909da 0x21d4147808f0f6a 0xa8e3da828e849f 0x4fc174c0d50ef5))) (q (q (w 0x66c082840d14b6 0xcee422832309da 0x93e127828f011e 0x3c5ca856305f5) (w 0x124c24883c3110a 0x2ec54e8baf0902 0x13b44068361123e 0x3c03388ee86b3)) (q (w 0xd640708b1f1d52 0xd662a384ed0336 0x50409f80e51231 0xc8c276806d034a) (w 0xd6419d4379908a 0xcee147808f049e 0xd6651382fd0bc9 0x2a740e283291a81)))) (q (q (q (w 0x21c27688dd1066 0x23c127828f0676 0x2d2c178408f90f6 0x12f430a86a10756) (w 0x93e07386fb116a 0x860108b47011d 0xcee3e68d430f85 0x2b040be834d18c9)) (q (w 0xa0c38a838d0306 0x25143fa83a31bf6 0x298c336835106ee 0x21fc14d819b049e) (w 0x23c25f882110ea 0x30ac34e86990d26 0x39c5d783ab0a8e 0xa8c359861309da))) (q (q (w 0xbc20c1c28f0042 0x2f6a127c6fb15aa 0x2ebc1df800f0336 0x39c1948abb16ce) (w 0x60c010828f09da 0xa0e0508bf48307 0xa8e37d85cd05e1 0xa8c0078ccf1289)) (q (w 0x124c24883c3172a 0x2ebc34986990d42 0x16bc27680e71856 0x23fc54342a38a8e) (w 0xa8c010434d8786 0x860478183051e 0x208443d8e6b10e9 0x60e0108880811f))))) (q (q (q (q (w 0x60c147cce31089 0x23c42242a3811e 0x183437f84ef138e 0x12da047c2a30c1e) (w 0x280c34988c30de2 0xa8e07384ef065a 0x265a1c9c3610431 0x1a9437f83af8bfe)) (q (w 0x2b421dbc08f0306 0xf66232829b160e 0x10760c6818f0fbd 0x32bc40680e11315) (w 0x20cc410887f0536 0x60c60484ef10da 0x314457e441f876e 0xbcc62486a114ea))) (q (q (w 0x3372220c0e709de 0x22d425e86a117b2 0x39c220837d0de2 0x48c10d846189de) (w 0x60c20f808f0d4a 0xd841fe8af48437 0x209c41c82b71256 0x23c10d832d064e)) (q (w 0x86e0c1881710ca 0x1a846208423049d 0x1aec58284bd0d32 0x15540768abd06fe) (w 0x11f61168140849f 0xeac43a833b1065 0x93c63a84bd0d32 0x93e277855501c2)))) (q (q (q (w 0xcee19684610545 0x20340c683931065 0x208436c824f135a 0x107c1db821b0676) (w 0x1ea4047421b8306 0x23e01088810436 0x6dc3b2835305b5 0xfec0f58dd90eb6)) (q (w 0x254c575830101ee 0x14242ac41b7856e 0x93e2748cba83d7 0xc421c9c1af1815) (w 0x148c37243b799a6 0x11860c784d0883f 0x128a261c64b1541 0x1bfc65044d1926e))) (q (q (w 0x14660ec8e908a13 0x1f4c739452985fe 0x147c5fa453793de 0x156638b87931e4a) (w 0x14dc436870510fd 0xb6a29bc32f1042 0x2f406182b7173a 0x167a2dbc391071e)) (q (w 0x311a2e0c56f0a72 0x16dc43181070ae6 0xadc61a82dd10aa 0x170e2ba8afa8b6f) (w 0x203441085b710d9 0x27bc3e9832f0a6e 0x189229bc327108a 0x1a1c26245b78826)))))) (q (q (q (q (q (w 0x8ea21ac4350866 0x5fc69d8347055a 0x11bc4748b350106 0x14ac48e45df834a) (w 0x133451f83e48bcb 0x17bc2f983170c96 0x17b402982008beb 0xecc25242018bde)) (q (w 0x14ee29d8c28894b 0x17da307c18b1d61 0x10f420346138d3a 0x14ee2b6853a8c37) (w 0x17b2313c1bb0745 0x192635285af0bf6 0x1b3232cc5450969 0x9a4616466786da))) (q (q (w 0x17542898bd684d3 0xf0c1a68a7905e6 0x5341c4434d839e 0x19ae07e8723028e) (w 0x303a336c51707fd 0x1c1462d467381da 0x20dc04388348ceb 0xa76234829c8d9b)) (q (w 0x22aa234c1051519 0x1b4618b895f03fe 0x1afa374c5fb0ba5 0xa0447d46bf8e16) (w 0x7ee11a81fb0f06 0x16b237cc05f0429 0x378a39ccdf50556 0x39d23a2c4010832)))) (q (q (q (w 0x30f21c9c3930d0e 0x2cb444246878c0a 0x1d3e1b1882e8e8f 0x13123adc62b135d) (w 0x8c23aec48909ee 0x55c26742318822 0x12f428986e68ec7 0xf222ddc3ab0b76)) (q (w 0x324764476598a2 0xa823bac2b70182 0x30476a47738ee6 0x1e0624384a28ef7) (w 0x13545d5844902fd 0x5460a8817e8f07 0x223a3d0c43d07cd 0x12f23d1c3ad0c3a))) (q (q (w 0x106c2d047a98a92 0x1ebe29c85a08837 0x1ed629889a71459 0xf92339c5490ce5) (w 0x46419b427784ee 0x139c08389048f87 0x1e8e29687a28f9f 0x17cc2f6827d0ca5)) (q (w 0x17b627084b884fb 0x290a3efc4df0969 0x37e42ea87f984a6 0x208e27889c6903b) (w 0x1a94413c603139d 0x122474a84c49057 0x11942b28586905b 0x1ea627687a8913f))))) (q (q (q (q (w 0xbee2ba819b05f5 0x1322269c56d09a5 0x37c67648a38d06 0x16ac76282649167) (w 0x31446cb84b884cb 0x24aa46fc2f311a7 0x387c43d48e393ba 0x17c70a887518ba)) (q (w 0x20cc42287f51502 0x81c2788c09138e 0x148c44148eb9b96 0x2872477c08711db) (w 0x1af2478c4eb189e 0x1a4c34c84231766 0x229625b84bd114a 0x23ce55c8b6d10e9))) (q (q (w 0x149443684e719bd 0x21c4318b1911e6 0x69c1bf880d0652 0x4f21bfc1c50386) (w 0x13bc1518221115e 0x239c43180211102 0xca4378837f10aa 0xf24699437f8386)) (q (w 0x352c45286930aa2 0x7140e1844106fe 0xdfe277832d0ef2 0xa8c63785cb0675) (w 0x13bc196837f1812 0xcee2cc870a8547 0x230c35088df0d85 0xdfe277832d1cbe)))) (q (w 0x218c6af8a7110f5 0x29ec079870b0902 0xcc09e85990972 0xcb45f187d9149e) (w 0xb9460482a309de 0x2e586fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(16,139102516093015),(20,66800826099900788803485832),(23,8117540287062857785477),(26,59243416400319521383055493),(32,11342110805),(55,283148828162243309353282970450178610348164),(57,1121523314164293729),(60,25389656068923176257732614),(67,16979255381),(69,549707644132965457773498335366),(71,1139536064345866327),(76,1085469776657350801),(81,68723637968928),(83,1787976884513071108),(84,80274080784516),(85,828755250907349127),(89,75264709141079201391853767),(90,6715425576530815139861),(91,117661972979867),(107,118209647976595),(124,109409662066710),(138,75264155684703895750516887),(142,8117553784115428565140),(145,1121531562716471480),(153,7010483410271739207822),(161,999920074294010003),(162,3800421136335905292304),(167,9224371956933029675195),(168,549711270762787296477539614862),(170,71335183677958597782306964),(171,6375989316),(172,999919524336812174),(174,418863904819781661),(175,1107986125795016852),(176,990910679573217437),(178,9335174030110769184952),(182,130298906443812),(187,7674638251220450508936),(189,252556392699817353217094893574),(193,139104865656919),(195,67103426624814250410000526),(200,3320796782121629925382),(213,33853723433401847286186060),(219,252570296601175567708568535080),(221,222105577119788),(237,1085493419445690537),(239,609138438975003871652071751702),(242,11953940565911384195142),(244,17531416839961858464342022),(245,9298167940976408625307),(246,990909030104334517),(253,8560329682882506645654),(256,609138438975003871658447847592),(258,1035927981732978822),(260,436899197472735261),(262,563005485268787285),(268,62126433837088),(269,9335079445171671466071),(278,10804756496),(280,6241755206),(281,220455974060076),(288,563017030409003053),(290,74355948493304302285168775),(295,136904768676023),(300,7010614031154278482062),(301,463918595878346759),(302,76473708756679523212951740),(306,56631627210784),(308,28412966872730374338822148),(312,247617327813474943094565208134),(314,105015844151468),(315,77379554481079015601078406),(316,55528894210053),(318,74357793388417197140459718),(319,4990047236500343779694526687797298),(321,3099179117818564100100),(322,2751758353),(327,136904768659510),(334,74962256284679070644772881),(337,9335174014714384785556),(352,55616823404412765219291152),(358,105015374364819),(361,490925348289396781),(362,8818584112558756855958),(370,616563056490257657580051800212),(372,959359639362805892),(380,51131451678741),(381,123708950937735),(389,391843407506776071),(390,138551150149788),(391,71335183677961894102401192),(392,855785096552431766),(396,9076653869361651949718),(409,2089303609785568735818189971275780),(410,247606748421128088847904817158),(411,67102135271650004267352209),(412,47834259185671),(413,1157563658807255201),(415,43985162919943),(420,23112737947774411899109361344386833404154432815272),(421,1108009767241474203),(422,69218862314674767692603517),(426,131952670113824),(428,4058747614811174461495),(430,68725651234845),(434,24741763350557),(437,18135842856279375626797062),(441,6494042131851214160008),(444,1013427025489305654),(445,98966516178965),(447,1121513417821560980),(449,103915929854108),(451,1153058409375654104),(453,136901949841586),(457,454910295165706260),(471,9445854497302611026133),(475,69520835582720337681768598),(476,104465886945415),(482,7969714098256210960517),(487,62129319985231),(492,508962289739964424),(501,222105442885678),(503,563000534983155748),(509,55528894382125),(510,10805313564),(511,224306412503116),(518,1013428675763691668),(525,77379554490087315038904480),(526,85771571437601),(527,563017030140862524),(531,8744770122914773704864),(532,139104932864183),(533,14295408668),(538,463918595811434566),(557,436900846203306001),(560,53330340814865),(561,563003284902903825),(564,127006345191605),(565,499934197147156524),(568,7674566190327542120583),(571,88517128986677),(574,7969822183546949959696),(582,14757823148216879308818),(594,46734747271173),(608,100066363097104),(609,74357830281905344760897734),(615,427891448395448396),(616,414377898989232148),(617,74357239927539943622721671),(618,999917878962077846),(621,100615448576132),(633,1107986675685302420),(637,53330877685777),(638,846777347407683732),(639,14315123785353289572356),(640,68725584339012),(644,76473745654668521815842913),(646,72845455396146612939227281),(647,5071174397523272421231499501068471),(652,17531453724441157293981700),(654,9187491959789122142356),(660,153522096325138618491951267844),(663,123705862881296),(666,9187586560124268249257),(667,9482761497894420971616),(669,9445872500154771898583),(677,139103322218702),(684,309513120224685469469543284740),(685,1135030266232471708),(686,623994625845600194305648066696),(688,9799082121),(692,85768417288277),(706,7969822190144825901188),(711,9445854485756463677600),(712,74357239909522245437104278),(726,12819292332),(728,9224480048822248685746),(730,508963388110798895),(731,13429734148748914237484),(732,4501460462632102674469),(733,534854477731978009061391564837),(734,62129185644621),(736,8302021240249244057760),(737,8302025743848468381841),(740,1139547610023633080),(749,57732997103667068974366868),(751,72846082666527503871516808),(753,34156250045217882449068076),(754,4612194980717128024093),(755,4726373431238916359465472586301590),(756,66498890031566697129222185),(757,27203708975707367282163756),(758,9187446939739324186772),(760,1071984270166769830),(762,40878649505574645177769134382422311078),(775,29139809837073),(777,9076870067984168173734),(780,47832447107091),(781,119860794851527),(787,1819487238497894444),(793,77380587593335930254500013),(795,1040432131183337622),(796,824251651078652039),(798,1062977070576205924),(802,136901480005804),(804,1121527164602982598),(807,37480131907821365579317276),(812,8302007727800893153476),(814,6789122477538799657095),(819,562979093835259945),(820,255033179546521786635035754500),(821,9298118383786240868499),(822,15053106167432971141196),(825,1013428127954018461),(826,1121528813870391512),(827,53332622827552),(835,616566985794377865346520776836),(863,76171514222287810662760632),(867,4990064567963310287404147288637574),(870,1139528367697477686),(871,9187518997881305768086),(872,74357461130824696955551894),(873,270246217769132073),(877,67623992074276),(878,563003285440184340),(879,508962289739964421),(884,9187519006130528878756),(885,1153058409375506601),(889,1085497268072390852),(892,26391030824977),(903,213856219611140),(904,563005485268770876),(905,216055242866692),(906,68010194880070014773371013),(907,218254266122244),(908,1153058408301519017),(909,213858904293420),(910,222652312633348),(911,3318039),(912,224851335888900),(913,959366236768223379),(914,74357830281905344559308966),(917,6510313489),(918,141303956250748),(919,3318037),(920,3350805),(921,123710025187532),(923,391858250309730311),(924,596757223680575940098652422277),(925,1153060608666992819),(926,9335174030110769184956),(927,16643711061),(928,454916894383292445),(929,1139511872942538909),(930,596758434119235746451376439470),(931,463924643528065103),(932,8191174121176740053134),(933,8117553768722064375948),(935,68723168157732),(936,3252517),(937,97317986574372),(939,3350821),(940,77380586962747861326274601),(941,1139543212379906212),(942,51133398310982),(943,77380587629366377950445736),(944,222855504344242878904793227270),(945,427891448395432004),(946,68916741670855888057041028),(947,463909248687333417),(948,217707194990636),(949,213861052039244),(950,222105241501740),(951,224854020571180),(953,119687788433222472697184272),(954,25995041347460474903633926),(955,216060075294796),(957,1787975784867209222),(958,9187564043776003080376),(959,1139547611097522392),(960,50583239294995),(961,549710667369788644338594611334),(963,3252549),(964,3318085),(967,222657145061452),(968,79173226733669),(969,217709342736460),(970,224307217989731),(971,887277852578979900),(972,828761848916770973),(973,33853465129440271045066768),(974,3318097),(975,11342594185),(976,126457864577158),(977,68727060734029),(978,224857711657009),(979,1121523315305283753),(980,1013427027301343380),(981,8560320698774942154901),(982,74659729681894428019957924),(983,77379554490088964776173728),(984,37783101318059662709833774),(985,563003285574426692),(986,562996686692261908),(988,85767611654165),(989,10469777441),(990,279805279438555332391464910852),(991,567041827846159126976353247292),(993,67103315912816914850881681),(994,623994323909329235074583462020),(998,454900949786730537),(999,15101255878),(1001,138548934582325),(1002,18135842856281024290144260),(1003,18135842856281025699545094),(1005,29140279623709),(1006,8560329705973257527465),(1007,8302025743299115630788),(1020,8117346605888185802900),(1031,14027382852),(1037,131406270963909),(1038,567044850418962585529831628948),(1041,140754200305847),(1042,1121512867863625780),(1043,1121531562649362601),(1044,8892118861433455870088),(1045,136904701550761),(1046,563009333156831302),(1047,32989040255012),(1048,33853944789819433645621292),(1059,136903760986196),(1071,119311306784854),(1072,8892344070006422151300),(1090,56631157776466),(1091,463924093772251215),(1092,5132024103121443089841977275252868),(1093,8191178622027588354190),(1094,6383316631413488566420),(1095,563009333223923780),(1096,563012082606972964),(1097,108313439240333),(1098,463909248217432086),(1099,56631157776406),(1100,563005485268770869),(1101,5132024103121443089840328007811207),(1102,74356280539203979342659716),(1103,508960090381574231),(1104,15101321420),(1105,67625804152854),(1106,633901773859764859622353707156),(1107,34088551882774),(1108,6789108966739917545608),(1109,12147925126),(1110,508962287793840169),(1111,1237124),(1112,1013428675763421320),(1113,8301863595017074032776),(1114,990910679573217461),(1115,51682885673030),(1116,936835043887792261),(1117,1013428673481703560),(1118,55531511914532),(1119,135255031472338),(1120,81919253839900),(1122,387322213545590788),(1123,828748653166493832),(1124,999885439275024526),(1125,1085498917339742412),(1126,30240126828564),(1127,1085487370991141009),(1128,270246217769058324),(1129,8597155632980245651604),(1130,16712130646),(1131,819737051435286580),(1132,132505782591633),(1133,12147925076),(1134,9999908916),(1136,3320765255823988736044),(1137,4612140932571314167849),(1138,846777897163399315),(1139,120960709206197),(1140,8892267488468502978696),(1141,633900564601836296572283527209),(1142,138544975421525),(1143,53332555784277),(1144,77380587629365827926139028),(1147,105015844151461),(1148,136901614297140),(1149,71939646596753318401589398),(1150,3320765255824324354092),(1152,5192893616968946859784893688610984),(1153,8302007697010540576904),(1155,16711622696),(1156,950360688727212182),(1157,9150404781666843664404),(1158,9076626847212990808115),(1159,1085491219885859020),(1160,8043753310768959438996),(1161,86321663099012),(1162,7932928714643804045462),(1163,12282159236),(1164,10134519862),(1165,454896551270359060),(1166,563012082607030332),(1167,32989040254996),(1168,117107988676740),(1169,14295408774),(1170,5111761501465225093726588064071848),(1171,136901613240372),(1172,10537312390),(1173,454896551270432809),(1174,7969822190145429897349),(1175,7969880749585170858117),(1176,4543789646985258791548578461524104),(1177,1139540462795194525),(1178,562979093835186205),(1180,4132570621552836050990),(1181,13221101638),(1182,4095636594410358423596),(1183,2140029502323630850052),(1184,76171182117838041390874820),(1185,1135011022027194523),(1186,139100905971886),(1187,130299711848496),(1188,75324130598982),(1189,563012082606768164),(1190,828762948898160788),(1191,139102919516317),(1192,9731907624),(1193,34088551882790),(1194,139100905914525),(1195,463926291520200745),(1196,8191174119527472611470),(1197,486444290798026772),(1198,563012082607071317),(1199,9076626847213997441172),(1200,9224412492627606724791),(1201,26391030841351),(1202,454892702644117542),(1203,77380144799410672119685280),(1204,53332018634781),(1205,68723033915412),(1206,8855464076159572877366),(1207,62128917282848),(1208,113260906021007),(1209,68723033899040),(1210,62125158744072),(1211,972878685320413316),(1212,68727664943149),(1213,1108005919353659542),(1214,55531511914516),(1215,55531511914578),(1218,1026920776303419446),(1219,116562259910788),(1220,74355948497810652302508182),(1222,846777897297813668),(1223,1035953264325468201),(1225,6510329873),(1227,1153058410315186389),(1228,1121496924677243028),(1231,62128917102660),(1232,108313439338637),(1233,103915996954781),(1234,130300517253180),(1235,68725651431484),(1236,563000536661000252),(1237,55531042111558),(1238,141303955292272),(1239,1085497268072390820),(1241,7969822190144825131024),(1242,508962286787174438),(1243,1121499673590669445),(1244,828761849185280148),(1245,508960089911328797),(1246,1121499673590669476),(1247,9335097462319832473764),(1248,436895898602676292),(1249,53332622876701),(1250,122602056810528),(1252,30240126844950),(1253,972894631594008597),(1254,68725987065885),(1255,1121531562716471465),(1256,508963386433019940),(1257,8560320698775009263749),(1258,68727664902197),(1259,454892702174330888),(1260,122060220833975),(1261,62870636653085369849487502),(1263,563000534983155732),(1264,9076626847211916353587),(1265,72845455256526777146785932),(1266,8449599696438547349637),(1267,67626274054214),(1268,7748434238013413949587),(1269,117110270566547),(1270,68726725247005),(1271,16711622708),(1272,68010194893611054185111712),(1273,125906363785349),(1274,594278926303732229409510375560),(1275,83018967040070),(1276,62128917225501),(1277,136904768676021),(1278,62126433763345),(1279,508960088904769543),(1280,828762947488743560),(1281,1121531562716496053),(1282,139100905775156),(1284,1121531562716569652),(1285,76169374120719644240347284),(1286,563012082338103325),(1287,62129655119889),(1288,972895731307806868),(1289,1318928),(1290,125350500278354),(1291,125350500294741),(1292,1040432681274671254),(1293,68727664713757),(1295,1121515066753286280),(1296,562997787881807901),(1297,1121523864994226360),(1298,60480052420678),(1300,9445872477612233072813),(1301,1121515066753286292),(1303,9445854497301537136824),(1304,1121528813870391480),(1305,1121523316177813670),(1306,74357239914028594649227462),(1307,9076811514592278274246),(1308,118209782145156),(1309,1031448570488528965),(1312,131957435981998),(1316,69521019982603231002017926),(1317,30225285519868054475153412),(1318,972878685790273671),(1319,7969822201691711471749),(1320,2324537475457372700676),(1321,9445746394417134698656),(1322,77379554463061318959366301),(1323,563017031214735420),(1324,9076870067985173766183),(1325,972878685320429701),(1326,990910679573217413),(1327,1121523316177961144),(1328,1139534415213011077),(1329,62126970707985),(1330,14942101406429315481606),(1331,1040432681274720431),(1332,8892375605650314944687),(1333,67103352950426848959185046),(1335,1035945576267300947),(1336,56630687973398),(1337,9076843046387410083975),(1338,972894631594852533),(1339,1022420481855627428),(1340,1022418282630906004),(1341,118211795779765),(1343,8523224525002509566087),(1344,131951059410985),(1345,60480052453414),(1346,1080920539109072932),(1348,1107986125795221654),(1349,76473819184913246393303190),(1351,77681785940487371027021960),(1352,8191183131675536392342),(1353,66497856797758229383905413),(1354,127008694263992),(1355,56631627538470),(1356,1080961229026295973),(1357,1108009767241400443),(1358,9335065929974743187604),(1359,860244157368016937),(1361,7969952822021810364549),(1362,9445872500154771898528),(1363,1130533264211607716),(1365,27204041017110589860069415),(1366,125355601207437),(1367,7969952807730374058131),(1368,1139511872942481555),(1369,117107988775046),(1370,68727060865041),(1372,15301517381),(1375,117112149426308),(1376,8117540287061850898564),(1377,9445872506201682968733),(1378,65288783381667507522052132),(1379,563012082606710825),(1380,7047444454062500708488),(1381,846777897163571333),(1383,3136320334185749331972),(1384,62128917086216),(1385,56826302738913760392159300),(1387,1153058408234655928),(1388,31131795439656287464644612),(1389,68725181423645),(1390,7674638256168252833801),(1391,1139547611097522360),(1392,1139540462862303411),(1395,441397847418920998),(1397,47832917008403),(1398,7859114702455671259283),(1399,53332421550148),(1400,47833319546887),(1403,14905424104259827433478),(1404,9335174032859749687509),(1408,463924642386993193),(1409,8117540287063797440669),(1412,136904701575337),(1413,130299712094288),(1414,508960089911697440),(1415,563012082607079492),(1417,564567156693471044646867304605),(1418,57430765657755208846180360),(1419,68725651243067),(1420,14429642884),(1421,98967322140813),(1422,139103053717710),(1424,141304224686176),(1425,66498779238544706290983045),(1426,68725651152941),(1427,68726255427661),(1428,8389361723),(1429,56631425687559),(1430,56631426277455),(1431,59380540940356),(1433,8191286718314249896081),(1434,8301967182756507205777),(1435,62568921720526574835605640),(1436,62127776047141),(1438,125358352932996),(1439,563009333827764284),(1440,7268863942938726662278),(1441,32989308690452),(1442,29140078297108),(1444,9076766462650871070886),(1446,3726679202636424126496),(1447,8892262985418631422092),(1449,68725181653069),(1450,33853944789827131569438764),(1451,68725584339004),(1452,222105241526313),(1454,30240126902292),(1455,283758665985802284),(1456,8191327264458147291268),(1457,1139540462862303419),(1458,8412688192243149996164),(1459,1026939476591943827),(1464,423386197420032007),(1465,1121517267924459668),(1466,563012082606932016),(1469,6789217039383924580437),(1470,68722698330144),(1471,609136625549358428175966994566),(1472,7969952822025031950483),(1473,463901001410486308),(1474,138555311235258),(1475,8523395679932774531204),(1476,52292129844532700460974216),(1477,66498484090639526938181777),(1478,8892267488468502978700),(1480,53331616104480),(1481,68726255534157),(1482,1031444175731146949),(1483,463924644199129120),(1484,56628540227631),(1485,463901001544548359),(1486,1764713253186938012756388855562244),(1489,32988368994321),(1490,140754200223928),(1491,4219246330294658346999938901147780),(1492,252556090025577527100190015492),(1494,9335174032859279851704),(1498,55531042029576),(1499,4990042280206309504228330138943636),(1500,8892375604549394137252),(1501,74356907728502485467431047),(1502,563012082607030325),(1503,9076798002144061571255),(1504,62128917299232),(1505,7969822201690503389317),(1506,80274080735364),(1507,1783474936301060167),(1508,9335174032860353593528),(1509,7969961814929762754695),(1510,609136020532996765652402487430),(1511,74357424381469331744276614),(1512,9187514495383337353363),(1513,118759605018759),(1514,7969961814928219242631),(1516,1049447026616762533),(1517,972878685320413319),(1518,972895729361354900),(1519,14315123807345938309124),(1520,68916630859771112412479620),(1521,68915560935102388437680260),(1523,8892375604550803300525),(1524,51683154124822),(1525,1153058409979633848),(1526,9187550532977523703905),(1527,136901480038575),(1529,1247550429136035916),(1530,3099179116718851145732),(1531,56631157776469),(1532,6789122481387224572037),(1533,1121526065091354820),(1535,9076770979996407218326),(1537,1121527164602982497),(1538,1153058409308528824),(1540,1153058408100176040),(1544,7969961830873688367239),(1545,57128128270896396512624776),(1546,563003285842878496),(1547,563012082338471968),(1548,68725651120160),(1549,52232909922324),(1550,9224480049372071608498),(1551,1108007568621101266),(1552,9335043388883103547537),(1555,62128917282845),(1557,1013430876733325493),(1559,10773389486384832880644),(1560,508960087763918877),(1561,29140413816852),(1562,46732801359901),(1563,46732935602205),(1564,53330877489160),(1565,8523368657784919343254),(1569,66498889919009148548333701),(1570,9076770979996205965462),(1571,1121518367436087446),(1573,9335174015816044224660),(1574,828755250236260497),(1576,972894631594926228),(1578,68723637919776),(1579,34087612186641),(1580,1040432681274720425),(1581,1153058409979633880),(1582,1153058409308528856),(1583,8302007727800557535380),(1584,999917878962151559),(1585,1121518367436087431),(1587,9335137996365948010660),(1588,53331481591837),(1589,56630687719446),(1590,567041827846159105529970335794),(1592,30240126771220),(1593,74357129229057803783684231),(1594,1139529467276443805),(1595,139102651064477),(1596,454896551404675113),(1597,1130525566757953671),(1598,76473450461726243993059496),(1599,118209647952019),(1600,990910679572709523),(1601,32988570296337),(1602,1013428677844263047),(1603,138554573168781),(1604,972865490375475223),(1606,819740898182479925),(1607,9445872495206566863053),(1609,1153058410315055285),(1610,1135039063399170237),(1611,9076798003793396162695),(1612,71335183677961896854233301),(1613,62129789599785),(1614,68726725247029),(1615,68723033915428),(1617,136904701567145),(1618,1121517267924459677),(1619,72845344589573134576918664),(1621,81917643251765),(1622,1062977070777794597),(1624,53330475188253),(1625,105009870503965),(1626,972895727750643848),(1628,83016819294246),(1629,136904768684215),(1630,9076622340864584368191),(1631,9076798003793396162710),(1632,8302007711854417330324),(1634,53330340872209),(1635,56631157809239),(1636,7932955736241568268438),(1638,1153058410315030712),(1639,9076838540037728886919),(1640,140754200207543),(1642,22542404427784),(1643,563005483322351657),(1646,959367887847833764),(1648,972885833756622981),(1649,136904768659639),(1653,972878684649226273),(1655,1769967985911013454),(1660,86321663197318),(1661,255032272667680624427061526532),(1669,454893802491289620),(1671,1040457421293019305),(1673,1842018980395655174),(1674,563003285440069692),(1675,981889732597473426),(1676,10256777048639016419346),(1678,549711270947254737214635131022),(1679,563017029805056045),(1683,1013431976379072695),(1684,16617114660564635238629881849370001412),(1685,1837536825943253050),(1686,563000534513369133),(1687,391858251249369095),(1688,56630687997974),(1689,1121513419298078901),(1690,9076766459352336187558),(1691,6789217039383924482077),(1692,68723637747741),(1694,1139547610023649464),(1695,1139534415213011125),(1696,950360688592978068),(1698,140754200223925),(1699,62129789739056),(1700,563012082607079460),(1702,1121523864859746468),(1703,563003281882980369),(1704,563003285574426644),(1706,815244451354149009),(1707,75319298277412),(1711,1121528813870293176),(1712,1121523865061089449),(1718,9445746396616225054880),(1723,9224493560170953719986),(1724,1837521980522930254),(1727,55531511930965),(1729,463901001544704022),(1732,1153058408301519029),(1733,121510263562405),(1738,1139547611097129129),(1741,60480052568151),(1742,66498779058364432614293574),(1744,54432000286740),(1746,954862087519248519),(1747,432397797070323788),(1749,1918587496001439842308),(1753,14315123789751604518916),(1754,7969961814929628725395),(1755,563003286044188752),(1757,9335178530961348853917),(1759,62127776063527),(1761,76171514222287810125799608),(1762,999917878961578119),(1763,1040455223477985427),(1764,8302034716959037333646),(1765,123709689569425),(1766,1022438075987951764),(1768,9335174030110970544343),(1769,1121522215793647785),(1770,1121528263174127700),(1772,30829305680793252013326340),(1779,247606143699950350403966746630),(1780,16712130662),(1783,53332153065540),(1784,999917878961954963),(1787,1153060608667254963),(1788,8744747577974843482260),(1789,116010960257179),(1790,8191327264454791561351),(1791,67103352950438941372235908),(1795,1918587497101152796676),(1796,1783478785128718412),(1800,4612194980716322660393),(1801,117661570228361),(1803,9076870068535266394247),(1804,972878685320405128),(1807,463901001410486280),(1808,7969952807728964501637),(1809,56630687957060),(1810,116561924366485),(1813,121502545084448),(1814,7969952807728964616339),(1815,135255031472341),(1816,7969961814929762943112),(1819,109408185655376),(1820,9187491977934352736390),(1823,67627347927127),(1827,68723637919792),(1828,224854221955118),(1829,68723033800724),(1830,123709488275639),(1832,122602056810576),(1833,463922444504588329),(1834,161082346160172),(1835,68726725238869),(1839,959370087072440498),(1841,60480052510807),(1842,62128917299292),(1843,50583374045252),(1844,56631157776435),(1845,463926292795285545),(1848,126457663250575),(1849,62126568210473),(1853,563003286044237904),(1854,68723436593188),(1855,34088820334630),(1856,8302025743299115614368),(1857,14942326625993236824068),(1858,68726255476821),(1859,2140043011473245519876),(1860,55528357437448),(1865,62129655382057),(1867,68726724976693),(1869,563012082741321813),(1870,62129789599789),(1871,436895898468458528),(1872,119989097577945141587787799),(1873,7969880750134926672005),(1876,8449599696438547423365),(1877,972863841108107399),(1880,238713322386726929),(1883,207991457721626926865541382148),(1884,53332488618013),(1885,563005485268770898),(1886,240189082819664412155060797484),(1888,1783460090746355756),(1889,56630687752199),(1891,279256165937225769),(1893,7748456756011550802067),(1894,50583239294981),(1895,68725986803741),(1896,53330475032593),(1897,3726656680788855595061),(1899,62128782958640),(1906,441403896880578610),(1907,55531176370196),(1922,29139474292756),(1923,454892702174257172),(1926,99515802632324),(1933,26391030702085),(1937,29140078370836),(1940,7305658333200229924999),(1946,243207025671061508),(1948,563000536124137532),(1949,382836208453361669),(1950,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c302833b17b5 0x13bc34984930d86 0x22bc6ab813c8677 0x2f64671884503c2) (w 0x73c43d833b1a66 0xcb40d382e514be 0x302441082a309de 0x1b0a172c37f04a6)) (q (w 0x12dc25e869317b2 0xcb41bf825305ca 0x1d9469942e589de 0xcb436186930677) (w 0x13bc19d437f89de 0x182c6a4887e8677 0x21d443d85ab06fe 0xb940e281c30f4e))) (q (q (w 0xcb427782a31106 0x20cc42a81a711ba 0xb9648b83168547 0x22021bfc3dd0985) (w 0xa6c10a42a38546 0x26b21e4c70510fe 0x7844e444418432 0xbe019802e8aa3)) (q (w 0x24a3b2c55d080d 0x1102221c09d0886 0x1b642aa880d06c2 0x6242be86570e16) (w 0x26b41b183ee8883 0x144c3498ccd0882 0xcc01784b90282 0x13bc0d380e5004a)))) (q (q (q (w 0x1de60f082108883 0x234c3508bbb1491 0x1de442286a919c6 0x69c457813d00ae) (w 0x11040ea8a5f10f6 0x110627782d11042 0x1de60708f051019 0x69c22087d98176)) (q (w 0x220c561880c8883 0x20ba461c36306c2 0x95c12988c3034e 0x2082461c2d103a2) (w 0x35405448df950a 0x2a60cc81390126 0x237c32b874f1359 0x2e544bd8e1291bf))) (q (q (w 0x4bc53982d516fe 0x24d44d6412f8b5e 0x194c0708657101a 0xadc27782d50272) (w 0x1182479c327108a 0x23cc0c9880d06c2 0x208409780a90fea 0x1ae435b832709de)) (q (w 0x21ec5fd88af1806 0x95c12a88c311be 0x7540e882350496 0xc9c42282d1034e) (w 0x3ac43fa412f8882 0x6240c98199101a 0x29c413f887a83ab 0x9fe15b85890992))))) (q (q (q (q (w 0x15542a987650e15 0x6340c7880d0fea 0x75464446b78afa 0x211435c86b704fe) (w 0x12043498513064e 0x123c43184910d3a 0x9fe07284ef0972 0x86c35bcac71105)) (q (w 0x316c2fd887f10ea 0x4e40798d8310f6 0x208413f899703aa 0xc9c42282b70afa) (w 0x12e424788630d26 0xac01780e509de 0x110409780250066 0xbc461412f89de))) (q (q (w 0x21b427787010a8e 0x2a43fa41d5825e 0x9541e4805700be 0x74446188af0496) (w 0x208416881a7005e 0x2a6097886d09de 0x22bc00785371c59 0x66c0ea84ef1186)) (q (w 0x14e42a2840705f6 0x4bc43680a90a92 0x163c23788ea8437 0x39401281410a6e) (w 0x152420385750436 0x66c05485450a72 0x21b4277882103aa 0x2a3c01740a9825e)))) (q (q (q (w 0x2b120eac0e5004a 0xa6c0ea89190336 0x3344193870510fe 0x13bc41081a7108a) (w 0x391a097c12f10da 0x2a4097421b8536 0xba409d40a99102 0x502097c8af027e)) (q (w 0x66c09780e5004a 0xba619784ef04ff 0x6242338e2b096d 0x4bc3fa849301aa) (w 0x19c012806d001e 0x22ba1e4c32f09de 0x110609e84b90066 0x23423b2c2950375))) (q (q (w 0x230e0c9880d06c2 0x48c34987d90881 0xf2419784ef034e 0xb62220c2e910da) (w 0x211216cc2e5056a 0x20341b082d911a2 0xb6605d80e501c2 0x123c0798a7110c5)) (q (w 0xb64469813d0902 0x69c22082170d6a 0xcbc27787a710f6 0x85e174886d0792) (w 0x2ec07288c3025d 0x1c64349884511a6 0xcbc10b8ccd0dd6 0x2a444081a709de)))))) (q (q (q (q (q (w 0x4be2b384ca8153 0xa8a10bc48f0bd9 0x21d2054c8550152 0xb82151c87f1296) (w 0xb661b183ef1396 0x2a7440680bb1e09 0x13b416c888318ea 0x2e5432c840685cb)) (q (w 0xba624785710ada 0xf2605d877911b9 0x1ba220c1a710aa 0x7140e5813911ee) (w 0x20cc0cd8185029a 0x186c2a481a705ca 0x3c05c844918a2 0x12dc29c8b9507be))) (q (q (w 0xba426b869509aa 0x138c25c80331632 0x1be42a848f0882 0x6242c684671425) (w 0x2c6425b85130272 0x123c27184b90066 0x1bc43688550882 0x112c2818406829b)) (q (w 0x114c1e5867909aa 0xfdc1f9828710fe 0x69c410821515a2 0xeac4698c51096e) (w 0x12e40198b190b9a 0x2154220848f09c6 0x53402b806f10da 0x1b461c87f485cb)))) (q (q (q (w 0x138c25c83ab05ca 0x21b442a8441091e 0x1be0a6805700de 0x136428184451729) (w 0x536355848f170e 0xb96223844b09a9 0xba62a98541080d 0xf7e35583dd1469)) (q (w 0x138c019848f16c9 0x11040d383c88883 0x392a037c85500de 0x12e40d388dd0176) (w 0xf2642a806f091e 0x2372220c54512cd 0x2ec2aa880d1e0a 0xf2444184b9096a))) (q (q (w 0x2154037848f034e 0xea2037c85509c6 0x1b9a121c2490486 0x2d7a1b8c3710c3e) (w 0x19ac00743c984c6 0x23740de81c309fa 0x1bc43180211066 0x1b8a223c0a910aa)) (q (w 0xae43428b5f0486 0x98c0d38447193e 0xe3442283b90752 0x218c0108883074a) (w 0xda4054885500de 0x218c42a80211106 0x9fa1dcc0a900de 0x353c223c86d09da))))) (q (q (q (q (w 0x70c4578d550fea 0x1d3c41988dd0652 0x218c0108883034e 0xee4054885500de) (w 0x2ec17088dc8773 0x86443f44fd834e 0x2ca421988e08bdb 0x16346348209139a)) (q (w 0x10cc26246598a56 0x11b6207846d0862 0x16cc1fa8aad15b9 0x1f244708625079a) (w 0x15c5d3466b8ede 0x21d41fb81cf0396 0x19ac2048b930826 0x20cc5ac879d08da))) (q (q (w 0x2ca437386810d92 0x69c37283ef134e 0x1fd41488289050e 0x2682236c8210532) (w 0x1d3c419466b84aa 0xfcc5608aab0d6b 0x27402b80630422 0xbc25e83ab0cd6)) (q (w 0x11b428985330a3e 0x21b427681a508f6 0xa443fa84fd0cb2 0xea414382990512) (w 0xee441083550cae 0x220c0d3815306d2 0x215403788630042 0x2d3c203409d8152)))) (q (q (q (w 0xee62a9854106ab 0x3841dc814702e1 0x94031800f033e 0x85414d887f050e) (w 0x1b44108057034e 0x23940b380b88773 0x2e61638135024e 0x173438480910cfd)) (q (w 0x12dc5c088d30a92 0xee45568b1b0172 0x854143829b10fe 0x18c410800f0926) (w 0x8435981a700da 0x9402b80e110c6 0x15c66a88208123 0x2abc16c88328173))) (q (q (w 0x158c0a142d98926 0x119c2c6858b0a26 0xb64276813110da 0x2e410f8067001e) (w 0x69c01280910fea 0x24643180211106 0x158c098c1930285 0x119c2c6858b0a26)) (q (w 0x20cc3a789188287 0x15240d088b50272 0x220c0a1886d09da 0x124c07088630042) (w 0xb6645781388287 0x50e04881a70285 0x21141dcc3290d69 0x3c0c986390156))))))) (q (q (q (q (q (q (w 0x8444181a70286 0xb82055c0e110c6 0xaec14a828d1d6e 0xd8c64f83a90572) (w 0x2ac00881c31066 0x218c0108883034e 0x2034054885500de 0x9041e44011813a)) (q (w 0xea434282b9074a 0x21d41b18c9f0e9e 0x69c0e181c71066 0x1bc43180211106) (w 0x4da055c8550152 0x50e42289190646 0x20cc19488af026d 0x50c01088830e9e))) (q (q (w 0x1fd40cf80ab0287 0x38443181a70022 0x1bc04e880d0122 0xb62008c8550152) (w 0x17c2055c0e109da 0x1ac41f081fd05aa 0x12a42e38b950d46 0xa3623988e88483)) (q (w 0x321c316840700f6 0x5561208154852b 0x333c03d828d0c21 0x3b443fa407b8802) (w 0x101c0c38077071a 0x7b4349807b0af6 0xa540aa85c50b96 0x3c36b823b010a)))) (q (q (q (w 0x51c0a581490272 0x208418f82e3115e 0x2ab458d825510da 0x2c6c173817301c2) (w 0x1ee07088af026e 0xd0c12982e70709 0x4dc03d817102ea 0x232203dc0e1115e)) (q (w 0x21fc041855d02d2 0x158c23384650fea 0x15042c4858d080e 0x22bc03d85130aa6) (w 0x1fd2042c0ab10da 0x118411d828706e6 0xd0c1a882530752 0x1fd20aac17102ea))) (q (q (w 0x224470809508c6 0xd8c471408984be 0x7240e6883310ea 0xdd41f7883282e7) (w 0x8ec0a4816f06a2 0x159c229808902e6 0x2ca42c684070aca 0x154c2a085891832)) (q (w 0x220c0d381550a26 0xba044c02b0042 0x22443684ed0a92 0x444108193010a) (w 0x27440680e10122 0x1bc43180210d66 0xa8a008c0a910aa 0xb9c1a687f51052))))) (q (q (q (q (w 0x21b41c284610476 0x13b41a1835104a6 0x69c017817102ea 0x9407081891106) (w 0x15943d840858056 0x83c2c38e931b7e 0x21fc04a829b08a6 0x10bc3fa855d0106)) (q (w 0x2ca44368407031e 0x144c2a485530a82 0x69c012802b010a 0x8444188210312) (w 0x2a645648184810b 0x157404a8093087e 0x1d4c04d40898106 0x3c222843f00aa))) (q (q (w 0x2c6c0b487231192 0x1fd420380830112 0x63c45785530a82 0x69c055886d00f6) (w 0x8441081890d66 0x7a03dc863010a 0x1c740678413082e 0x1cdc217872f0f1e)) (q (w 0x269c2038b590d92 0x2ca41f786e70dca 0x54c28985530a82 0x8444182150742) (w 0x2a442a806f10c6 0x74200fc011034e 0x49c0a3888d0e46 0x27c249801f096e)))) (q (q (q (w 0x2e43fa8063001e 0x384042807b00ae 0x21540378863034e 0x208400881890152) (w 0x14e46e5846c803f 0x85425b829b0a26 0x18c007849301aa 0x20840d38057004a)) (q (w 0x84441880d06d2 0x1f203dc86d09da 0x26c04a824b0056 0x14e42038dcb0106) (w 0x1fc5c440858a8a 0x39c0078b1b03a2 0xbc457813901aa 0x21b4276807b010a))) (q (q (w 0x20340c5818d0fea 0x218c0548855003e 0x7e008818900de 0x13b41bc83b904fd) (w 0x62c0c687f510da 0x8444181a7101a 0x6240d3814280f7 0x5d2042c07b01c2)) (q (w 0x6fc044c1711286 0x84042802b0386 0x21603d80e10312 0x157441983630545) (w 0x1fd401581c3038e 0x21b4203818f0286 0x2142a485530a82 0x6240108883034e)))))) (q (q (q (q (q (w 0x111a03dc07b01c2 0x87c03687f5031e 0x2154008801f00f6 0x4603788630152) (w 0x15c1058cb90271 0x1be20583ba803f 0x1b1203dc3691905 0x32fa042c7050c0a)) (q (w 0x1c142ce40918ada 0x16bc374409d88de 0x2ae2bb8b948153 0x220a05cc541096d) (w 0xd8c1b0880d18ea 0x50e1e18034819f 0x4ea0aac0e10f51 0x19220b4c32709de))) (q (q (w 0x2ce2d78de90166 0x3a8a0b8c5731bfd 0x5ce52e84b90b32 0x50425b8027157d) (w 0x6842a4815517b6 0x2c44698cdc830f 0x166409d8bdb001e 0x166425e41bf896e)) (q (w 0x26e466e8bdb17b2 0x6fc3508493001e 0x7546a08172837f 0x2d4c2c64173837e) (w 0x40426c41bf8a46 0x7562958eb88393 0x144c29588c1096d 0xef462f41ed8936)))) (q (q (q (w 0x11bc29c8406843f 0x1104450858f0b42 0x906382819b09e2 0x1674090843d09a9) (w 0x502090c5711ada 0x37409c424b834a 0xa3634c88be84ff 0x23ea14ac4791719)) (q (w 0xa8e26681fb1482 0x168216acb19170d 0xf8c60842d98ae6 0x2de05b834a8687) (w 0x1b0a1a5c2bd0a31 0xa4c330434d8d4a 0x17bc02982768527 0x1a942fd85af0c92))) (q (q (w 0x135c28586a286f3 0x1a8a057c0ad015e 0x12e4283814d0162 0x1aac24780af096e) (w 0x1aac1bf40af8b5e 0x53631686f28163 0x2c057437f972a 0x46435784dc815f)) (q (w 0xee63578bbe870b 0x1a9c2748107197d 0xf865958b9a8793 0x2c2205c3ad1381) (w 0x18c23840b18bf2 0xfdc01e83da882f 0x6543e143db87e2 0x10fe1f18c3a887b))))) (q (q (q (q (w 0x1abc1658113062d 0x11160728aa28883 0x3a223c0e11205 0x2b66318c47015a) (w 0x1d2a236c117087d 0x2b45b944718a82 0x2b624784e114ba 0x1f208bc11718e5)) (q (w 0x1f604b809b033e 0x12a60168425078d 0x13f61d8861712b5 0x10d2283c32f103d) (w 0x93413a44358862 0x1a1433342758682 0x1cfc42a434192f2 0x157624d80108a17))) (q (q (w 0xc7c084c10914fd 0x27cc007458f8586 0x3fc4af458f8b1e 0x16762c786ad063e) (w 0x163e2ce80d30b1d 0x167640980871029 0x1ea2e2c2c911ed 0x66c2e045c78532)) (q (w 0x98c20788e08b83 0x2ca41d483a50dce 0x362c3ad45cb9832 0x31722e6c62b0de6) (w 0x17ec05946398e0a 0x1926081865c8167 0x287a32cc0911b95 0x2ca32ec19b09e2)))) (q (q (q (w 0x15dc1e440b38bb2 0x19ae0ce8b348793 0x130a33fc6af1691 0x125426944c38bf2) (w 0x1a8e38088f089a7 0x111a0e4c4970391 0x3ac0a1444789da 0x48627381208287)) (q (w 0x1d1219bc195066d 0x39c19d46b18846 0x4be1e6812e8677 0x2eda2efc5750bbd) (w 0xc449746b5988a 0x129606484a48daf 0xa722fac6ad0be9 0x1854656429d840e))) (q (q (w 0xeac24f8c9d07de 0x94c0ba46e986c6 0x222129cb1b0112 0x222375cc871bf2) (w 0x9cc10047199126 0x11422f7c6790bde 0x13dc372445188de 0x117474f46798d92)) (q (w 0x36606c8c808e47 0x73c0e289870bdd 0x1bcc4d785af0d56 0xcac3d345ef8bf2) (w 0x15cc20d8a528e8b 0x4fc02481708837 0x1f3c273819b14b6 0x844264171820e)))))))) (q (q (q (q (q (q (q (w 0x65c16c474b810e 0xb6627287010a9e 0x1a7c16481db0475 0xfd403783f283b7) (w 0x1d4e649883280df 0x4fa3bcc56f0f5d 0x186c529479d820e 0x4ac2d3441b8836)) (q (w 0x1ebe2a485a68f53 0x22521f2c3e504f9 0x14f428847c383c2 0xcf469545118296) (w 0x1f66165838a8a7b 0x268a2fac1f70be9 0x243e2482994ce 0x16bc13e8b7f0802))) (q (q (w 0xcce5cc833284fb 0x223622286a1149d 0x297c19d86a117c1 0x124429c8c2a9127) (w 0x11140128d40912b 0x34c44e48a181ce 0x192244ec2c301c6 0x121c0c846498332)) (q (w 0x230625384a3090a 0x1e6a461c2c31229 0x1ea28dc51b0a5a 0x7742f0407b853e) (w 0xefc25e41dd8c86 0x26615680988a5b 0x502156c19714a9 0xda42f245e18326)))) (q (q (q (w 0x1a946af8dc28bcb 0x23460c981688f37 0x1f241ff86251cad 0x23ae03a89e291bf) (w 0x23c61ee85711a4d 0xffa479c0dd0789 0x172c2c648f5886a 0x23de1c8871a8b97)) (q (w 0x5e00b801d0429 0x161a149c61f0525 0x1ec222cc4590ace 0x1ac13f48ff8722) (w 0x2a5408382d50662 0x2fe05f893e84ff 0x247a481c4491ce1 0x17e45f3490586de))) (q (q (w 0x149442949158b5e 0xcf43b7853c9233 0x57e349815e867b 0x4e409d806d0661) (w 0x2bac1c88ec080db 0x1d543a8872f019a 0x9a229ec0190372 0x150408e472f96e2)) (q (w 0x15062328db6823b 0x24823aac43f001d 0x24be2478a9d14c2 0x223249ac5450a59) (w 0xd2a08fc127023e 0xc7c66e434b857e 0x3c345f1488d8586 0x14462b78510926f))))) (q (q (q (q (w 0x229c18182670cd1 0x2d045084669856e 0x604226817c927f 0x250e0038854889b) (w 0x1c3fe495b90c6 0x11418849678ffe 0x1c4264981808e 0x14ac3fe498390b6)) (q (w 0x1d2c42d47fd8a46 0x216e27786cc8e97 0x38437582530ba1 0x9f2129c1a10a92) (w 0x16bc35282011482 0x80662e87050bf6 0x21824c3c5cd0ebd 0x1440c240338066))) (q (q (w 0x2186274883680a3 0x17d2284c509130d 0x17ec534832503b6 0x13bc42a41db8b5e) (w 0x198c3cb85ce8beb 0x17ec5f68327180a 0x163c41983630b5e 0x17ec65d88830bea)) (q (w 0x1e5e2fd8cba8beb 0x1c2c602498b89de 0x17d42be83271323 0x45608a86ce8beb) (w 0xf924cac4e90f2d 0x4521f2c0090802 0x7dc6e98d0f0546 0xa8e2fd85af064a)))) (q (q (q (w 0x26fc32981cd1111 0xa8c0828a1903f6 0x16bc5f6858f064e 0x338c42285f50bf6) (w 0x14220e6c8450bf6 0x17d40e686ff1b2a 0x31f439e41cd908a 0x374a0fdc58f1b2a)) (q (w 0xf940e841db83b6 0x2fec054894104ae 0xf962fd85af0d4a 0x142638084e50a75) (w 0x29021e0c3c1080d 0x265442245f5846a 0x222634289d48e7b 0xc3c492842307c9))) (q (q (w 0x13c44c8430f846a 0xf964228797064e 0x338c42a808710ad 0x1cf43cb83e509e2) (w 0xf9642281cd0bf6 0x1dfc3af8c9903f5 0x17ec2d786ff0c56 0x143e36a850e83f7)) (q (w 0x29a45fd862f0c89 0x2402322c5af0bf6 0xde2019c5d10066 0x13942ca859b0cca) (w 0xc1c28745958e0a 0xc3422585f3080e 0x2242d1837904ee 0x163c2fd85af0d4a)))))) (q (q (q (q (q (w 0x65c18642778012 0x19f41438972861b 0x17ec36a83c10c96 0x28ca1bcc58f1066) (w 0x126418384051c72 0xc341bc8d77069e 0x28c40fd82770312 0x2c1648e250952)) (q (w 0x165431683c70012 0xcc317823b016e 0x17ec534858f0e0a 0x9de35285af09ca) (w 0xc3636a85051aed 0x157c4b0834502dd 0x9dc2cb830d0932 0xf1c164800b016e))) (q (q (w 0x18bc316823b1c4a 0x139438284a90066 0x17ec534858f0d4a 0x262c43681fb0b5e) (w 0x32ec0fd88830c8a 0x73442285fb07ca 0x2c0ed82a28017 0x133408a400b908a)) (q (w 0xc4c188869f0fba 0x35840fb83250d4a 0x1a7c62c40338c06 0xc941408a410fba) (w 0x23ea05bc0330c06 0xc940fb80b7020a 0x10441b40b78c06 0x4564e784e9106a)))) (q (q (q (w 0x2c2405b86030d4a 0x2b1c0478842816f 0x20ec05b8811107e 0x311420341cd8016) (w 0x2ec08383c91896 0x123c27786a51236 0x2b1c4218c77191a 0x20dc005883b1022)) (q (w 0x2dc41f8927039a 0x76e37c87e2839b 0x67c10a80571969 0x20d41c980bb016a) (w 0x204414d883b035e 0x2c49384e9065a 0x249c0d7829b03b6 0x20ec41f80b71022))) (q (q (w 0x2d641b81cd0016 0x21c4418ac7124d 0x20ec0e68835016a 0x2dc408883f0016) (w 0x7365638832816b 0x76e043820d1105 0x220a0fdc00b1076 0x2c41d8087039a)) (q (w 0x3c1638be284ef 0x1f8c2978bc317b6 0x26144bf8a630a62 0x220c24180bb04ee) (w 0x13c4005883b010e 0x204405a81fb1072 0x220a0fdc83f016e 0x2c41d808709fa))))) (q (q (q (q (w 0x20da0fdc83f03f6 0x9de05a81fb152a 0x11940838e3709b1 0x4fc0858cf88503) (w 0x15c3f1819f0282 0x1d043fd8ad109f6 0x20e41408481092e 0x20dc274898504ee)) (q (w 0x2dc40886a503f6 0x2d4005883b107e 0x123c4908b6483f7 0x3384072821684ef) (w 0x13bc005843f04ee 0x20d413bc107091e 0x502140c0b503f6 0xeac2228a630982))) (q (q (w 0x235a151c4b916ca 0x5ac01742c9958e 0x224c66e8e5f149e 0x2b1c2f288330ff6) (w 0x210c16482a30d42 0x13bc1408837011e 0x2dc408800b1076 0x7ec41a883f1072)) (q (w 0x235c0b9402f816a 0x1b0c4218ac71066 0xbc27585c9145e 0x204405a81fb106a) (w 0x2c352883b107e 0x39c0b9402f816e 0x362435286c3016b 0x5ce01780b70642)))) (q (q (q (w 0x5cc4198ac71041 0xc9c54a4173816e 0x3b9c40a41fb805e 0x7ee56380b703f6) (w 0x1a4140cab50fc1 0x68428e8141122e 0x7ec05d80c70fee 0x215405b8ac7064e)) (q (w 0x22420fdc02f02e6 0x20cc42a8999034e 0x245c53f800e8547 0xb0c164c0e301a6) (w 0xc4e1b3876e861b 0x249c16182c90545 0xbc0b981fb1066 0x5ce278800b10ea))) (q (q (w 0x167a0fdc88905b9 0xa8e2b981190cb2 0xbc0b984291105 0x17a428988e282e7) (w 0x5ce0b9887e8593 0x42449b80e309e5 0xd8c49543458d4a 0xde651c8754869f)) (q (w 0x28e41bc82cb0bcd 0x10fe193802e87cb 0xc44350807309b1 0x43427486a50716) (w 0x7240398440888b 0x7fc484444b8d4a 0x257a0ffc379001e 0x1352186c10d061a))))))) (q (q (q (q (q (q (w 0x4342748a6b00e6 0x1cc0bc844480e7 0x43422581ff14b6 0x1ce017843f09d2) (w 0x7fe0ff849707c9 0x1ffa1bcc95d1105 0x62410c83610326 0xa6c0d78105158a)) (q (w 0xf9642a808f108e 0x17c0a0819f0fe5 0xa6c070821500ae 0x30c4405444589de) (w 0xf940d78ac7088a 0x2c05b843f00e6 0xf96017885510fe 0x2f6c07f8069001d))) (q (q (w 0x13bc0cf81690282 0x11843f5416981c2 0xd8c0ea880302d2 0xf9442c808f10e6) (w 0x10fc039846510aa 0x21fc00580b7005e 0x1ffc0cf8a0087cb 0xe4c3f380bb018e)) (q (w 0xa6c10a805700be 0x6bc7088883010e 0x10fc03983e510ea 0xf96005802f10fe) (w 0x111640a808f0b39 0x17943fb81690501 0x1cc222881f005e 0xf9440c887f087e)))) (q (q (q (w 0x204a140c0b70016 0x111440f8281041a 0x2c1f28819102a 0xd12039c073016e) (w 0x10fc03988330586 0x1ce01780b70016 0xd444cc81a71295 0x42449b89b701c6)) (q (w 0x2122084c2c310ca 0x4244358087011e 0x426352830d10ae 0x73640b8865039a) (w 0x7fc52d84770f99 0xec4274810d049e 0x734435808710ae 0x424419881710ca))) (q (q (w 0x7fe04786b6839b 0x20cc40b827710ae 0x73442488650212 0x2c05b802f10fe) (w 0xbc193807302e6 0x1ce2ff824e805f 0x20e205bcce31091 0x335a084c02f00e6)) (q (w 0x2dc04388830762 0xbc2ff810910ae 0x2de00588651072 0x1b3c0198739122d) (w 0xc940fb85ff1946 0xbc41c80b7102e 0x2de48b88388067 0xc8456f8a0b08d1))))) (q (q (q (q (w 0x26dc07188290586 0x20cc19082c3016e 0x2de01788390066 0xb0c19086a50da1) (w 0x20e40198833016e 0xbc27886748067 0x27ec41b40338066 0x2dc1a78832816f)) (q (w 0x128441d868b0906 0xcc291802f0bfe 0x2c41d88350762 0x4261b182c8816f) (w 0x2dc005883b09de 0x5cc4938d5e82e7 0x280a05bc0b7005e 0x20d444c8833022a))) (q (q (w 0xbc2ff86a5139e 0x2044005883b0066 0x12fc42d40b7816e 0x2dc421802f0efe) (w 0x2dc421877f10c2 0xc9c5f540b7805e 0xba08ac02f016e 0x3a039c0b700e6)) (q (w 0xc9c1a6417394e6 0x2de01785ff016e 0x1cc42a81db10c5 0x2c43a80331abe) (w 0x45405b86bb005e 0xbe02088628017 0x2ec5e188af0a39 0x21b440681a31dce)))) (q (q (q (w 0x298c75d85310fea 0x17fc43f8ab912fe 0x1a9452f86c310ea 0x218c24180871106) (w 0xce196802f1042 0x2ae40a688cb0165 0x128443a89910756 0x23bc043848312fe)) (q (w 0x198c4a0404190da 0x17ec0598c050b9e 0x21d41d584030b5e 0x23bc4bf84a10082) (w 0x120c278832d10da 0xce0198863010e 0x220a020c2b712d5 0xc3a039c0871aa2))) (q (q (w 0xbd427882010c72 0x2de2fd85af0016 0x21b208ac1eb02dd 0xe4c43a80b70dba) (w 0x21c44184830936 0x20cc017882110c6 0x1a1c3e2416f8066 0x1b245e341a3878e)) (q (w 0x220c241868d116e 0x1e542048e09010e 0x1dec4bf8d130bb2 0x23bc0b782b70672) (w 0x218c24180331066 0x240d1416f8016 0x2cc0b785fb0d8e 0x1a944bf88750b5e)))))) (q (q (q (q (q (w 0xbc24180870936 0x23bc005803305ea 0xadc1a7416f90c6 0x21d40e6c00b0347) (w 0x20cc0b7886d016e 0x220c01788210066 0xbe24d8863010e 0x198c13e85f50c75)) (q (w 0x69c05485d10846 0x13a462e836305b6 0xbc24d82f50d4a 0x1b640058207056e) (w 0x21d405985fb0b5e 0x19441a44033839a 0x2de2d782350472 0x194c5bf84011135))) (q (q (w 0x261a0b7c5af1482 0x2cc05b816f0dfe 0x2c17a86a50bf6 0x32d205bc02f0936) (w 0x2ec1bd87f5033e 0x8541c9805700be 0x21fc14d81af05a2 0x2dc43a84e90efe)) (q (w 0xbc10380331106 0x328c017403385a2 0x2a52019c0331042 0xcc419802f065a) (w 0x5040cf87f4816f 0x69c10a805700be 0x27e4406874301be 0x21d443f83790536)))) (q (q (q (w 0x328c52f85ff1042 0xbc19684e913f6 0x2dc43680331066 0x2152019c8db005f) (w 0x17b205bc02f0bd2 0x2cc62e85d10cc6 0x2dc43a85af0bf6 0x33c070880d031a)) (q (w 0x215400880331066 0x2152019c86d005e 0x208205bc02f1056 0x12b4019816f904e) (w 0xbc42a86a50962 0x5ce01381728067 0xbc42a86a502dd 0x102446581de839b))) (q (q (w 0xa4443f88e10bfe 0xe3c1d486a50536 0x4bc1d28c150722 0x4e2097c3630016) (w 0x21fc0cc85ff02e6 0x3cc23082190fea 0x215427786a5025e 0x2f12097c363005e)) (q (w 0x304a0efc13911e6 0xb420380890106 0x22bc0928b23077e 0x63c40687f503be) (w 0x1e6c0978189031a 0x1a7424088331106 0x13bc25b84910926 0x21b45b98863039a))))) (q (q (q (q (w 0x22601788550066 0x298c159807d0fe9 0x5cc40d8651089e 0x274c1de89bf172a) (w 0x22944d685fb0166 0x22436c877f011e 0x12dc34e84930922 0xeac00886a509de)) (q (w 0x21540198b7310c6 0x1f60e68207005e 0x13bc1968d41096d 0x4be2b28be88113) (w 0x2154019808900f9 0x222019c02f0022 0x237401788550022 0x1ea203ec02f05a2))) (q (q (w 0x2b1c44185c90e02 0x2e5420388750832 0x21fc05683df0ada 0x20cc01984eb0cea) (w 0xbc42a84ad00fa 0x81c0ff88748113 0x736129853682e7 0x17ec52f8c5d15f2)) (q (w 0x22443181730b5e 0x21fc2be86a5040e 0x215401984eb0cea 0x5bc03e8833005e) (w 0x22601788550d4a 0x17ec52f81cd18b9 0x1a7405b882102e6 0x2dcc25b86a310c6)))) (q (q (q (w 0x21fc03e88330112 0xcc2be84eb0cea 0x3112019c02f10aa 0x1c2c29f8911020e) (w 0x12ac25786a50afa 0xbc42a80330966 0x14e41ef891080fb 0x22403e886c8113)) (q (w 0xcc25784ab0966 0xb3a03ec02f10aa 0x1a945bf800d065a 0x35dc4e7800b05ea) (w 0x8d411b8a41170a 0x297c2e886ed0c76 0x362d785fb0166 0x22643f8ac713dd))) (q (q (w 0x21b44068c310ea5 0x22444186a30aaa 0x2cc33185d0816f 0x17fc01780110b5e) (w 0x68e0d189ee8167 0x273c41041cd90ea 0x26b405981cd03d7 0x195c2ff8c5b0d86)) (q (w 0xcc257800b0d4a 0x7aa059c02f10aa 0x241a0e6c87f158e 0x1554436880d1862) (w 0x1a940e688830d46 0xbc42a80330966 0x73635c80b310fe 0x224431808f1105))))))))) (q (q (q (q (q (q (q (q (w 0x20cc3a2882100fa 0x215401984af039a 0x2260598875005e 0x5cc38580b51065) (w 0x208403e8863011e 0x1a9404487a70d86 0xbc42a8033095e 0x1a9400680b310fe)) (q (w 0x215425584af0022 0x2cc0198421005e 0x21fc25980b6801b 0x21d435286c10166) (w 0xe1c301882118ba 0x215401984af001a 0x138425a400d805e 0x1a941d74033891e))) (q (q (w 0x20ca03ec02f10aa 0x215410381731812 0x2154352816f10fe 0xbc008800d0152) (w 0x2c643aa407d80fa 0x138410b80d501ca 0x1f44318089891e 0x1f6017800d10aa)) (q (w 0xbc42a800d0111 0x2c240b988208113 0x22443184b911ba 0x2a442a867510fe) (w 0x2ce0178011001a 0x208466e81731065 0x2a458481550a6e 0x2244318011001a)))) (q (q (q (w 0x21fc03e87010afa 0x1a8401788550cea 0x68c3cd407d8166 0x2c24410808f1106) (w 0x21d442a800b00fa 0xbc008800d0152 0x2154277808910c6 0xba4296400b805e)) (q (w 0xe3c051400d880e 0x1f614f8cc4805f 0x1c72044c261036d 0xfec0dd80f70032) (w 0xc0c30c82db05ba 0x1dd2051c2b712a6 0xadc18082ff007e 0x2ce1c8893c8153))) (q (q (w 0x2d6180834b0609 0x20ca05bc3631d8d 0x11c309416f927e 0x6de56988328347) (w 0x252a05cc4910171 0x73630b8b3f0b76 0x29420f5c199082d 0x7fe15b8ec70616)) (q (w 0x6645e98bc30b09 0x2b4c1a88d148403 0x23c42542158a46 0x187c79e4217810e) (w 0x101a11cc301016a 0x2f7a127c5430aae 0xb4c37142538ed6 0xcac419426186da))))) (q (q (q (q (w 0x9f62a480d884ef 0x44624b811109ad 0x20f441d896d165d 0xace1c788f68503) (w 0xb72167c6a7146d 0x4145fc42d3921a 0x15dc0a74305832a 0x2e5425a414f892a)) (q (w 0xc3e1e788c0861b 0x1c5c6f386210f25 0x1b2405e80c31a5e 0x1b9448f86e70d06) (w 0xc8615b836f1a5a 0xc84372843113cd 0x2b2c419432586de 0x24c02487a08657))) (q (q (w 0x24e481807513b6 0x20ca196c6731065 0x15c404e40ed81da 0xd166a28832813b) (w 0x20ca1a4c5670ced 0xd8c4ef40df81be 0xd360cc83c48697 0x2eea163c2c71065)) (q (w 0x17ac16e434f864e 0xe941d48263168a 0xdee31086e686f3 0xe1e27680e51269) (w 0xea44ea823f0db5 0x20ca121c35f0486 0xbac41941bd837a 0xbbe177883285d7)))) (q (q (q (w 0x20ca18cc3191065 0x39c41942ed85da 0xbc6178883281cf 0x20ca179c2f31065) (w 0xb4407840e981d2 0x34e069883281e3 0x20ca06dc0db1065 0x3bc41940e381c6)) (q (w 0xca6194883281df 0x20ca0e1c1c31065 0xc7c419431d863a 0xb0e1618832863f) (w 0x20ca171c2e31065 0xdd441942c5858a 0xdde1bb883286eb 0x20ca0e2c1c51065))) (q (q (w 0x73c41941cb8396 0xcc61688330839f 0x20ca0e8c2d103a1 0xdf441942e785ce) (w 0xebe45a883286fb 0x20ca1dfc98d1065 0x257c41943c5937a 0xf7e4d18832879f)) (q (w 0x20ca1f2ca751065 0x28a4419440394f6 0x10c64dc8832882f 0x20ca21fc9451065) (w 0x29e4419444594ee 0x35e06b88328897 0x20ca227cac11065 0x2d9c41944699626)))))) (q (q (q (q (q (w 0x1266615883288ef 0x20ca255cc7f1065 0x22ac41944ad9a7e 0x12c666e8832895f) (w 0x20ca259c94d1065 0x353441944c191ce 0x135e6da8832899b 0x3692279cbc31065)) (q (w 0x2a2441944fd85a2 0x143e4f988328a0b 0x20ca1c1c2d10705 0x2a2c419451d96f6) (w 0x14be2ed88328a5b 0x20ca29bc8e51065 0x1eb441945398f32 0x150e3a188328a7f))) (q (q (w 0x20ca2afcab11065 0x27ec41945859166 0xcee19d88328b2b 0x1c622cbcd331065) (w 0x2f9c419459b85a2 0x163e2c788328b3b 0x20ca2d1c2d10dd5 0x17bc41945db912a)) (q (w 0x179e46188328bcb 0x20ca2f4cd411065 0x228441945eb913a 0x17be69b88328bdb) (w 0x9fa2f9c88d1065 0x57c419427f85a2 0x1b6168806c82bf 0x20ca08fc11f1065)))) (q (q (q (w 0x80441942d1922a 0x85610a88328403 0x21322facb031065 0x2f6a2fdc8510016) (w 0x1acc14e45ff89fa 0x29641fa46038cae 0x37401a46138426 0x293410e8202806b)) (q (w 0xc8210ec13f062e 0xc942c343218a56 0xc8629583210ace 0xc96162837505e1) (w 0xc3626f848f0619 0xc4a0c3c4ed030d 0x258c38e431386ae 0x395461743758a32))) (q (q (w 0xc6226fc6170c3e 0x3944f24319863e 0x187e3e9891e8c33 0x19ea31cc0871105) (w 0x15cc13f42a7854e 0x13ca13fc4e70016 0x1a541774645834a 0x194e4b388088ca3)) (q (w 0x1d4a20ac4150c49 0x234a312c9ef0ca2 0x2d9232cc6250d26 0x148c64e46638926) (w 0x13fe15984fe8ccb 0x19ce06480a9105e 0x50233ac0bb12f9 0x19de5e98e191566))))) (q (q (q (q (w 0xd2c1b186e91a29 0x9bc4a946878a46 0x185c52546a584d6 0x1b9469686e70d96) (w 0xa2c352865e8d6f 0x38448287fe8cbf 0xb1c57646a58176 0x1b1e06f81408d77)) (q (w 0x39f474b81af0829 0xa2c2da422f845e 0x105624884068517 0x124631781cb0bad) (w 0x13122dac9a50bad 0x159c32083d7144a 0x131601e872087af 0x2842364c3131745))) (q (q (w 0xf2c02b83f30756 0x154c5c546cf8272 0x1b6e1a98b428da3 0x255431b870d1bed) (w 0x237a36ec00b04ba 0x139c1dc46e38866 0x1ba60858f288773 0x1bae031810b026d)) (q (w 0xf9a1edc78d07b5 0x1a9c27282cf09a6 0x31e06384d0859f 0x18e2269c521099d) (w 0x101416746ed9442 0x240c0c242cf8016 0x1be601b88c0880b 0x1c664a9803f114d)))) (q (q (q (w 0xd2c15b8d2d0ce5 0x1a14696473986c6 0x12a421081148e7b 0xf2c5da41158ab6) (w 0xf6e3bb83da8843 0x1c9c0ab899300c1 0x3043bd87130f26 0x2b4429083f1007a)) (q (w 0xd12030c46515de 0x14c44d4455b8dfe 0xdd61ba876c8e4f 0xcbe440832f0b91) (w 0x1d06431808710a9 0x5b437d432f865e 0x14050817a82db 0x122c5384005856e))) (q (q (w 0x21520bdc33305fa 0x218c199c0870042 0x17ea197c32f0917 0x21c04782171cd6) (w 0x23e197882110c6 0x85e1c8838f06e9 0x23a197c02110c5 0x105425d408f8916)) (q (w 0x122e4e586e4882b 0xd5c594849f1685 0xfc400984c48977 0xf46d544c587ee) (w 0x17ee1fb83f10026 0x1d0e3fe89191015 0x2ee208ac11502e9 0x2a6a1e0c4070782))))))) (q (q (q (q (q (q (w 0x6645994745892a 0x8ae11588208eab 0xbb20e2c1c51041 0xb1c177475f8d42) (w 0x25fc42a477581a6 0x14123bfc9a710ea 0x1d7c26c478d821a 0x1366085813d0092)) (q (w 0x1d7e39184cf0b11 0x2fa3cac7b30c71 0xbb205fc37106ba 0x14d441042ed8d36) (w 0x504012800e86bb 0x19c410437197b6 0x2c0808bd080cf 0x122c48f410189d2))) (q (q (w 0x61e07081868917 0x254a113c2271041 0x3b4c3e640898112 0x1d641d88393093a) (w 0xa0e00c8282893b 0x1f9229ac8a70e32 0x1a6e3f387f1000e 0x14bc07386530316)) (q (w 0x11c1cb83170d52 0x41416180631302 0x14be18f82fb02e2 0x1d66440800710c5) (w 0x14bc09b865d11ba 0xc7c0c482fb02e2 0x12bc09b452f820a 0x2c523cbc105063e)))) (q (q (q (w 0x12cc21881a70b5a 0x3134259c8210586 0x139c329818b0d36 0x12bc20684ed09e2) (w 0x414297879700ae 0x12ca257c31f0312 0x4142c2805701be 0xc7c2c2879f063e)) (q (w 0x41406f815f1d96 0x10c42d644af895e 0x2002297c2c31302 0x14e420e87e90316) (w 0x1a401286510a0a 0xc7c0c480e3026e 0x21b2012c105095e 0x37c40644af895e))) (q (q (w 0xb042594505831a 0x15c0c7818d05ea 0x12bc2828189026e 0x17ca160c31f020a) (w 0x3b2c00744b38aba 0x4dc0af82c10a5e 0xc7c0c484af0a0a 0x5f2012c025020a)) (q (w 0x8436642c180fe 0x2a9c37d44af906e 0x2a438c88c08a0b 0x15763578cbc8a5f) (w 0x31820a7c6d5029d 0x67c5fc45858af2 0x43e0878eca8ca7 0x47a006c0eb0019))))) (q (q (q (q (w 0x10041bf40eb824a 0x6760ce85c2823f 0x17aa01ac0690069 0xc9c0b4437f863e) (w 0x1006276892e82d3 0x1c521a7c6a9069d 0xd8c0fd45c3834a 0x146e291851a83f7)) (q (w 0x77a151c6af0545 0xb344f445eb833e 0x1a6e0d68b9c859b 0x2082366c9070d89) (w 0xaa4410460b8c16 0xaae15588208553 0x20820dec1bd1041 0x181c41046098c12))) (q (q (w 0x17f62fe88208c0f 0x2082300c6011041 0xa9441042af855e 0x1ae0358820854b) (w 0x2082032c0651041 0xc8c41041c38386 0xc7618e88208647 0x20820f7c1ef1041)) (q (w 0x7cc41041f183e2 0x7e60fc882083e7 0x20820fbc1f71041 0x71c41041c18382) (w 0x8861108820838f 0x20820fac1f51041 0x9dc41043298652 0x896112882084ef)))) (q (q (q (w 0x2082111c2231041 0x81c10142298452 0x74e10381d28407 0xac20e8c20703a1) (w 0x81c30842b1840e 0x1836103860c8c23 0xa72103c2070661 0x95c0e8429d8cae)) (q (w 0x1b0a198c5cf0ba6 0x1b5635384e9120e 0x1b9a198c5950662 0x3a1a38ac36f0a56) (w 0x2fcc2fd479780b2 0x6c405283690196 0x3a144be897f1a2a 0x2c9c29183b1117a))) (q (q (w 0x182c278877c814b 0x10bc46040cb920e 0x10cc33c85ca8363 0x17ee2c485cb8b1a) (w 0xc8c0358441001d 0x1abc1918d348cf3 0xaac152823a8efb 0x275c3cb89648f33)) (q (w 0x1d3400181b88f2f 0xd7c38f871b01f6 0xb7416f83eb06a6 0xbfc054830103ce) (w 0x139404e4003856e 0x3ee24787de813b 0x954015c02b03a1 0x4fa0f3c5d5085a)))))) (q (q (q (q (q (w 0x3a16fce1909b6 0x175217fc2df1302 0x19c007442d9b9a 0x1c7e00c81b889b7) (w 0x1d360fa811b0621 0x123c5ff8c45076d 0x254409f43b78d5e 0x4ec5e589128f37)) (q (w 0x1e7e52d810d027e 0x1b0435e860d120d 0x182436a46c18016 0x18743c786268dab) (w 0x154c1de84bc8c4f 0xede08683b6897b 0x1a84249834f001d 0x30c05e81fe869f))) (q (q (w 0x7322a9c91f0cce 0x2ffa3d0c91f0176 0x71c4e947a7979a 0x28423d4c5fd0b5e) (w 0x15e43aa47ad8786 0x101620284d48f67 0xb7a3e2c3c30805 0x196436242df9c42)) (q (w 0x19664f7875301ce 0xbca362c1c50999 0xeba3eec0e30386 0x123c3d343af8de2) (w 0x1f7e0248bfe8f4f 0x1a9c005848f179e 0x11602287de8fc3 0xbba33cc1f70cf1)))) (q (q (q (w 0xca423b82c7038a 0x1b1630486c48fbf 0x4ec09f80671251 0x8ac10282268fcb) (w 0xc5c2e28228840b 0x199c67d42298622 0x18e415b81e10082 0x1fae6358d828b8b)) (q (w 0x2bac5cc80890669 0xadc76387190746 0x6c46640898722 0x1dd4007401b803a) (w 0x76033806b0442 0x39fa0bdc2f702f5 0x8861488b590376 0x16fa114c229044d))) (q (q (w 0x8aa17bc623036a 0x7c4023823b037a 0x18040f98724866b 0x17c14c8e1e8b7f) (w 0x18cc158867a8e4b 0x163c2f242b18caa 0x7142eb45e58c56 0xcd411246338c0e)) (q (w 0xcd63bc8732844b 0x19560e0862f135d 0x19ee16e89e10749 0x19c399c06b001d) (w 0x94412b822a8ef3 0x95e165877884a3 0xf3a3f8c1bd077d 0x179a3fbc0ff01a6))))) (q (q (q (q (w 0x46e18e81f50236 0xc7618e837d0fe1 0x1821bec7a507fd 0x148c39c4061893e) (w 0x148c2fd47399132 0x2ec08a45fb86c6 0x12a468a84a706a2 0x3b9208ac5230756)) (q (w 0xbe457b44f989f2 0x23843c7864f071e 0x13e615b83fb09f2 0xa9411287330455) (w 0x181c06f8539064a 0x193e0e283290eea 0x19a627f8e830cd1 0x2fa399c3231c61))) (q (q (w 0x1a143408b9907c2 0x20c20340bf818a 0x5400988cc818b 0x34b2009c01b15a2) (w 0x3272121c2430b02 0x90c39743e18c42 0x1d3c00c82b70a7a 0x2c2c12e42438082)) (q (w 0x144c28a84cf0876 0xda405f87b48c43 0x1b1a05fc5311436 0xeac2da46c78342) (w 0x63410445b59352 0x89c02982048413 0x128e16b84a280a7 0x2c342c586210b19)))) (q (q (q (w 0x1de409f46218d66 0x4c23287bc8f4b 0x50407e87788f6b 0x108c64a82f281fb) (w 0x7142e885d30f56 0xbba3dec5af0bfa 0x16fc3d5823b058a 0x18042d782d1038a)) (q (w 0x1ffe16282ea8fe3 0xf8c0fc80650dd1 0x14d4159872880cb 0x140fcc019019a) (w 0x10412181b507c7 0x32520dac3210e9e 0xf544ff44238846 0x1ba6060878087ab))) (q (q (w 0x80a394c38d0435 0x67c5c5427b84f6 0xd6c365841e9023 0x140451d8e56883f) (w 0x3a454982f08a03 0x204e22287aa81d3 0x3b3240ac1070699 0x206610b88179e36)) (q (w 0x9ea17fca5b05fd 0xbf4750427b8096 0x478d87d685fb 0x99c4b1870e8faf) (w 0x6a42db8b5f0f82 0xfbc44c84bb0cca 0x32406089a70942 0x3261b1852313be)))))))) (q (q (q (q (q (q (q (w 0x20c218cc10d0631 0x199468a86670826 0x12861b182b71132 0x1b9a25dc2b31b65) (w 0x16de2918d150b6e 0x6fc2c486e30b19 0xafc0508302837f 0x1b8e01c88c48607)) (q (w 0x254c20f86e90a31 0xadc33345198a46 0x16dc1d081be8ccf 0x2ca438d876f0f82) (w 0xd6c58b41bf8a46 0x146413184a086b7 0x148c5928f3b083e 0xa2405281be883f))) (q (q (w 0x107c052c523164a 0x2c9414481be883f 0xa445be41bf8a46 0x1e3c2b3845a8523) (w 0x6ec3b482fd025e 0x3b4423183570722 0x63c148829908c2 0x1bc426c816e8523)) (q (w 0x5be27184c101ce 0xbf602085350e9d 0xeda1abc78903c9 0x1f5222dc4e30646) (w 0x14ac2e543eb87d6 0xf9a26cc369139a 0x1362028c90300a2 0xf8c02044d9831a)))) (q (q (q (w 0x1e2a28cc74f09b2 0x7dc18845cb8e62 0x1c3e191810d08b6 0x314238dc19f194d) (w 0x1cc624784e301ce 0x21523b4c94f1105 0x20322fdc7690bf6 0x21523b4c85512d2)) (q (w 0x11942c685698ad2 0x17ee2fd87688f13 0x10bc25f84d310a9 0x11945e0858d09ee) (w 0x1e2443f44d390fe 0x17ec26984068f13 0x2a444aa862089a7 0x6e446688450646))) (q (q (w 0x3a7431487c90eae 0xecc1d8849f0cb6 0x64c0838b910876 0x10242be84bf099e) (w 0x148c44185150ac6 0x21545e084650b1a 0x6e63c4887f09a6 0x173c43d85a91659)) (q (w 0x2ae43188607029a 0x10bc5c884070756 0x148c44184cf129e 0x1c8c25f858d09ee) (w 0x20c27a84068767 0xabc38d809b0ebe 0x15fc3fa8951033e 0xecc229846708aa))))) (q (q (q (q (w 0x253c20343b3897e 0xabc38d809b0106 0x1fd44418951033e 0x114c23384550a36) (w 0x21541d9858b0b12 0x4da0dcc1b90cae 0xfca1d9c323021a 0x31404d403b8076)) (q (w 0x1da2062c1950e36 0x91c33941b98372 0xe7c1ce8661105e 0x2ec1d988450a5e) (w 0x12fc2428c1b12fe 0x25442c185810312 0x129a123c18f0fea 0x15ac1d687b7098a))) (q (q (w 0x160c25f8247099e 0x2112123c5810dd2 0x134433980bb0766 0x10dc1d082971356) (w 0x1fd44a882471dae 0x16040c484bf031e 0x1be449442478b06 0x91c43f42978176)) (q (w 0x253c3aa8406848f 0x1ce42978883071a 0x12fc14b83b3108a 0x220a14bc951020e) (w 0x2ae44a786070d0e 0xa5c2178157080e 0x1fd44a882af0e36 0x16042b18189031e)))) (q (q (q (w 0xaa40494157848e 0x1d340fa80550b5a 0xecc494806500fe 0x1564a881070646) (w 0xabc65388cf0189 0xe844a386fc80cb 0x18448f409386a2 0x4c2c385130126)) (q (w 0x19443f870d08ca 0x211439c8883129e 0x63c3fa895100aa 0x6242be84bf0d66) (w 0x1de2009c1b902ae 0x1c4a02ac181028e 0x2a439a84a70036 0x1ba415b87191a32))) (q (q (w 0x1eec00988548037 0x17741f840138372 0x173c0d383ab041e 0x15e421e40618ba2) (w 0x1bd437b824f0702 0x220c30a80610d2e 0x1a1c7498c9b0e1a 0x1acc308857d0536)) (q (w 0x180c3fa846510f6 0x186009884510fe 0x263a032c70d0939 0xc3a030c01300c2) (w 0x21fc43d8da107aa 0x4c03085690f72 0x93c02c81b080c3 0x18fc36e86130a26)))))) (q (q (q (q (q (w 0xa6c7498c9b0c2a 0x21fc23286ab0afa 0x17da049c10d0b5e 0xf7409b8755060e) (w 0x184c12780570af2 0x326c30a863f0dba 0x1aac2be829b1d26 0x67c086887f08ca)) (q (w 0x1fd42d780930176 0x2114359887f053a 0x326c235821a8127 0x148c149835b018b) (w 0x21fc23280131106 0x24c032887482af 0x4c2be86b302ae 0x2382030c76900c2))) (q (q (w 0xfd460d843704da 0x23416b835306be 0x17c23389930e46 0xa642308ed1050a) (w 0xa542034065831e 0x10f40be857902ce 0x25541c083970102 0x2364a781950232)) (q (w 0x20c47585791115 0x24e0ca811908e6 0x3260df80c91c8d 0x11e440881eb1251) (w 0x234203855700ee 0x32203bc093129e 0x1fd403b88831132 0x4c422865700ca)))) (q (q (q (w 0xac282406180c2 0x5d434b84a9103a 0x11e40f5402b8df6 0x1640f1821080ef) (w 0x1860308768811b 0xe3c06081a906e9 0xd44739891f105e 0x198432f86150dfa)) (q (w 0x21fc44184650536 0x1c3429185131e76 0x1da049c57d0d66 0x2a9c4948e250952) (w 0xd440d3802b0df6 0xae315891f119a 0xe340408133001d 0x2ec0548c210dd6))) (q (q (w 0x1de0838653097e 0x1dc1c9802b10e9 0x220c032822d0fea 0x81c291851302a6) (w 0x18404986b305ea 0x924369402b8026 0x119414d8e93042e 0x3cec25f801b10fe)) (q (w 0xe6c1ba40658dd2 0xe3c1c8891f1e46 0x155c3d984068127 0x220c4a7809300ee) (w 0xe441c781070942 0x1fd4116801b071a 0x1ba40a98f3b097e 0x1acc17a82070e56))))) (q (q (q (q (w 0x4c01580650cae 0x524226401b80c2 0x18461b880c8057 0x4043d2401b8036) (w 0x64c08384e9120e 0x64c3ce40619102 0x241c032c1010ef2 0x24e25f885e80ef)) (q (w 0x210438781790e65 0x2d8448540c9923e 0xd8406a87790192 0x297425b80bb091e) (w 0x2144404848f0126 0x18428988090a4a 0x32603085688127 0x1fd208cc60b1ba1))) (q (q (w 0xd84099c87f13fa 0x4fc5e98189101a 0x3543bc800f0216 0x2dcc52e8119120e) (w 0x24c064848f09c2 0x582030c51300c2 0x32624784bf10be 0x214208cc5fd0ba1)) (q (w 0x2032064c8090192 0x144c2958149994a 0x141c3858ad682af 0x21520abc57d02ae) (w 0x18404981570a46 0x141c274806482c3 0x55c0b080658e86 0x288a0abc0610126)))) (q (q (q (w 0x1da0b0c60b120e 0x12fc0b08743108e 0x148c0ab809300c2 0x5862d6898880ef) (w 0x182c2838a2300c9 0x184049815700ee 0x196070880480c3 0x2aa03bc0e11005)) (q (w 0x255c03b80938af2 0xcc5b983ab00ca 0x32442a800b015a 0x18428985230a56) (w 0x1924329800e80ef 0x67c08381de8157 0x13a4193879e8193 0x59e005887a82af))) (q (q (w 0x52442a417d9102 0x21fa0a4c51302a6 0x20ea0c0c80d1862 0x656005860d19c6) (w 0x220403081490301 0x6c608681568303 0x40427d80c90fe9 0x32624f84e90176)) (q (w 0x1ee20dcc1930361 0x392416e40c98192 0x351c32186411af2 0x6e442282b70536) (w 0x1494406887f0192 0x5f444080610302 0x2b404980328193 0x21d2049c85310e6))))))) (q (q (q (q (q (w 0x24c2748dd10c0a 0xcc1d589568127 0x184289809310aa 0x3240be888100ee) (w 0x3744302898e8127 0x24c44184e90016 0x18403b88810192 0x101c23a82ac80c3)) (q (w 0x139404e8705059e 0x24e4ab887480ef 0xb6404ec06110d9 0x247c4c282808193) (w 0x106435c80bb0662 0x186c0b880091bfa 0x167c34e89f107ce 0x22fc3e783c90b42))) (q (q (w 0xd8c353800b0ae6 0x1dc0d081b109ca 0x32444181490a26 0x2e540494009813a) (w 0xcc2b8856d0756 0x2c42a887b015a 0x1de45ea403390da 0x333406a89230b26)) (q (w 0x13a435380ad16e6 0x21b40198855120e 0x18d414686f48067 0x101c4228d0b10ea) (w 0x1c0428484290242 0x1ee429888831a7a 0x144c43686a7101a 0x220c298880c80ef)))) (q (q (q (w 0x21b403b89071a7a 0x18428980090066 0x24434785108013 0x6943cd4033892a) (w 0x26004888080c3 0x1de43e8523109d 0x24e43c85231099 0xc3204ec8ed10a9)) (q (w 0x3322056c56d0ae2 0x240c1c286a104f6 0x3543bc40c9830a 0x39607287ac8243) (w 0x38ba0a4ca5b001d 0xc8c54a41718d56 0x66c68e80c88303 0x37c4357810d0122))) (q (q (w 0x326693890309ce 0x175c03586b1078d 0x17aa0dcc1c10456 0x32120dfc6b5092e) (w 0x372c2d241c189ce 0x2b42a2840683c7 0x2f4c09940ad8ae2 0x1a9c00581070f4e)) (q (w 0x13a424780cf120e 0x31d4406818d1102 0x4ce440848f09d2 0x13a42c6810719d5) (w 0x11940808779120e 0x4f20f5c8810012 0x213c43881070cea 0x13a4004813303d6))))) (w 0x4043bc89070daa 0x1339102 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2089335803179020477182021611143208),(2,30829637780736124196659219),(3,8120885333),(4,118205553811509),(5,2040039),(6,8043753310768690602117),(8,1351764),(9,7933054781343073214504),(11,37936372719621),(13,7933054781343073476661),(14,1049439877441421352),(15,534838459464552835211485028361),(16,139102516093015),(18,12281348129),(20,66800826099900788803485832),(21,7637807833260030664854),(23,68723436609568),(25,8302021240249377857686),(26,882795697455374469),(29,38487470694407),(32,68723168157716),(34,9076770979996406718599),(40,8486502186286723874976),(41,574473698805677192465142054952),(42,67102393472022190935318568),(48,8302007711853947527208),(50,1035945022283628572),(51,9195020328),(53,9195003944),(54,614083548195143307569361199157),(55,11953940565910712549380),(57,53332153114644),(59,9298239993615932465245),(60,25389656068923176257732614),(61,68727060275217),(62,62128917020689),(66,9187564042126735638712),(67,16979255381),(68,391846156621488175),(69,549707644132965457773498335366),(70,56627600588807),(71,1139536065151549495),(72,9076811514592278274198),(73,9298194957618987671645),(76,132503634845841),(78,138552692973661),(81,3726634149045950914598),(82,37783064370525569238310953),(83,1787976884513071108),(84,3173222820734921252885),(85,6789108966739917553809),(86,8449622218285310992597),(87,69823915677937673894011027),(88,1085494519158989007),(89,33551454981412405790564396),(90,2287643987311497232388),(91,562984041973194793),(92,986407079945412756),(95,4612194981815834304541),(98,309519164927489472261253333033),(99,414377898989232157),(100,69521536662591673902268457),(101,136905372737576),(103,972894631593746485),(105,10000425012),(107,118208037281844),(108,990910679572783251),(109,117107988783156),(111,10537312308),(113,10000310324),(114,1031443076353794181),(115,14295408692),(116,66497856856305024539598900),(117,959349742952816692),(118,117108525670452),(119,117107988668468),(120,7822122130718134927413),(124,109409662066710),(125,1013430876867567812),(126,7969822190145027342376),(128,16711868563),(132,7969952775289411379241),(135,945856537599049875),(136,1108007568621101203),(138,5111721881338157974600510385954901),(139,9076798001593970188423),(140,8707903660214080274472),(141,968374534258720808),(142,8080633274370245238932),(143,8892371100950639321293),(144,117107988701224),(145,1121531562716471480),(151,53332421566486),(152,122060555919507),(153,76473413496120572977258536),(161,69218862224589580804358277),(162,3800421136335905292304),(164,7969822190144960217222),(166,1085494519158907076),(167,120960977658043),(168,549711270762787296477539614862),(170,123709353918621),(171,9187446923243294007446),(172,999919524336812174),(174,418863904819781661),(175,950360136756658228),(176,9076626847213527859350),(178,9335174030110769184952),(179,2039910),(180,1121513417485820049),(182,76473782453557428969046052),(183,77682819070744941636812852),(184,127008694264021),(185,8412674626460431327273),(187,7674638251220450508936),(189,31133049872302542757879812),(190,983142),(192,1040455223410614312),(193,139104865656919),(195,123709353820317),(200,3320796782121629925382),(202,75264487735103866450395177),(206,1013430876934627473),(209,74357719596926305678991495),(213,33853723433401847286186060),(216,1121514516997472413),(218,309515841008805451419150098472),(219,56826302378620841930293300),(220,328071418643748883481028018338591961096232),(221,222105577119788),(222,95118829191208),(223,4990042280206309279021410064433297),(224,123709488226439),(225,90718635196456),(226,125905154768936),(227,125905155432488),(228,1108004270018969747),(229,125905692565556),(230,65289853238766847614820412),(231,125905155432500),(232,774709854475821097),(233,1026915284114505769),(234,68725986951197),(237,55531847475285),(238,508963389318750249),(239,65287897924441177293209745),(241,77379554490088415019925649),(242,11953940565911384195142),(243,4787215711312213236697871264686121),(244,17531416839961858464342022),(246,65289853517990023437983796),(247,100617059360808),(248,96218475716648),(249,127005338427432),(251,127005875298344),(252,207990551285516637873866186770),(253,68726724927508),(255,215419702752330950350376943620),(256,972878684515082292),(257,1035923583015108649),(258,574473698252265853157117050920),(259,1116994424627699753),(260,53332421566493),(262,563005485268787285),(266,55615199843208263807565876),(268,62126433837088),(269,563012079989465129),(270,40878487241341520785761038967338434710),(271,8449622214436684669076),(272,1819484489316114470),(273,6789194543930004275240),(274,574460400068223070638363279400),(275,8560118003803140194344),(276,609136623815170812868958421032),(277,8560118009300698333224),(278,10804756496),(279,110016861775403971802210345),(280,6241755206),(281,220455974060076),(284,309519165370229344977742381060),(288,136905372737749),(289,2535548817783977116504578010185756),(290,74355948493304302285168775),(293,8302007711853813309576),(295,139103053660317),(296,8744801627218558124072),(297,30226466282644251840389124),(299,100617327550504),(300,7010614031154278482062),(301,463918595878346759),(302,76473708756679523212951740),(304,563017027187785773),(306,56631627210784),(308,28412966872730374338822148),(312,247617327813474943094565208134),(314,12819341489),(315,136901613223976),(316,55528894210053),(318,1013428677709635731),(319,69823768085951990318997557),(321,3099219652964123844614),(322,2751758353),(325,508963388110790697),(327,136904768659510),(328,4612122915423689973777),(329,563012081197359145),(334,1117018609252900881),(337,68010194893611052574179473),(338,132503030849576),(339,77380144857966262831407249),(341,132503030833192),(343,132503030603816),(344,348491185451052776250480853790731445338153),(345,213859239911468),(352,7010483408622471749767),(353,12282388532),(354,12550823988),(355,12013690932),(356,65289853135170858488602665),(358,63475652969716845613580435),(359,136904298946775),(360,1085494519158644788),(361,609122116668365379175644045332),(362,1040453574210543748),(367,7969952807730508202120),(369,101716839407668),(370,1076479072627450006),(371,103916265316404),(372,121510330744989),(373,846777896962129972),(374,1130506872912248884),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,563005485335617581),(380,51131451678741),(381,123708950937735),(382,4612064354884638908444),(383,65289004850700932552507538),(385,30239120072723),(386,828762947287392389),(389,391843407506776071),(392,855785096552431766),(393,224858516987950),(396,1108003718585311284),(398,1139511322648936488),(399,12416639028),(400,37782510923150869070675997),(401,12416639016),(402,842263300809064500),(404,12415565864),(405,846777896961876020),(406,1013428127953821748),(407,139102583955577),(409,16979533911),(410,77379554494590914934702240),(411,8191178622027387027601),(412,47834259185671),(413,9187505486534479478836),(414,4575346525265165926444),(415,43985162919943),(416,563012079385419817),(417,8523368657785120546951),(418,140754200223796),(420,53332153065504),(421,68725651185684),(422,972859992817410181),(423,75263602223833240040538244),(426,72845824331028636885983372),(427,14942313105852331556934),(428,4058747614811174461495),(429,68725651234869),(430,9187586560124268249128),(434,24741763350557),(437,18135842856279375626797062),(440,7969822192894410391698),(441,6494042131851214160008),(442,143617669058218433890434039812),(443,139100906020916),(444,27203708975711215706963988),(445,563005484933161020),(446,4169369527510876241969),(447,1107994922022248500),(449,103915594154037),(451,123709353992325),(453,136901949841586),(471,77682818935635853102784564),(475,69521204589672050697109687),(476,1013431976379170999),(479,846777897297674292),(480,72846340952475784269037701),(482,1121499673590530100),(484,16711901399),(487,9076626847211917049908),(491,508963389251969103),(492,508962289739964424),(493,30830929201459865328386116),(495,103915527053364),(496,563005484933161013),(497,2069013770123755899882143368839189),(498,972894631594852404),(501,122103463343139133314875396),(503,563000534983155748),(509,55528894382125),(510,10805313564),(511,224306412503116),(512,1139534415213011078),(513,118211795779636),(514,69521425955105634350530710),(517,53332018872397),(518,1013428675763691668),(522,8117526772416222101652),(523,9445872477611964604468),(525,77379554472072916932026528),(526,85771571437601),(527,37783064370525569439637545),(528,109408185655304),(529,1135039063399112893),(531,8744770122914773704864),(532,139104932864183),(533,14295408668),(534,71335072956957909446852756),(536,828760199582089268),(538,56630687965263),(543,139100905914420),(544,968375087236694163),(545,7637744768020833730696),(546,1022420481855488052),(547,1013427024684040328),(549,1022418281489924148),(551,8117540287058696765492),(552,72846562295392469364818062),(556,508960090381541455),(557,8486470664937018941480),(560,53330340814865),(561,563003284902903825),(564,564567156693471044645457993780),(566,1040450275608510599),(568,8080633258976881049740),(571,1026939476591665204),(574,7969822183546949959696),(581,534854480019374285745644036149),(582,14757823148216879308818),(584,8892375604548789968948),(588,1013430876733325364),(593,3394583760614954803237),(594,46734747541509),(596,14228693133),(597,118207835955252),(598,1139534415213010996),(599,1139528365683712054),(600,959367887646392372),(601,14295687220),(605,30225470027845586531950596),(606,8449581680390233628820),(608,120960709206068),(609,9076883578784258318534),(614,1121523864859607092),(615,427891448395448396),(616,414377898989232148),(618,999917878962077846),(619,7969961814928219332660),(620,8389402653),(621,80273543823400),(623,309519165997400627436425879556),(633,7969822190144624566324),(636,168796837484138685836220244414778101317638),(637,53330877685777),(638,954848892909838389),(639,30225470027841188217004036),(640,8449626689443103203413),(643,1135044007711178792),(645,16644735063),(646,72845455396146612939227281),(647,125906363392052),(652,309515841008791924677215092776),(654,6788964824610383765556),(660,153522096325138618491951267844),(662,76473819184913245789143092),(666,25389729855899471700000789),(667,846777895552704564),(668,828757999954927668),(669,9445872500154771898583),(670,2028456387321474250498254615838741),(671,74659729681894428019818548),(672,563012082338611285),(673,1139511871801630772),(677,139103322218702),(680,463901001746030614),(681,309511306171778702874396401693),(684,309513120224685469469543284740),(685,1139547611097391156),(686,7932924208294592167999),(687,1139511871331786804),(688,9799082121),(692,116558702321757),(706,118761685901447),(711,127008962437172),(712,74357239909522245437104278),(714,136904768675892),(715,1121513419298078772),(717,5111711973283449530799767854121013),(718,8892375604550803234868),(721,623994324093756107127457480757),(726,12819292332),(728,9224480048822248685746),(730,70126146885093315647807548),(731,901258131664140883093967306796),(732,4501460462632102674469),(733,534854477731978009061391564837),(734,62129185644621),(735,9076883578784056729640),(736,1013430327178862800),(737,8302025742195241394309),(738,255041945365559174463708250116),(739,68722228437009),(740,1139547610023633080),(741,2662677),(742,9335137995816192155860),(749,123709756710964),(751,8892344067253683232904),(752,972878685119086728),(753,34156250045217882449068076),(754,626470506440724837014913581108),(755,7932928714642998607924),(756,950360687451996212),(757,7969700587457328857233),(758,7969952807727420973108),(759,6788964824609578188829),(760,1071984270166769830),(761,117110270623796),(762,8117540287063797243956),(766,128108608659496),(767,65289816507427531120500789),(768,132506789404712),(771,132506789388328),(772,136904835899432),(773,136905372803112),(774,1080992019110461481),(775,29139809837073),(780,1031445275444158597),(783,1134992871695753236),(786,9445854480804768546868),(787,2535581007851886648681206317973548),(793,8892393618947298459688),(795,1040432131183337622),(796,8322211925),(798,1062977070576205924),(802,8302007711853611884596),(804,101165003055239),(807,1085493414814187560),(808,1112490274037334068),(809,828748653166469253),(810,1085494519158644776),(812,1153058408301764660),(814,136904298651784),(817,8412688192238989238404),(818,563009333559468085),(819,562980193548214313),(820,551274549500301464301828414129271426138116),(821,1013423728363749521),(822,15053106167432971141196),(827,7969952807728964575368),(828,8523364136588206456872),(829,609122116668293272103112933396),(831,968378385771675814),(835,8560320643241886785589),(845,215419098289421144135301373970),(849,9335174029560744943764),(850,64685390333463130842521653),(856,72846340956972236466946222),(859,20771479574223626224264158461368246276),(861,7859020123015071555636),(863,76171514222287810662760632),(864,9445854497302543892696),(866,1121522215591247912),(867,8302007711854417215540),(868,15089999627539622133777),(870,1153058409375531048),(871,65289927318517803316854932),(872,64382863906313925882445969),(874,136904567349288),(875,972885833689596037),(877,3959857172),(879,508962289739964421),(881,387322213545615364),(885,7932928701997406888071),(886,47834460495901),(889,1085497268072390852),(904,563005485268770876),(906,563009333559205917),(907,218254266122244),(909,8892253978219175354504),(910,222652312633348),(911,10773348923201055662101),(912,224851335888900),(914,56628540153873),(915,562996687229386781),(916,860256255888236585),(917,6510313489),(918,141303956250748),(919,232759024621528839717965176836),(920,118211795853364),(921,7969961814378463428648),(923,391858250309730311),(925,1153060608666992819),(926,563017579560869933),(927,16643711061),(928,16980295892),(930,9076816018191838232699),(931,463924643528065103),(932,8191174121176740053134),(933,1139537163924217958),(935,68723168157732),(936,3252517),(937,1153058410315055156),(940,16644751445),(941,1139543212379906212),(942,51133398310982),(943,29319845731935571212353568),(944,222855504344242878904793227270),(945,427891448395432004),(946,1819488887765344273),(947,463909248687333417),(949,213861052039244),(950,222105241501740),(951,224854020571180),(953,119687788433222472697184272),(954,101166076813364),(955,216060075294796),(956,9799016488),(957,1787975784867209222),(958,968374537145335848),(959,1026937271662379068),(960,50583239294995),(961,549710667369788644338594611334),(963,3252549),(966,1108003718115483700),(967,222657145061452),(968,79173226733669),(969,217709342736460),(970,53332153114692),(971,30527517006295259758608388),(972,132503634845736),(976,534854476883373738474619723829),(977,68727060734029),(978,7969822190144960217128),(980,1040457422299242536),(981,8560320698774942154901),(983,77379554463064067939762333),(984,37783101318059662709833774),(986,2292164854299133481697757454548998),(988,85767611654165),(990,623994323872435739228702670888),(991,567041827846159126976353247292),(993,463909248217456662),(994,1031442526463107124),(998,454900949786730537),(999,15101255878),(1001,138548934582325),(1003,18135842865289324667412485),(1004,136901949841555),(1005,29140279623709),(1006,846777893941313576),(1007,7969952787936882098216),(1008,9187451444438664134793),(1010,7969822190145430011944),(1013,463918594066292758),(1016,609139345632466079587206856744),(1019,1107986675685023796),(1020,8117346605888185802900),(1022,954848891298914397),(1023,846779546632224820),(1031,14027382852),(1032,8117490733720443977873),(1033,574473397053855650222317936692),(1034,972895726945312901),(1035,414377898183827461),(1036,227806659226714259109542436882),(1038,567044850418962585529831628948),(1041,140754200305847),(1042,1121512867863625780),(1046,563009333156831302),(1047,32989040255012),(1048,33853944789819433645621292),(1059,136903760986196),(1090,56631157776466),(1091,463924093772251215),(1095,563009333223923780),(1099,56631157776406),(1100,563005485268770869),(1103,508960090381574231),(1105,67625804152854),(1106,633901773859764859622353707156),(1108,6789108966739917545608),(1110,508962287793840169),(1111,1237124),(1112,1013428675763421320),(1116,936835043887792261),(1117,1013428673481703560),(1119,135255031472338),(1123,828748653166493832),(1124,999885439275024526),(1125,1085498917339742412),(1127,1085487370991141009),(1128,9187437916043837882516),(1130,16712130646),(1132,132505782591633),(1134,9999908916),(1136,3320765255823988736044),(1140,8892267488468502978696),(1141,72845455256526777952116878),(1144,1040455223410811063),(1146,15053007084392475664460),(1148,136901614297140),(1150,3320765255824324354092),(1151,309519165997544756919293919287),(1153,15436669071),(1155,16711622696),(1156,950360688727212182),(1159,1085491219885859020),(1160,8043753310768959438996),(1161,86321663099012),(1163,12282159236),(1166,563012082607030332),(1167,32989040254996),(1169,14295408774),(1171,136901613240372),(1172,10537312390),(1173,454896551270432809),(1174,7969822190145429897349),(1176,4543789646985258791548578461524104),(1177,1139540462795194525),(1180,4132570621552836050990),(1181,13221101638),(1182,4095636594410358423596),(1185,14228070487),(1188,75324130598982),(1191,139102919516317),(1192,9731907624),(1193,34088551882790),(1195,463926291520200745),(1196,8191174119527472611470),(1197,14363033721),(1198,563012082607071317),(1201,26391030841351),(1207,62128917282848),(1208,113260906021007),(1210,62125158744072),(1211,972878685320413316),(1212,68727664943149),(1213,1108005919353659542),(1215,55531511914578),(1217,1035945576267456614),(1223,1035953264325468201),(1225,6510329873),(1231,62128917102660),(1235,68725651431484),(1236,563000536661000252),(1237,55531042111558),(1238,141303955292272),(1239,1085497268072390820),(1241,7969822190144825131024),(1242,508962286787174438),(1245,508960089911328797),(1249,53332622876701),(1250,122602056810528),(1252,30240126844950),(1254,68725987065885),(1256,508963386433019940),(1257,8560320698775009263749),(1260,122060220833975),(1263,563000534983155732),(1269,117110270566547),(1270,68726725247005),(1271,16711622708),(1272,68010194893611054185111712),(1274,594278926303732229409510375560),(1275,83018967040070),(1282,139100905775156),(1284,1121531562716569652),(1286,563012082338103325),(1287,62129655119889),(1290,125350500278354),(1291,125350500294741),(1295,1121515066753286280),(1301,1121515066753286292),(1318,972878685790273671),(1323,563017031214735420),(1325,972878685320429701),(1326,990910679573217413),(1329,62126970707985),(1330,14942101406429315481606),(1335,1035945576267300947),(1336,56630687973398),(1344,131951059410985),(1345,60480052453414),(1351,77681785940487371027021960),(1355,56631627538470),(1359,860244157368016937),(1362,9445872500154771898528),(1370,68727060865041),(1372,15301517381),(1379,563012082606710825),(1380,7047444454062500708488),(1383,3136320334185749331972),(1384,62128917086216),(1388,31131795439656287464644612),(1389,68725181423645),(1392,1139540462862303411),(1395,441397847418920998),(1397,47832917008403),(1399,53332421550148),(1400,47833319546887),(1408,463924642386993193),(1415,563012082607079492),(1420,14429642884),(1422,139103053717710),(1424,141304224686176),(1428,8389361723),(1429,56631425687559),(1430,56631426277455),(1435,62568921720526574835605640),(1436,62127776047141),(1438,125358352932996),(1446,3726679202636424126496),(1450,33853944789827131569438764),(1451,68725584339004),(1454,30240126902292),(1455,283758665985802284),(1457,1139540462862303419),(1458,8412688192243149996164),(1466,563012082606932016),(1473,463901001410486308),(1474,138555311235258),(1480,53331616104480),(1481,68726255534157),(1482,1031444175731146949),(1483,463924644199129120),(1484,56628540227631),(1490,140754200223928),(1492,252556090025577527100190015492),(1494,9335174032859279851704),(1502,563012082607030325),(1504,62128917299232),(1506,80274080735364),(1508,9335174032860353593528),(1513,118759605018759),(1517,972878685320413319),(1518,972895729361354900),(1527,136901480038575),(1530,3099179116718851145732),(1531,56631157776469),(1535,9076770979996407218326),(1546,563003285842878496),(1547,563012082338471968),(1548,68725651120160),(1549,52232909922324),(1550,9224480049372071608498),(1551,1108007568621101266),(1552,9335043388883103547537),(1555,62128917282845),(1560,508960087763918877),(1561,29140413816852),(1562,46732801359901),(1563,46732935602205),(1569,66498889919009148548333701),(1570,9076770979996205965462),(1571,1121518367436087446),(1576,972894631594926228),(1578,68723637919776),(1579,34087612186641),(1585,1121518367436087431),(1587,9335137996365948010660),(1588,53331481591837),(1590,567041827846159105529970335794),(1592,30240126771220),(1594,1139529467276443805),(1595,139102651064477),(1596,454896551404675113),(1597,1130525566757953671),(1601,32988570296337),(1607,9445872495206566863053),(1611,9076798003793396162695),(1614,68726725247029),(1615,68723033915428),(1619,72845344589573134576918664),(1621,81917643251765),(1624,53330475188253),(1625,105009870503965),(1629,136904768684215),(1632,8302007711854417330324),(1635,56631157809239),(1640,140754200207543),(1648,972885833756622981),(1649,136904768659639),(1655,1769967985911013454),(1661,255032272667680624427061526532),(1673,1842018980395655174),(1675,981889732597473426),(1679,563017029805056045),(1684,16617114660564635238629881849370001412),(1686,563000534513369133),(1688,56630687997974),(1692,68723637747741),(1694,1139547610023649464),(1699,62129789739056),(1718,9445746396616225054880),(1727,55531511930965),(1729,463901001544704022),(1741,60480052568151),(1742,66498779058364432614293574),(1747,432397797070323788),(1757,9335178530961348853917),(1762,999917878961578119),(1763,1040455223477985427),(1764,8302034716959037333646),(1765,123709689569425),(1766,1022438075987951764),(1768,9335174030110970544343),(1770,1121528263174127700),(1772,30829305680793252013326340),(1779,247606143699950350403966746630),(1783,53332153065540),(1784,999917878961954963),(1789,116010960257179),(1790,8191327264454791561351),(1795,1918587497101152796676),(1796,1783478785128718412),(1803,9076870068535266394247),(1807,463901001410486280),(1809,56630687957060),(1810,116561924366485),(1823,67627347927127),(1828,224854221955118),(1830,123709488275639),(1832,122602056810576),(1833,463922444504588329),(1841,60480052510807),(1842,62128917299292),(1843,50583374045252),(1844,56631157776435),(1845,463926292795285545),(1853,563003286044237904),(1854,68723436593188),(1855,34088820334630),(1856,8302025743299115614368),(1860,55528357437448),(1865,62129655382057),(1867,68726724976693),(1869,563012082741321813),(1876,8449599696438547423365),(1877,972863841108107399),(1884,53332488618013),(1886,240189082819664412155060797484),(1889,56630687752199),(1895,68725986803741),(1896,53330475032593),(1923,454892702174257172),(1933,26391030702085),(1937,29140078370836),(1946,243207025671061508),(1948,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c099870b0d81 0x21b444086d509d2 0x21fc5de88748267 0x241c5d688830daa) (w 0x2409984e90d4e 0x42c62241339102 0x39443a441eb801e 0x18c03f819913ea)) (q (w 0x20340df89290b0a 0x1cac3fa81991d72 0x13a435382f5020e 0x6c20fac4650016) (w 0x211440687f5033e 0x11940fa8eb90e56 0x66c20241b190da 0x1f3a0fac1070ae6))) (q (q (w 0x1012107c19b0836 0x41c2b9819b153e 0x4cc274800b02ce 0x2b44ec42179102) (w 0xd8c0c48218848f 0x55c2ff81488493 0x2b1c43a82470492 0x43419384291106)) (q (w 0x4042748217108a 0x220409981b1059e 0x2c02099c87f0012 0x26d443a41578b52) (w 0x18bc0dc41b183c2 0xeda0dcc2350556 0x85e1938a1f02f2 0x1a9c483860b0d85)))) (q (q (q (w 0x254158423589d2 0x12d437e84250706 0x2c743188c8f0256 0x38400586ff1792) (w 0x31c4405409598a2 0x85c3e989df1086 0x314405d80e1012a 0x1f846228903080e)) (q (w 0x2c2478c4717fe 0x41c11a84e90d4e 0x8b40df40958792 0x18144c78854837f) (w 0x85e04a82350016 0x2ec3dc81bf0fe9 0xd8c4ef872b15b6 0x85c6e8888310aa))) (q (q (w 0x41c27486a70016 0x1c141074095812a 0x6fe43683c909d2 0x244408133012a) (w 0x2562d781188013 0x399a08cc779026d 0x95c11441338322 0x1ab430081f7062e)) (q (w 0x27ac08c41918646 0x38419181050326 0x29e05380b4842f 0x159c74982930c4d) (w 0xd8c14d84650aca 0x31543b283a8816b 0xd841bd878f06c6 0x8a62b385650a56))))) (q (q (q (q (w 0x248c3bc8a4d0445 0x15409c40d581aa 0x103409082de80ab 0x8d627683230336) (w 0x17aa123ccab0275 0x68436b891704fa 0x926070815509da 0x21b40cc807d0fe9)) (q (w 0x95e406836110fe 0x203443f8a0d1105 0xa7c06a89b284db 0x30c448387db050e) (w 0x21fc3a0801109de 0x218c0438881101a 0x9b4406818d0012 0x95c436880d031a))) (q (q (w 0x3566688854810f 0x19da12bc00910c5 0x6644a8890709de 0x11fa136c8550fea) (w 0x169c6b68c8f1b96 0x1724351812b154a 0x1d0438084f10a8e 0x4ae00488811106)) (q (w 0xd84136829f1905 0x1bb442a427b8936 0xadc2a9427b84f6 0x4ac13d884506c2) (w 0x2443180871102 0x248c02382d28257 0x103432e81050176 0x13ac3548361064e)))) (q (q (q (w 0x2443186ed10aa 0x21fc043812b1102 0x1de42f04087901a 0x10ac48384ef0262) (w 0x9b2095c55502a6 0x18e409585631326 0x21b4440808710c6 0x3f43f2412b8012)) (q (w 0x38427781318326 0x2204043812b0a0e 0x9ee0c98a2a8257 0x13bc63a8619069d) (w 0x22042158173108a 0x15440b9c55502a6 0x1c7479183ea8503 0x351c02e864317ea))) (q (q (w 0xa6c07b8e1f01ea 0x5f41408173051b 0x218c31c808702a6 0x5ce004886d0256) (w 0x3842a8827b1085 0xa06005887909de 0x3cc14688d11085 0x21e431c81530502)) (q (w 0x21b40b980e10016 0x220443180870256 0x18e442a412b8012 0x4ac42a417390c6) (w 0x4ae00488630c72 0x1832140c9070261 0x2c65d834f0c32 0x26b4452429581c2)))))) (q (q (q (q (q (w 0x213c2aa8dd501c2 0x18e4043812b10fa 0x4ae004888110c6 0x215444180e10d45) (w 0x2443186390256 0xa02095c0871102 0x54c005806509de 0xa5e1e882708503)) (q (w 0x327214fc61d1939 0x2202154c6170b02 0x305c14b42ab89de 0xa7c138429788ca) (w 0xf4423282970b02 0xae4240868c852f 0x144c1be84b50d96 0x2c3c48e83a90756))) (q (q (w 0xaa41b18c170b56 0x159c2b2849b052e 0x54c2158130853f 0xa04155829e8263) (w 0x24431886d1102 0x11f2140c12b010e 0x1f407089070ef2 0x399428980d902a6)) (q (w 0x4ac043888106c6 0x1f6155828110da 0x360a098c9070261 0x3a4a140c2b7051a) (w 0xf4423282710c3a 0x2d441e428d958e 0x23fa05ac00b04f6 0x20f405b8e93071e)))) (q (q (q (w 0x264c73d87ed02d2 0x12f4203842f016a 0x19443780b908ca 0x19656381530016) (w 0xa540078eab0fc5 0x144c06c84b70c32 0x65414689931cca 0x38456381530502)) (q (w 0x4ac43182ab00ca 0x24436807d1102 0x19643f80870936 0x21c4408907030d) (w 0x1fe40e8407d80ca 0x2e546b686b90ba2 0x12dc34e80b91d52 0x21ba05ac4eb0a92))) (q (q (w 0x61c2d180b50362 0x1b6407081a102aa 0x3660058ac70a92 0x61c0ca85a30169) (w 0x152407081a102aa 0x1b6403e8ac701b2 0x21c03288810256 0x20fc735887081b3)) (q (w 0x61c2d18327016a 0x1f407081a102aa 0x1942a4812b0db2 0x22040058877010e) (w 0x19600480d910ba 0x1f6433820d1099 0x1f443786090d0d 0x194440800b109a))))) (q (q (q (q (w 0x24431886d0256 0x1e141eb876a80fb 0x399473d852703ca 0x2d623283d1052e) (w 0x1cc689833f14e1 0xeb42b2856707fe 0x120c2918e67110a 0x4ac1e88465016a)) (q (w 0x1f4004886310da 0x1944ae885480e7 0x1ce43680730256 0x1e541d68e090a81) (w 0x242203ec3390ef6 0x1f6408783970406 0xc140828649001e 0x1fb403e883d064e))) (q (q (w 0x29bc1a584610176 0x1b640438093109a 0x24431836300ca 0x1f609588810016) (w 0x25d2049c06510a9 0x15940998039007e 0x22144438a710182 0x24c24185230696)) (q (w 0x1f4095800910c6 0x16da01fc86d00e6 0x344c3e488991a5a 0xd8c24182b704b6) (w 0xfe01f887e80e7 0x6a45aa856717ed 0xfbc205866516ae 0x1f66bf83630906)))) (q (q (q (w 0x68448389f70fc9 0x59c1e8848309e2 0x21c01f82570126 0x199c0ff40939102) (w 0x120c2a884a501ea 0x218c0be885506c6 0x4ac03280930012 0x34439482fe80cb)) (q (w 0x68413d8105064e 0x2204032884509e2 0x4ac049803f010e 0x2b64495403f90fe) (w 0x13bc36640659d12 0x21e440803f0c16 0x24e01f872d1101 0x273430a82290c79))) (q (q (w 0x63c40686910e2a 0x13bc48381310246 0x182c422801104da 0x21c0498881007e) (w 0x182c671800910c6 0x21e42a8881007e 0x18ac2e886910d79 0x211473588750c0a)) (q (w 0x195c4d6888301aa 0x21ec0048863007e 0x215427780110016 0x29940dd40939102) (w 0x254c1c8866706d6 0x9c205ac1e106c6 0x2d403c40c18afe 0xadc6c180f501ee))))))) (q (q (q (q (q (q (w 0x218c440800b10f6 0x21c04983630012 0x18141648874816b 0x24c1b180b5051e) (w 0x2204043885509de 0x4bc47e4087807e 0x198c00740938602 0x15942b381aa816b)) (q (w 0x2204120803e81ab 0x21e42a808710da 0x2c43d80730695 0x148c01f86571102) (w 0x21c00488630c72 0x245c2d6831480e7 0x175c2e781c70d3e 0x26a464e83ab0c2a))) (q (q (w 0x6e431c83630a46 0x182c24d89070016 0x218c42286a9007e 0x220403980870012) (w 0x18e41b1871110ea 0x1ce043800910c6 0x1cc01f865700f9 0x21c31c852302fa)) (q (w 0x21b2039c00910c6 0xfc44080730196 0x129419c85c480fb 0x218c043807d0906) (w 0x2112004c17d0012 0xfc38280091046 0x26440807310da 0xf43da86e31391)))) (q (q (q (w 0xf605e8ad1133e 0xfe004801b10a9 0x369a039c74b10f1 0x145c44f407d8912) (w 0x3660108882810f 0x132a07bc4bf12b6 0xfb479a84c900fa 0x117c133821312c6)) (q (w 0xd040628b5f08ae 0x1f614d8f1b0436 0x218a087c0570841 0x2442a886d0036) (w 0x47e08f84068037 0x16fc174823b029e 0x1aac05885af0caa 0x4ae23a890e8247))) (q (q (w 0x1562097c4af1085 0x8c434086830e8e 0x3d469682610366 0xadc7618b5d105e) (w 0x1dca07ac36d07a2 0xe8c03c87170316 0x33ec0bd8aeb18aa 0x2e64020874f0032)) (q (w 0x2400382b71d86 0x8c4060407986c6 0xf4444b8a71134e 0x39a2098c009000e) (w 0x277c16e81338182 0x53e004800707a2 0xa0c6f3813307dd 0x284004800707a2))))) (q (q (q (q (w 0xfc20b3c131029e 0x5a622e85271e72 0xadc07a88a304c1 0x20b447a40f587a2) (w 0x24003883103ca 0x5f63b7878b07a2 0x2d543e3843506ad 0x3a5c118875d045e)) (q (w 0xf44004800706b6 0x1b943238e3e832b 0x1dbc1fc82310fa2 0x5f61e8819502fa) (w 0x2a5c49583b515b1 0x247a0bec17d12ae 0x3a0cac82f0e3e 0x149c3364117822e))) (q (q (w 0x6c639e8d1e8353 0x144c0d386150859 0x6ce1ad8e7d1d2e 0x185c0e680bb03f5) (w 0x68413f41b986c6 0x371c3bc8138838f 0x74627381070336 0x83a0e3c1c71019)) (q (w 0x2ec0e841e58a76 0x1ac49641d18082 0x7fe19187e5122e 0x139c247846d0801) (w 0x215461b81c68407 0x21140e888830406 0x21b4431887b0302 0x71e27685c08303)))) (q (q (q (w 0x4407f8779044d 0x180419181f70322 0xea07fc87f108a 0x642dd8dd907a6) (w 0x28c41780bb000a 0xfec1b180410112 0xadc276887501ee 0x21b4003885501fe)) (q (w 0xea07fc0090302 0x642dd8dd90086 0x6e441d403b800a 0x10e00484bf025e) (w 0x24003823510a9 0xd8c3d088748323 0x24003885509da 0x187a0dcc18110da))) (q (q (w 0x220a0e8c0bb01c2 0x3fc0c880430372 0x1c42a802109da 0x10e004818110da) (w 0x12dc09c84930ef1 0x2ec289819b115e 0x25430a81fb0dce 0x1c07b801106c6)) (q (w 0x21b400484ed0f52 0x4fa021c1810086 0x215207bc13b0242 0x60400480070086) (w 0x21b411a89828087 0x240c084bf0086 0x260c11a883c81ff 0x10c0c084bf10da)))))) (q (q (q (q (q (w 0xfec01d41218012 0x20bc48f80a30112 0x21bc09082b703a2 0x21b44c184ed0e96) (w 0x12fc021807306c6 0x34a201dc0090302 0x144c365818b1832 0x9f425b848b100a)) (q (w 0x1de43f6809f0926 0x66c457813900da 0x31b400c80bb0786 0xadc3a780890082) (w 0xec2d980ff107a 0x13b403986b306c6 0x12fc00480431306 0x4f201dc18110da))) (q (q (w 0x10e191810d0cf2 0x10a044c19900d9 0x218c27183431246 0x32cc4064043908a) (w 0x41410b83110fa6 0x7dc19180090042 0x10c2ec803b108a 0x28e0da803a8087)) (q (w 0x126c2ec80211106 0x218a07fc0430012 0xef411e863b0246 0xbf42e9809509fe) (w 0x1040d38019101a 0x126c36c874f09b2 0x10c2ec803b01fe 0x4862fe85af0b66)))) (q (q (q (w 0x119459c803d07c5 0x174c3ad83ab10fe 0xb6c16e81a70032 0x16bc2ec803b056e) (w 0x31dc43141238bfa 0x48c09fc361101a 0x48444180430936 0x146401d412181fe)) (q (w 0xcf424685b88247 0xec15b8bc1007a 0x1aac60f403d8032 0x218c2b184e3091e) (w 0x1dc401e82a11326 0x98c1c782b30466 0x7e40c687db1962 0x48c16d82dd000a))) (q (q (w 0x10c01d82b707f6 0x220c09f85d90936 0x48443a83fb0246 0xadc24d85d901fe) (w 0xa0c16e40058086 0x64397403d85b6 0x10e15b82dd05b6 0x27424186871429)) (q (w 0xec43186d910aa 0x1dfa07fc0050bb2 0x3fc1b185fd013a 0x142ec803b0db2) (w 0x14009800502e6 0x1600485d90076 0x1dbc3c781a907c1 0xe3c0dd85670aca))))) (q (q (q (q (w 0xfec1b182fd0086 0xc8415b8b990486 0x652051c49b0146 0x392441783a9047e) (w 0x35470483ff0ea2 0x2e64232858308ba 0x3fe2b28567056e 0x104406085ab09f1)) (q (w 0x3fc0a283f10e56 0xadc5cc8ec30ace 0x117449c40c187a2 0x12240a2843508ca) (w 0x3044428e631326 0x1405180731732 0x28e00482b70936 0x1adc0bd82f90a79))) (q (q (w 0x3b0c03c8cfb0f42 0xadc5cc849b01ea 0x1d3c020801906c6 0x8444184ed0076) (w 0x218c051886d0012 0x136410b880480f3 0xee002883d0076 0x225c4518a5701a9)) (q (w 0xae40f440a387a2 0x9ac0518b2b007a 0xbdc6cd8a971726 0x13641b1849b0b56) (w 0x1bc2e580cc8147 0x605080010072 0x59c01e81330361 0x4c40b4814f0002)))) (q (q (q (w 0xd8c24d80a307a2 0x603c803b09b2 0x443682351089 0x364004400180f2) (w 0x244a188630002 0x264c3fa400190c6 0x64c02a806d0ac6 0x203429a838d020e)) (q (w 0x20bc24d86b309b2 0x138c067891f0176 0x240008845091e 0x8fc334876c8073) (w 0x32c405e83a9071e 0x220c63b880d031a 0x21ec15b8b990072 0x33c417891f0032))) (q (q (w 0x2114002848f09c6 0x66c36740198002 0x6443687cf020e 0x138c067891f0176) (w 0x660008845091e 0xf2c229893b01f5 0x151c3e7819b1d02 0x6400980008073)) (q (w 0x26ac001403b8012 0x167c2298051071a 0x1f3c2b983cb13e2 0x20345cc854f0342) (w 0x21b461b82b709ce 0x1442a88451106 0x12fc01d81810032 0xe3402a40038002)))))))) (q (q (q (q (q (q (q (w 0x68405481070ae6 0x104273880d0176 0x2154422886d186e 0x12fc00c803b0006) (w 0x5e44ec40038002 0x4c27180f708b6 0x4341918009000a 0x19ea002c0010006)) (q (w 0x1ccc09e81890176 0xc08686af0646 0x6840ff40138002 0x4002886d09ce) (w 0x138c00940058006 0xb2c61a877910aa 0xd840008003056a 0x1fd427380608027))) (q (q (w 0xe94658818b10da 0xd840098315071a 0x1abc1918005101a 0x60008003021a) (w 0x2ec3fa81070111 0x123c067891f08c2 0x12fc35988450036 0xfa001c0090002)) (q (w 0xe436800309c6 0x31144f5800d001d 0x1abc4bd848f008a 0x21542b480c6800b) (w 0x21542b484d08027 0x4e4002801a8033 0xc25f810d0326 0x123c6228910800b)))) (q (q (q (w 0xd84009810d0d5e 0x25ec4368005101a 0xe00186af021a 0xdaa002c0e1007d) (w 0xdc1d283a904c6 0xd8405d80011246 0x20340c683610032 0x21b400180bb000a)) (q (w 0xc271801a8007 0x81c5ee4003897e 0x139c00480010d66 0xa12002c0030342) (w 0x153c3f988530946 0xd441b18c430a26 0x1c1a009c1a10002 0x16842cf840708ea))) (q (q (w 0x139c00486b313e2 0xe8a00cc5730f9e 0x84c00981d70aba 0x3c2f587f50532) (w 0x1246f886a10902 0x1f3c7268573117e 0x1abc086813900ae 0x6842738001000a)) (q (w 0x36ec00c40058006 0x5fc2a6842702c6 0xcc0268c7b080e 0x70408587cf0ae6) (w 0x1406880dd001e 0x1600184e70342 0x22a009c60f0001 0x32468b88f10c6e))))) (q (q (q (q (w 0x4e46fe85610f06 0x2446f8819b0002 0x1a8427381070d5e 0x25c200cc5730772) (w 0x345c0c2867f0892 0x211200dcdf10f06 0x243598207048e 0x2b6c44140338002)) (q (w 0x372c01480830a96 0x3c400d80230546 0x24442a86a109fa 0x39346f883b90032) (w 0x20341b080330d5e 0x1f3c083819b0ae6 0xe00184e7000a 0x4ec52d8dc51225))) (q (q (w 0x41c27385731162 0x661978882800b 0x3a00dc0090006 0x7e404f85610286) (w 0x69c32484d9101a 0x31e441787e710b2 0x1a941b1804108c2 0x4333849b0006)) (q (w 0x103c20983f68047 0x6a4049820b193a 0xa0c3b785671392 0x13641c8838f0086) (w 0x2dc1b18041193e 0x415b830b0cce 0x1acc103849b0046 0x8e004801b0002)))) (q (q (q (w 0xaec1da873717e9 0x24ac3e682e10d16 0x2112014c001035e 0xf0c4bb40238046) (w 0x42442c8c6d0336 0x400186a506c6 0x200a019c2b709da 0x3c01381550f7e)) (q (w 0x2f41fe8bdb0282 0x20bc0d3869b013e 0x7440848391071e 0x405b83630082) (w 0xcc43684ed0db2 0x6c00086b3040e 0xce011886d0012 0x1b40a08069115d))) (q (q (w 0x1f8c0d28bd31246 0xcc0c387fb0026 0x81c011886d09da 0x8e00480010d66) (w 0x218a019ceab001d 0x8c4a180378006 0xac11d40238012 0x20c23988eb0b5a)) (q (w 0x47436884068057 0x16b4160800e8077 0x52c238807500e2 0x373440e403d93d6) (w 0xf42bd8b95066e 0x11843fa403d85d2 0x4436801b06c6 0x23a445c8bc4807f)))))) (q (q (q (q (q (w 0xf4239802b0106 0x384001810513d6 0xfc011887f033e 0xac01488748057) (w 0xdc00d8363000e 0xa2015c80d0012 0xd8c0048037000e 0xeac57882688053)) (q (w 0x2ca40d987d70b02 0x351c062826f0db6 0xbd400380e108ca 0x86c1a0829b0046) (w 0xdc436802b0432 0x6c1b180010012 0x6c0148875101a 0x5f426187ec8053))) (q (q (w 0xe8c14c82891502 0x11c11e831b071a 0x1a84223859b0092 0x245c00782490d26) (w 0x2e41e18b95096e 0x6840aa854904fa 0x84000802301c2 0x6c1b18009006e)) (q (w 0x21d4406802909da 0x6c00084ed0212 0x914223402b8052 0x245c00786930d42) (w 0x13b41e1827d096e 0x21d42a4815501c2 0xa427681090046 0x6c015821b071a)))) (q (q (q (w 0x2bc2014c80d0002 0xae4390892b0776 0x23843c380c3017a 0xa241ff879306f2) (w 0x1f6c63483650692 0x1c1048361031a 0xdc43680290002 0x26bc43d402b8012)) (q (w 0x1a740f3403d90ea 0x2e542a2862d096a 0xfe2768001080e 0x30741f983d100e5) (w 0xb2c18484b90756 0x15846e4840d1bf6 0x248c1ca8b8500ae 0x6742ba85df0106))) (q (q (w 0xc01f82fb0cd6 0x71c011810502a6 0x4c3f9847b09da 0x2401b80210052) (w 0x1945d440038056 0x4e43cb873700ae 0x2ec05e868b0572 0x6bc13c8f071256)) (q (w 0x694082800310e6 0xbd400983610fe6 0xa401080010046 0x2401b802b09da) (w 0xdc004802110fa 0xa240be803c8007 0x16b41d1823d0c5e 0x1c0088023071a))))) (q (q (q (q (w 0xac27682c910ea 0x24000803706de 0x19aa020c0290006 0x71c01f8041020a) (w 0x8c3fa887508f6 0xac27682c90026 0xa4001800106de 0xd6c03e400390fe)) (q (w 0x15f401182f513be 0xdc000836f0056 0x4e01480030036 0x99c3c989630e2d) (w 0x3145af82bb08ae 0x56c0d686db1866 0x4c28f853302ba 0xbd410d829b0432))) (q (q (w 0xdbc00183410046 0x215400080290036 0x60048037000e 0xbc437882a7087d) (w 0x114c23386950fea 0x6342c68c4505ca 0x126c40680111632 0x31dc24784e301ce)) (q (w 0x220c2608b1d0a26 0x14344ac40038002 0x18ac00140098106 0xe00088830f8a) (w 0xca43ef865103d5 0x123c27180e7038a 0x21b2009c0010f8a 0x444184ad0006)))) (q (q (q (w 0xf740e4800e8007 0x21fa00dc6ab08da 0x220c63b880d184e 0x21b400084c10a26) (w 0x444184ad0006 0x8e000855a8007 0x1b12001c0030031 0x13bc32c40198002)) (q (w 0xbca014c0010dfe 0x196400885e9075e 0x126c44084ef13de 0x220c001800101ce) (w 0x413b835c8007 0x3c2818c968057 0x1f143288775080e 0xca400984e30982))) (q (q (w 0x1cc400081c501ce 0x16741c440138002 0xde00086070c9e 0x19c111804f0279) (w 0xe241e1824d001e 0x61c3ba83e5058a 0x13b417985e905de 0xc36c80e70652)) (q (w 0x174201fc001038a 0x6c5ca4041888a 0x123c236800f015e 0x43e2840309c6) (w 0x10e00086ba8037 0x385a022c80f0be1 0x3aa424c844f0d26 0x42d784ed0a92))))))) (q (q (q (q (q (q (w 0x15d42b7811e809b 0x25421185d280a3 0x71400186d90bfa 0xdc43f40558002) (w 0xbcc36c84b1058a 0xca407381c50896 0x94a030c0010006 0x5140b483f500b6)) (q (w 0x11941e883d71c46 0x16cc030808710f6 0x21b41a888630936 0xdc02a8013007e) (w 0xc36c84b1058a 0x39c0e2844b05e6 0x1fd2009c0010652 0x138c3e280d70066))) (q (q (w 0xce431800101ce 0xa141b380170975 0x3b4423084fb0532 0x16cc26c880d0066) (w 0x218a01bc0010006 0xfe000880d065a 0x218c3fa81070011 0xfc0a9819b0aea)) (q (w 0x176c203846f05ea 0x6c43140098002 0x24392801b90f6 0xdc43684ed043e) (w 0x39fa01bc00101ce 0x387c00a84df0976 0xa6c0f089d10516 0xcc406403f8002)))) (q (q (q (w 0xc23281d5053a 0xdd2019c03710fe 0xaf415f897903ba 0x66c00f86850d12) (w 0xa6c4e88e1f002a 0x21b4276801b10fe 0xc07380370066 0xc4c0b440158002)) (q (w 0x191c3e587d10eee 0x159c2b287670722 0x78472983d11506 0x19f40fe80448037) (w 0xeac021864d001e 0x174c45780990476 0x1c243fa89d3064a 0xc36c849b0022))) (q (q (w 0x17e416885af01ce 0x21ec148880d0002 0x542be84d90036 0x29a00dc6570006) (w 0x1e4c3c7805d0376 0x367200fcdef15a2 0x159c22c83cd0a26 0x187400f801704a6)) (q (w 0x119404382931d26 0x126c2d9887f0536 0x4c00a801b01ce 0x1fd200bc0010006) (w 0x1f0c1c680f30cd6 0x6e39283d10ece 0x167c406851313d9 0x192c0cd8615009a))))) (q (q (q (q (w 0x21ec01e85f900a2 0xc24d85b30022 0x13b410f840708de 0x6c00085db01ce) (w 0x39c276821f080e 0x1fd200dc0010bb6 0xa740cd833503c6 0xc36c887f0e0e)) (q (w 0x39c276821f0bb6 0x5c436801b0002 0x1632009c013002a 0xd6432387cb19de) (w 0x211200ac3d1182a 0x425940138026 0x2c02009c013002f 0x42ca401b8796))) (q (q (w 0x43858752803f 0xde302801e8067 0x1a9c00186d90065 0x3a019c013006e) (w 0xb3c0568c630222 0x218c07286a70066 0xce009849b108e 0x17d200cc0190025)) (q (w 0x133201bc0010a92 0x4c24d86050022 0x8043f7403d8002 0x27bc09e89490002) (w 0x439283d101ce 0x4c01987eb01e6 0x1fd200cc03d0032 0x21fc406807b0402)))) (q (q (q (w 0xc07389ef030e 0x6443680010026 0x4c005887b007a 0x1c2a00cc01309de) (w 0x196400186d90afa 0x401e801309de 0x50407588ae8007 0xc436819b0276)) (q (w 0x6449380e709de 0xca2001c0010026 0x34c00740138002 0xddc01882a5044a) (w 0x18cc222844b087e 0x181c0e2862b18ce 0x271426e40198002 0xb1417787ab0d3a))) (q (q (w 0x14c1578799083a 0x1ff4033810b0456 0x181c0e2853f0fe2 0xc600080030c9e) (w 0xce007806b0409 0x1dd429f87f10062 0x430381c50006 0x218c00980191106)) (q (w 0x10fc3ff823a8033 0x8ac113841703e2 0x10fa018c00100ce 0x1ac3ee822703e6) (w 0x1dd4018800f0066 0x15a461340318002 0x150c001887f101a 0x6400981c51106)))))) (q (q (q (q (q (w 0x2fc406403d8002 0x116422887b10fe 0x39943d886811659 0x140459486e50dce) (w 0x215404e887b10fe 0x112c179825f06a2 0x1b6400180df0a72 0x11442a404d8002)) (q (w 0x1b643de8003009a 0x4c0e28003007a 0x56200cc0010032 0x11cc2c384070ac6) (w 0x3c03f809b08a6 0x45404c871b006a 0x35c0c987f5064a 0x203439580df020e))) (q (q (w 0x387c5c18057034e 0x215405285230afa 0x400186571106 0xd644184d910f6) (w 0x101c17187450dc1 0x1bcc0a685d30c2a 0x2034395822d022a 0x2c42fc8855013a)) (q (w 0x15f401a85af0d56 0x4001888309b2 0x215201ac019108a 0x2b84178403d8006) (w 0x23a2022c0df140a 0x6646108811119e 0x1360008a0501be 0xc28980450ad1)))) (q (q (q (w 0x12a41aa40458002 0x1a7c57085d50aae 0x67c19282f10132 0xc06f8a051266) (w 0x1752028c0010c56 0x2bbc1d583e902ae 0x270c2c684330ebe 0x114028880d031a)) (q (w 0x11639287f50c56 0x144c2b489330099 0x17438e83030f02 0x234108822100ae) (w 0x1140d382e71706 0x18ac0f087250fea 0x8ea028c0010006 0x1934173805596c6))) (q (q (w 0x17342f2875b05a2 0x16e000862b0006 0x16c01e805110f5 0xd600c8035108a) (w 0x1fd408380d70155 0x274406872b01be 0x4001888309b2 0xc022885480a3)) (q (w 0x11631589af10f6 0x3c08588a90fe9 0x16e00080df0abe 0x17438e83030f01) (w 0x15c02d8569011a 0x2e0c10882990442 0x15e43d885503c2 0x1794326843f00a9))))) (q (q (q (q (w 0x72c0e780570b9a 0x1443158045034e 0xd442280010006 0x381a01ac8630032) (w 0x2cc0ec823912c6 0x133c01f8c1b127a 0x205c21d8e930526 0x2ca423285410f46)) (q (w 0x21fc04e829b1a8e 0x16cc44184d910aa 0x45a01fc0010006 0x1a3c34c8579039e) (w 0x1cec37b824f05e2 0x37c50280d704ba 0x15a475c40458002 0x3a4c30a8045101a))) (q (q (w 0x15f4386887f08ca 0x6401a803f0006 0xc00c803f0e82 0x89a00cc845006a) (w 0xc4a1403583e2 0x159c00a40198032 0x5631c852317ee 0x8ac12682510081)) (q (w 0x1d8201fc001038a 0x399c2b3856500b2 0x120c4428e1f0fd6 0x2202020c6390a46) (w 0x18e443140198032 0x213c4128164808b 0x14600088830006 0x218c441802310fd)))) (q (q (q (w 0x14600c80510c72 0xb143a4812d05dd 0x8ac11387990096 0x273403381030ac6) (w 0x14fc40680330056 0xc0e2864f0eea 0x6400589ef0c0a 0x158c464402b8002)) (q (w 0x51c1ef8bf70102 0x406f80ab0a6e 0x3b3c1c8801480ab 0x1544068015831a) (w 0x1fac39280f30fea 0x2c01e887b0056 0x18142ca886300a2 0x2114000801913de))) (q (q (w 0x182429f86be8057 0x14436c857d038a 0xc015801913de 0x5440340578002) (w 0x1fbc3f580f300aa 0x13cc00740158e56 0x406f819f17b6 0x218c385834480ab)) (q (w 0x1dc4f78057002a 0xac41f884f10ee 0x15f400180510db2 0x5600080190016) (w 0x4001881305e5 0x37c0c983708057 0x522028c0010a86 0x1fd40cc805797a6))))))))) (q (q (q (q (q (q (q (w 0x41c02885690e56 0x218c4f7810109d2 0x6400188830c72 0x52028c001007a) (w 0x21ea02dc52312de 0x16c02840418082 0x1824015405b807a 0x17600081c504ee)) (q (w 0x12c02782590475 0xfc113827504e6 0x1dd401980670456 0x2c0e2860900ba) (w 0x400c89ef0312 0x15f43858ba4807f 0x17600089ef0cae 0xa6c02e804110c5))) (q (q (w 0x5400c800b007e 0xf402886d900b6 0x28143854015908a 0x417540198002) (w 0x10600082ee807f 0xbca028c00105e1 0x4076405b8002 0x18600080d280bb)) (q (w 0x38a032c00101b5 0x4077406d8002 0x1ce00082c680df 0xb1203ac0010585) (w 0x40e540778002 0x1f600081ce80f3 0xefa03fc0011409 0x41e240818002)))) (q (q (q (w 0x22600083ce810f 0x2822045c00107bd 0x4201408d8002 0x24e00084308123) (w 0x112a04dc001087d 0x406b409f8002 0x28e00081b68143 0x11da052c00108d1)) (q (w 0x419540a78002 0x2b600084aa8153 0x1302057c0010689 0x426640b38002) (w 0x2ee00084d6816f 0x147205ec0010a1d 0x429640c18002 0x31600085388187))) (q (q (w 0x150a063c0010a7d 0x446e40c98002 0x33e000833a819b 0x165a068c00103d9) (w 0x407340d38002 0x366000858e81af 0x17a206dc0010bcd 0x41bf40dd8002)) (q (w 0x38e00085ec81c3 0x17ca072c0010bdd 0x40af40e78002 0x3ae00080ea81db) (w 0x852077c0010bb5 0x43a940f18002 0x3de000831e81eb 0x27ba07dc00111f1))))) (q (q (q (q (w 0x406f40ff8002 0x40e000864481bf 0xc92082c0010c49 0x424841098002) (w 0x44600086508217 0xbb208ac0010389 0x40e141178002 0x960008024823b)) (q (w 0x1e3208fc0010379 0x43ba41218002 0x4c6000864e8247 0x1f7200ec0010039) (w 0x436341338002 0x50e00087f6827f 0x46a0a3c0010639 0x43de411b8002))) (q (q (w 0x3a600080e88293 0x1cc20a5c00102dd 0x418c414d8002 0x26c03380348003) (w 0x4c091802b0066 0x139c0f24035822a 0x18e4431886d029f 0xf444180151642)) (q (w 0x14c42da415390fe 0x16420aac1151002 0x293406387ab0d3a 0x13c029800309ce) (w 0x48c0198067044e 0x32c3ac81150026 0xfc020835102aa 0x19c115879900ee)))) (q (q (q (w 0x4c09881230066 0x181c08a85d9002a 0x21b201fc153007a 0x37c0ef404f802a) (w 0x19e08380a100a7 0x1b94340801b0f9d 0x19c406853106d2 0x139c39287f5034a)) (q (w 0x220407f80848037 0x1dc278888080ef 0x6c001895b00ef 0xf40a9803f009e) (w 0x1824063808c8037 0xfe00981150006 0x3a00dc01b10fd 0x1c0c0a7408597a6))) (q (q (w 0xb5403e83c0818f 0x139c083857312f6 0x21ec35580b10bf2 0x1c431804f0036) (w 0x1dc027401b807a 0x1bbc015401b8036 0x4c04a85fd0062 0x4c0a4402b822a)) (q (w 0x6c43f40318006 0x241c69e401b908a 0x65c07f800480ef 0x1ce039800e800b) (w 0x4c43184e71161 0xac01a801d020e 0xca015c01310c6 0x68409f8bdb003a)))))) (q (q (q (q (q (w 0x21ec05f880d01be 0x48c01588830062 0x6c32b84e70026 0x544368863022a) (w 0x215439f800310aa 0xfc436402b8006 0x7d2015c02b002a 0x139c2ec8767071a)) (q (w 0x2052018c7cf0796 0xc443d82d500da 0xa74018c7f50ae6 0x21b4015801b09ce) (w 0x387a019c863002a 0x1cfc019403580be 0x15a019c00310aa 0x1ec3fa819b020e))) (q (q (w 0x1c044418005101a 0x6c05780ff0202 0x16019804f09ca 0x40c09d80610109) (w 0x1fac3fa80f3034a 0xa6c07f84f1006a 0x218c005801b10f6 0x54002886d0066)) (q (w 0x582002c8450056 0x48404d808100f2 0x1abc05e80f7122e 0x203200ac883000a) (w 0xe3406f83a506d2 0x3dc48b80010112 0x143578025017a 0x236404b4015802a)))) (q (q (q (w 0xae001850a8037 0xac00ac01510c5 0x2fbc0cd821c8057 0x2f4278808d122e) (w 0x389413a86b08067 0x22403c810b010e 0xe2c48b8bef0b5a 0x36403a8003017a)) (q (w 0x181400280fb0d52 0xca001c87f0056 0x3ec35480d900ea 0x944b74033800a) (w 0x18e42918003000a 0xcc4368015007a 0x5ac0a040038056 0x123c5b280e30266))) (q (q (w 0xc05984e301ae 0x41c6708b64800b 0x123c06b809109c6 0x136c09b40158006) (w 0x28406f8193023a 0xae00981070192 0xce037811d0081 0x3c03281130111)) (q (w 0x1d4191811b0066 0x4c00240338d5e 0x101c2ab804c800b 0x20c4748958806b) (w 0x5b201ec4730af2 0x28c08b81a70a26 0xfe06f807f0192 0x28a026c5211699))))) (q (q (q (q (w 0x47c11d404f86a2 0x184056805b068e 0x54202bc133001e 0x12c11b812d092a) (w 0x3c0e984d509ba 0x26c03680e10102 0x48406d81430112 0x17e00186af01ee)) (q (w 0x26c40080e51105 0x219408d80570116 0x1abc090800101ee 0xb3400740578006) (w 0x67c32980ed0dd6 0x408680f701be 0x6a030c6af0242 0x11c02582550aee))) (q (q (w 0x2a4040800f03a6 0x34e4441805f0286 0x21a43f480611002 0xa1c14d829906a2) (w 0xe3402b83a7074a 0x3dc086800101b6 0xc01286af00ea 0x11e2de840a8037)) (q (w 0x7a025c04f1351 0x74a027c00b0c1a 0x4bc42040578126 0x19607e813a80bf) (w 0x66c08380bb0f49 0x3a037c4e70026 0x37c6604079949a 0x30c0fb85b080f7)))) (q (q (q (w 0x3c24b81130882 0xc8c08d81470152 0x3e00180750d5e 0x2ca03ec1ef0135) (w 0x19203fc0d7151e 0x1960cd84ed01ae 0x2f6c09d80eb0169 0x13b406b819b0282)) (q (w 0x35c45d40818006 0x9540e9408589da 0x1740ba80e900a2 0x14605286a10006) (w 0x10600180570081 0x21d202bc01300c9 0x54431405d8006 0x21e44181830026))) (q (q (w 0x2e5c2678ab915dd 0x20340c689c3009a 0x16ac037802b10da 0x215431c81731106) (w 0xae001808700ba 0x1364406800510c5 0x4c01580c110aa 0x1ac58c400580ba)) (q (w 0x139c406813f00f6 0x215443180e5009b 0xac002886d00ca 0x2382002c01300ba) (w 0x19628b81a90d92 0x1942c48c191d79 0xbc1328b9708c6 0x331a017c18f0b56))))))) (q (q (q (q (q (q (w 0x115423281ab01aa 0x16ac5c9802f028a 0xbc02b886c805f 0x1400388550056) (w 0x462002c84500ba 0xae0c980df0086 0x218a002c0051101 0x1f43be402f8066)) (q (w 0x1d40178173001e 0x3e44183331106 0x218c03780c10035 0xc8c43a802f10aa) (w 0x39a007c003001e 0x5c4a1401b8022 0x164408005001e 0x4c431801510a9))) (q (q (w 0x6345c8875e801f 0x1bc4368aef0ad2 0xfc406849b10c6 0x4c43a800f1572) (w 0x134436400f8006 0x5442a80c101ca 0x218c43a800f1106 0x2dd2007c0030026)) (q (w 0x21fc1118465050e 0x22bc2df81f300d6 0x1364406802b018a 0x27c441808110da) (w 0x4406680210222 0x21d4002887b10aa 0x3c00380030026 0x254412540059102)))) (q (q (q (w 0x126c00880b6801f 0x5606f88c68027 0x1d0404e8003142d 0x182c0098855003e) (w 0x218c00280cb10da 0x5e002860b003e 0x21b403b8e9b1105 0x37c066880d1376)) (q (w 0x21ec3d2813d0312 0x40427488750016 0x14483801f003a 0x1fc385402b8006) (w 0x4fc00c402f8296 0x3c3c888828033 0x20344dd886d00ee 0x62401788550032))) (q (q (w 0x2c6403681330282 0x2bc274801d0056 0x241c43188d5003e 0xc43f8875000a) (w 0x334277813c801f 0x14c44f6401990aa 0x11430b8015101a 0x1443f89070032)) (q (w 0x5c00784bf10ea 0x1bc438540158006 0x3d40678a5d0b32 0x50406e811100b6) (w 0x215400880cd09de 0x34c40018005120e 0x2c43d801501e6 0x5600b800f000a))))) (q (q (q (q (w 0x1fd40098ab502e5 0x12fc00a8951003a 0x21d400b887f001e 0x160018005120e) (w 0x144c39588150fe9 0x123c27180b316ca 0x110c006400f8006 0x14c05a812500e2)) (q (w 0x29c05c8eab00aa 0x22c01d40158006 0x105200bc931166e 0x1c42398b3d05d2) (w 0x5c1cc8ac911d2 0x10c0558135194e 0x5e0018099002a 0x49c062807106e5))) (q (q (w 0x5400b8129115e 0x8b43fa81090132 0x220c26c8291101a 0x21b400788630042) (w 0x1fd200ac005108a 0x9c0168ce102ee 0x34433786710e56 0x220c08280d3019e)) (q (w 0x4c01484ef01ba 0x33400a888101fe 0x39c001886d0022 0x1cc02040118022) (w 0x1409a806900c6 0x2d9402481a2802b 0x14200bc003016a 0x215200cc0050006)))) (q (q (q (w 0x22008c87f0022 0x5c40a6887b0e4a 0x26002884510c6 0x19340798017088d) (w 0x15d404584c7001a 0x6434984810ac6 0x13b42a480370b3e 0x360cd80ef0256)) (q (w 0x13b4042834d1789 0x114407c86e4802f 0x232c28985750106 0x22bc1c385c3080e) (w 0x171c3fa801701e6 0x21ec006880d06d2 0x13b405380ef1cd6 0x220c001800510ea))) (q (q (w 0x211400484bf011e 0xc0088855019a 0x3600d88548013 0xcba004c87f0012) (w 0x21b40668881001e 0x1834009400f9106 0x195c00780118016 0x3e00280030012)) (q (w 0x119414d8b7500b9 0x24007800510da 0x23c02f400f90aa 0x4e44180390006) (w 0xda46e587af1019 0x283c0e687f50336 0x1c1c30b80ef09da 0xa6c32b8875019a)))))) (q (q (q (q (w 0x3c42a80130db2 0x3400180050012 0xc0088004801b 0x34004865710aa) (w 0x19a006c49b0013 0xf401a400f833e 0xfc00a8129129e 0x1fd40cf80df1106)) (q (w 0x2443a8ab909f6 0x14a2008c003000a 0x188c34584871032 0x223c4bf88171652) (w 0x240028523083e 0x1fd4008800e8027 0x211432b801309f6 0x2400188751572))) (q (q (w 0x31a43b1400f800a 0x3c40689c3031a 0x240038ab915de 0x2b9c2f1400f8006) (w 0xf6c56785ab03c2 0x22b46a380590872 0x119402386df133e 0x3c43f829b07b2)) (q (w 0x2ae45778007108a 0xc004800510ea 0x220c04d80a2801f 0x48403080f10ad2) (w 0x1fd400786af01ee 0x218c4368ab909f6 0x244408875000e 0x3e0018005001a)))) (q (q (q (w 0x41c3e7810f0271 0x21d427380df0342 0x1c9a008c0030012 0x2034063888306d2) (w 0x2443a83b10022 0x298c01840118006 0x21141d8801110fe 0x21d4003886309ce)) (q (w 0xc00480051102 0x40c05d80788023 0xe3462b87f5034a 0x3dc086800101b6) (w 0x139c00880250d5e 0x3c440800710c6 0x12a000c009000a 0x3fc441809d1572))) (q (q (w 0xc00488750046 0x402781bf001a 0x21b2002c003000a 0x1443a886303b6) (w 0x218a001c0030012 0x1ec4064007800a 0x34c46bf80f30a62 0x1402284f101fe)) (q (w 0x17400480030002 0x4005887b000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h76 h79 h100 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u81 81),(R u101 Z1889 101),Z2680⟩,⟨⟨(R u79 Z334 79),(R (R Z4166 u63 63) u127 127),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1170 85),Z2064,(R u57 Z2923 57)⟩,⟨(R u76 Z542 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3302⟩,⟨(R u79 Z773 79),Z1546,Z2439,Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4033 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u101 Z1936 101),Z2770⟩,⟨(R u1 Z408 1),Z1205,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u76 Z597 76),Z1424,Z2340,Z3327⟩,⟨(R u76 Z816 76),(R u32 Z1620 32),Z2484,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4062,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2812⟩,⟨Z469,(R Z1256 u17 17),Z2185,(R Z3101 u122 122)⟩,⟨(R u76 Z617 76),(R u85 Z1475 85),Z2362,Z3449⟩,⟨Z922,Z1757,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4131,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1130 21),Z2025,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z498 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z691,(R u32 Z1512 32),Z2381,Z3505⟩,⟨Z945,Z1810,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,Z1905,Z2688⟩,⟨(R u79 Z346 79),(R u32 Z1187 32),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨(R u76 Z546 76),Z1374,(R u101 Z2311 101),(R (R Z3313 u96 96) u127 127)⟩,⟨Z777,(R Z1550 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1040,(R u101 Z1940 101),(R Z2778 u53 53)⟩,⟨(R u1 Z420 1),Z1220,Z2145,(R u121 Z3029 121)⟩,⟨(R u76 Z601 76),(R u76 Z1434 76),Z2344,Z3412⟩,⟨Z894,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2488,Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1997 101),(R (R Z2832 u53 53) u63 63)⟩,⟨Z479,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u79 Z647 79),(R u85 Z1488 85),Z2368,Z3473⟩,⟨Z926,(R (R Z1761 u97 97) u100 100),Z2579,Z3817⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4137,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R u36 Z2030 36),Z2894⟩,⟨Z502,Z1331,(R u76 Z2259 76),Z3186⟩,⟨Z706,(R u32 Z1516 32),(R (R Z2406 u15 15) u63 63),Z3521⟩,⟨(R Z957 u17 17),(R u36 Z1819 36),Z2636,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R Z2698 u100 100)⟩,⟨Z392,(R u32 Z1193 32),(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨(R u79 Z551 79),Z1388,Z2325,Z3318⟩,⟨(R (R Z799 u12 12) u15 15),(R u32 Z1558 32),Z2468,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),Z2793⟩,⟨(R u65 Z446 65),(R Z1229 u96 96),Z2158,(R Z3050 u127 127)⟩,⟨(R u76 Z609 76),(R Z1442 u96 96),Z2348,Z3420⟩,⟨Z899,(R u36 Z1726 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4121,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),Z2009,Z2851⟩,⟨(R u76 Z486 76),Z1288,Z2214,(R u121 Z3137 121)⟩,⟨(R Z669 u69 69),Z1500,Z2372,Z3491⟩,⟨(R Z930 u81 81),(R u36 Z1773 36),(R Z2589 u122 122),Z3825⟩⟩,⟨⟨⟨Z284,Z4144,Z284,Z284⟩,(R Z1154 u151 151),Z2046,Z2903⟩,⟨Z510,(R Z1339 u122 122),(R u76 Z2268 76),Z3200⟩,⟨Z719,Z1520,Z2413,Z3545⟩,⟨Z968,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2643,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1020,(R u101 Z1932 101),Z2765⟩,⟨Z403,(R u32 Z1199 32),(R Z2112 u97 97),(R u121 Z2940 121)⟩,⟨(R u79 Z557 79),Z1392,Z2333,Z3322⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z1601 u96 96) u127 127),Z2477,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R Z2802 u117 117)⟩,⟨Z455,(R u57 Z1242 57),(R Z2167 u122 122),Z3096⟩,⟨(R u76 Z613 76),(R u21 Z1458 21),Z2356,Z3427⟩,⟨(R Z906 u17 17),Z1732,Z2551,Z3765⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4125,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1110 85),Z2019,Z2869⟩,⟨Z492,(R (R Z1309 u28 28) u154 154),Z2220,Z3158⟩,⟨Z683,Z1506,Z2376,Z3498⟩,⟨Z941,Z1785,Z2594,Z3870⟩⟩,⟨⟨⟨Z290,Z4152,Z290,Z290⟩,(R u85 Z1166 85),Z2053,Z2908⟩,⟨(R (R Z533 u12 12) u15 15),Z1353,(R u37 Z2281 37),(R Z3207 u122 122)⟩,⟨(R u79 Z760 79),Z1536,(R u79 Z2426 79),Z3559⟩,⟨Z972,(R u37 Z1873 37),Z2674,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u101 Z1891 101),Z2682⟩,⟨⟨(R u79 Z335 79),(R (R Z4167 u63 63) u127 127),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3304⟩,⟨(R u79 Z774 79),(R Z1547 u96 96),Z2444,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u101 Z1937 101),Z2771⟩,⟨(R u1 Z414 1),Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z598 76),(R u76 Z1428 76),Z2341,Z3328⟩,⟨Z818,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2485,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4063,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2813⟩,⟨Z476,(R u121 Z1265 121),Z2188,(R Z3102 u122 122)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1481 85),Z2365,Z3469⟩,⟨Z923,Z1758,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4132 u63 63) u127 127),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1131 21),Z2026,Z2887⟩,⟨(R u76 Z499 76),Z1316,(R u76 Z2253 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z703,(R u32 Z1513 32),Z2382,Z3506⟩,⟨Z946,Z1811,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u37 Z1906 37),Z2691⟩,⟨(R Z349 u69 69),Z1189,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨(R u76 Z547 76),Z1375,(R u101 Z2316 101),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u32 Z791 32),(R Z1552 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u101 Z1941 101),Z2790⟩,⟨(R Z429 u137 137),Z1221,Z2148,(R u121 Z3039 121)⟩,⟨(R u76 Z603 76),Z1435,Z2345,Z3415⟩,⟨Z896,Z1712,(R u57 Z2490 57),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2838⟩,⟨(R Z480 u12 12),(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u79 Z648 79),(R u85 Z1490 85),Z2369,Z3475⟩,⟨Z927,Z1765,Z2583,Z3820⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4139,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1142 21),Z2031,Z2899⟩,⟨Z503,(R Z1336 u122 122),Z2261,Z3187⟩,⟨Z713,Z1517,(R (R Z2408 u15 15) u63 63),Z3522⟩,⟨(R Z959 u17 17),(R u36 Z1822 36),Z2639,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4023,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R Z2699 u100 100)⟩,⟨Z400,Z1195,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨Z554,Z1389,Z2329,Z3319⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R Z1579 u15 15) u63 63),Z2471,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4049 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2794⟩,⟨(R u65 Z447 65),(R Z1230 u96 96),Z2161,Z3052⟩,⟨(R u76 Z610 76),(R u21 Z1449 21),Z2349,Z3422⟩,⟨Z900,(R u36 Z1727 36),Z2541,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z2011,(R (R Z2856 u117 117) u127 127)⟩,⟨(R u76 Z488 76),Z1293,Z2217,(R u121 Z3138 121)⟩,⟨Z671,(R u32 Z1501 32),Z2373,Z3493⟩,⟨(R Z932 u81 81),(R u36 Z1774 36),(R Z2591 u122 122),Z3854⟩⟩,⟨⟨⟨Z285,Z4146,Z285,Z285⟩,(R u85 Z1156 85),Z2047,Z2905⟩,⟨Z512,(R Z1340 u122 122),(R Z2270 u100 100),Z3204⟩,⟨Z720,Z1525,(R u79 Z2415 79),Z3547⟩,⟨Z969,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2644,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1024,(R u101 Z1933 101),Z2766⟩,⟨Z404,(R u32 Z1200 32),Z2117,(R u121 Z2941 121)⟩,⟨Z558,Z1393,Z2335,Z3323⟩,⟨(R u79 (R u76 Z810 76) 79),(R u32 Z1608 32),Z2479,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),(R Z2803 u117 117)⟩,⟨Z459,(R u57 Z1245 57),(R Z2168 u122 122),Z3097⟩,⟨(R u76 Z614 76),(R u21 Z1461 21),Z2358,Z3428⟩,⟨(R Z908 u17 17),(R Z1737 u33 33),Z2560,Z3769⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4126,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1111 85),Z2020,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z495,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3166⟩,⟨Z684,Z1507,Z2378,Z3500⟩,⟨Z942,(R Z1791 u33 33),Z2610,Z3871⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4153 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1167 85),Z2057,Z2909⟩,⟨(R (R Z534 u12 12) u15 15),Z1355,(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨(R u79 Z761 79),Z1543,(R Z2429 u127 127),Z3604⟩,⟨Z980,(R u37 Z1875 37),Z2675,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u81 81),(R u101 Z1895 101),Z2684⟩,⟨(R u79 Z343 79),Z1180,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3307⟩,⟨(R u79 Z775 79),(R Z1548 u96 96),Z2450,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u101 Z1938 101),(R Z2776 u53 53)⟩,⟨(R u1 Z415 1),Z1215,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨(R u76 Z599 76),Z1429,Z2342,Z3351⟩,⟨(R u76 Z821 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2486,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4064 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R (R Z2827 u53 53) u63 63)⟩,⟨Z477,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3104 u122 122)⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1482 85),Z2366,Z3470⟩,⟨Z924,(R (R Z1759 u97 97) u100 100),Z2571,Z3813⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,(R u21 Z1133 21),(R u36 Z2028 36),Z2888⟩,⟨(R u76 Z500 76),Z1319,Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z704,(R u32 Z1514 32),Z2383,Z3517⟩,⟨Z954,(R (R Z1813 u97 97) u100 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3960 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u37 Z1907 37),(R Z2696 u100 100)⟩,⟨(R Z378 u136 136),(R u32 Z1190 32),(R Z2086 u33 33),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z548 76),Z1378,(R u101 Z2317 101),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u32 Z793 32),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),Z1957,Z2791⟩,⟨(R u65 Z434 65),Z1224,Z2152,(R u121 Z3040 121)⟩,⟨(R u76 Z604 76),(R u76 Z1436 76),Z2346,Z3417⟩,⟨Z897,(R u36 Z1723 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2839⟩,⟨(R Z481 u12 12),(R u121 Z1280 121),Z2205,(R u57 Z3124 57)⟩,⟨(R u79 Z656 79),(R u85 Z1493 85),Z2370,Z3488⟩,⟨Z928,(R u36 Z1770 36),Z2586,Z3823⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4140 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1143 21),Z2035,Z2900⟩,⟨Z504,(R Z1337 u122 122),(R u76 Z2262 76),Z3198⟩,⟨Z715,Z1518,Z2409,Z3524⟩,⟨(R Z962 u17 17),(R u36 Z1825 36),Z2641,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2753⟩,⟨Z401,(R u32 Z1196 32),(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨(R u79 Z555 79),Z1390,Z2330,Z3320⟩,⟨(R u79 Z805 79),(R u79 Z1591 79),Z2472,Z3666⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2796⟩,⟨(R u65 Z449 65),Z1235,(R Z2164 u122 122),Z3083⟩,⟨(R u76 Z611 76),(R u21 Z1452 21),Z2353,Z3424⟩,⟨Z901,(R u36 Z1728 36),Z2547,Z3756⟩⟩,⟨⟨⟨Z139,(R (R Z4123 u63 63) u127 127),Z139,Z139⟩,(R u85 Z1108 85),(R u36 Z2016 36),(R (R Z2858 u117 117) u127 127)⟩,⟨(R u76 Z489 76),Z1296,Z2218,(R u121 Z3150 121)⟩,⟨Z677,(R u32 Z1503 32),Z2374,Z3495⟩,⟨(R Z933 u81 81),(R u36 Z1775 36),(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨Z287,(R (R Z4147 u63 63) u127 127),Z287,Z287⟩,(R u85 Z1157 85),Z2051,Z2906⟩,⟨Z528,Z1341,Z2276,(R Z3205 u122 122)⟩,⟨Z723,Z1532,(R u79 Z2417 79),Z3551⟩,⟨Z970,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2645,(R (R Z3917 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R u101 Z1934 101),Z2767⟩,⟨Z405,Z1201,Z2124,(R u121 Z2942 121)⟩,⟨(R u76 Z594 76),Z1422,Z2336,Z3325⟩,⟨(R u79 Z812 79),(R u32 Z1609 32),Z2482,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1985 101),(R Z2804 u117 117)⟩,⟨Z465,(R u57 Z1248 57),(R Z2169 u122 122),(R Z3099 u122 122)⟩,⟨(R u76 Z615 76),(R u21 Z1462 21),Z2359,Z3441⟩,⟨Z920,Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4129,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z496 76),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,Z3168⟩,⟨Z687,Z1510,Z2379,Z3501⟩,⟨Z943,Z1808,Z2613,Z3872⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4163,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),(R Z2058 u100 100),Z2910⟩,⟨(R u79 (R u76 Z539 76) 79),Z1358,(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨(R u79 Z771 79),Z1544,Z2435,Z3610⟩,⟨Z981,(R u37 Z1879 37),Z2677,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3957,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2686⟩,⟨(R u79 Z344 79),Z1182,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1372,(R u101 Z2310 101),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u79 Z776 79),(R Z1549 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4041,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,(R u101 Z1939 101),(R Z2777 u53 53)⟩,⟨(R u1 Z417 1),Z1218,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨(R u76 Z600 76),(R u76 Z1430 76),Z2343,Z3352⟩,⟨Z883,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2487,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R (R Z2830 u53 53) u63 63)⟩,⟨Z478,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨(R u79 Z645 79),(R u85 Z1487 85),Z2367,Z3471⟩,⟨Z925,(R (R Z1760 u97 97) u100 100),Z2577,Z3816⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4134,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R u36 Z2029 36),Z2893⟩,⟨(R u76 Z501 76),Z1325,(R u76 Z2256 76),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z705,(R u32 Z1515 32),Z2387,Z3519⟩,⟨Z956,(R (R Z1814 u97 97) u100 100),Z2630,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4017,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R Z2697 u100 100)⟩,⟨Z389,(R u32 Z1191 32),(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨(R u79 Z550 79),Z1381,(R u101 Z2320 101),Z3317⟩,⟨(R u32 Z797 32),(R u32 Z1554 32),Z2467,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4047,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),Z1958,Z2792⟩,⟨(R u65 Z440 65),Z1227,Z2154,(R u121 Z3041 121)⟩,⟨(R u76 Z608 76),(R u76 Z1440 76),Z2347,Z3418⟩,⟨Z898,(R u36 Z1724 36),(R u121 Z2516 121),Z3753⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u101 Z2000 101),Z2842⟩,⟨(R Z482 u12 12),(R Z1282 u81 81),Z2207,(R (R Z3129 u53 53) u63 63)⟩,⟨(R u79 Z660 79),Z1496,Z2371,Z3489⟩,⟨Z929,(R u36 Z1771 36),(R Z2588 u122 122),Z3824⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4141,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1144 21),Z2045,Z2902⟩,⟨Z505,(R Z1338 u122 122),(R u76 Z2265 76),Z3199⟩,⟨Z718,Z1519,(R u79 Z2412 79),Z3525⟩,⟨Z967,(R u36 Z1831 36),Z2642,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,(R u37 Z1915 37),Z2764⟩,⟨Z402,(R u32 Z1197 32),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨(R u79 Z556 79),Z1391,Z2332,Z3321⟩,⟨(R u79 Z807 79),(R u79 Z1596 79),Z2474,Z3668⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2797⟩,⟨(R u65 Z450 65),(R u57 Z1239 57),(R Z2166 u122 122),Z3085⟩,⟨(R u76 Z612 76),(R u21 Z1456 21),Z2354,Z3425⟩,⟨Z903,Z1729,Z2548,Z3757⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,(R u85 Z1109 85),(R u36 Z2017 36),Z2859⟩,⟨Z491,Z1305,Z2219,(R (R Z3155 u117 117) u127 127)⟩,⟨Z681,(R u32 Z1504 32),Z2375,Z3496⟩,⟨Z936,Z1782,(R Z2593 u122 122),Z3868⟩⟩,⟨⟨⟨Z288,Z4150,Z288,Z288⟩,(R u85 Z1159 85),Z2052,Z2907⟩,⟨Z532,Z1352,(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨(R u79 Z755 79),Z1533,(R u79 Z2421 79),Z3557⟩,⟨Z971,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2646,Z3943⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4032,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1029,(R u101 Z1935 101),Z2768⟩,⟨Z406,(R u32 Z1202 32),Z2135,(R u121 Z2943 121)⟩,⟨(R u76 Z596 76),(R u76 Z1423 76),Z2339,Z3326⟩,⟨(R u76 Z814 76),(R u32 Z1614 32),Z2483,Z3703⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2806⟩,⟨Z466,(R u57 Z1251 57),Z2170,(R Z3100 u122 122)⟩,⟨(R u76 Z616 76),(R Z1470 u157 157),Z2361,Z3443⟩,⟨Z921,Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4130,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1129,(R u36 Z2023 36),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u76 Z497 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3178⟩,⟨Z690,(R u32 Z1511 32),Z2380,Z3503⟩,⟨Z944,Z1809,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z4164 u63 63) u127 127),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),(R Z2060 u100 100),Z2911⟩,⟨(R u76 Z541 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3301⟩,⟨(R u79 Z772 79),Z1545,Z2437,Z3611⟩,⟨Z982,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2678,Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
